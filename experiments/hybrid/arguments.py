"""Generate Kraken proofs for the native argument moves before each leaf CALL."""
import re
import subprocess

from build import section

# One straight-line suffix of argument preparation per direct call site.
# Entries with two instructions preserve one argument computed before the suffix.
# At the third pruneset site a branch may enter after the EDX move.
SETUP_LENGTHS = [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 2, 2, 3]


def prefixes(binary, calls):
    base, code = section(binary, ".text")
    rows = []
    found = {}
    for line in subprocess.check_output(["llvm-objdump", "-d", binary], text=True).splitlines():
        row = re.fullmatch(r"\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)", line)
        if not row:
            continue
        address, raw, instruction = row.groups()
        address = int(address, 16)
        raw = bytes.fromhex(raw)
        if address in calls:
            found[address] = len(rows)
        rows.append((address, raw, instruction.split("#")[0].strip()))
    result = []
    for address, count in zip(calls, SETUP_LENGTHS, strict=True):
        end = found[address]
        prefix = rows[end-count:end]
        for (pc, raw, _), (next_pc, _, _) in zip(prefix, rows[end-count+1:end+1], strict=True):
            if pc + len(raw) != next_pc or raw != code[pc-base:next_pc-base]:
                raise ValueError(f"argument setup does not match linked text at {pc:#x}")
        result.append(prefix)
    return result


def instruction(text):
    """Decode the register, immediate and address forms used in these moves."""
    match = re.fullmatch(r"mov([lq])\s+([^,]+), %(\w+)", text)
    if not match:
        raise ValueError(f"unsupported argument move: {text}")
    suffix, operand, dst = match.groups()
    width = 32 if suffix == "l" else 64
    if width == 32:
        dst = {"eax": "rax", "edx": "rdx", "esi": "rsi"}[dst]
    if operand.startswith("%") and width == 64:
        src = operand[1:]
        return width, dst, f".reg (.low .{src} .W64)", ("reg", src)
    if operand.startswith("$"):
        n = int(operand[1:])
        return width, dst, f".imm (.int64 {n})", ("imm", n)
    mem = re.fullmatch(r"(-?\d+)\(%([a-z]+)\)", operand)
    if mem:
        disp, base = mem.groups()
        if base not in ("rip", "rsp"):
            raise ValueError(f"unsupported argument address: {operand}")
        reg = ".rip" if base == "rip" else "(.reg .rsp)"
        return width, dst, f".mem ⟨some {reg}, none, .int64 {disp}⟩", (base, int(disp))
    raise ValueError(f"unsupported argument operand: {operand}")


def abstract_instruction(pc, raw, text, symbol_ids):
    """Translate the same linked move to the corresponding CompCert instruction."""
    width, dst, _, (kind, value) = instruction(text)
    dst = f".{dst.upper()}"
    if kind == "reg":
        return f".Pmov_rr {dst} .{value.upper()}"
    suffix = "l" if width == 32 else "q"
    if kind == "imm":
        cast = "ir" if width == 32 else "lr"
        return f".Pmov{suffix}_ri {dst} ({cast} {value})"
    if kind == "rsp":
        address = f".Addrmode (some .RSP) none (.inl (zOfInt {value}))"
    else:
        absolute = pc + len(raw) + value
        if absolute not in symbol_ids:
            raise ValueError(f"argument load at {pc:#x} has no CompCert global at {absolute:#x}")
        address = f".Addrmode none none (.inr (posOfNatDirect {symbol_ids[absolute]}, Lib.Integers.Ptrofs.zero))"
    return f".Pmov{suffix}_rm {dst} ({address})"


def render_abstract_check(binary, names, pairs, setups):
    symbol_ids = {}
    for line in subprocess.check_output(["nm", "-n", binary], text=True).splitlines():
        row = re.fullmatch(r"([a-f0-9]+) [a-zA-Z] (\S+)", line)
        if row and row[2] in names:
            symbol_ids[int(row[1], 16)] = names[row[2]]
    terms = []
    for (caller, call), prefix in zip(pairs, setups, strict=True):
        for index, (pc, raw, text) in enumerate(prefix, call - len(prefix)):
            term = abstract_instruction(pc, raw, text, symbol_ids)
            terms.append(f"({caller}, {index}, {term})")
    print("""
open CompCert4Lean CompCert4Lean.Foundation.Numbers.Rocq.Coq NautyVerified.Word

private def moveAt (ge : X86.Asm.genv) (caller offset : Nat) : Option X86.Asm.instruction := do
  let block ← Common.Globalenvs.Genv.find_symbol ge (posOfNatDirect caller)
  let .Internal f ← Common.Globalenvs.Genv.find_funct_ptr ge block | none
  X86.Asm.find_instr (Lib.Integers.Ptrofs.unsigned (siteOffset offset)) f.fn_code

/-- The linked argument moves correspond to the listed CompCert instructions.
    Global operands use the resolved RIP-relative target in the ELF. -/
private def setupMoves : List (Nat × Nat × X86.Asm.instruction) := [""")
    print("  " + ",\n  ".join(terms) + "]")
    print("""
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
kernel_rfl compiled_setup_moves :
    setupMoves.map (fun (f, i, _) => moveAt targetEnv f i) =
      setupMoves.map (fun (_, _, op) => some op)
""")


def decode(prefix):
    """Return the instructions, memory inputs and expected register values."""
    code, inputs, outputs, steps = [], [], {}, []
    for pc, raw, text in prefix:
        width, dst, src, (kind, value) = instruction(text)
        code.append(f".instr (.regular .W64 .W{width} (.mov (.reg (.low .{dst} .W{width})) ({src})))")
        if kind == "reg":
            outputs[dst] = outputs.get(value, f"s.regs.{value}")
        elif kind == "imm":
            outputs[dst] = str(value)
        else:
            name = f"loaded{len(inputs)}"
            addr = f"{pc + len(raw) + value}#64" if kind == "rip" else f"(s.regs.rsp.toBitVec + {value}#64)"
            inputs.append((name, addr, width))
            outputs[dst] = (f".ofBitVec ({name}.zeroExtend 64)" if width == 32 else f".ofBitVec {name}")
        steps.append(kind)
    return code, inputs, outputs, steps


def input_binders(inputs):
    for name, addr, width in inputs:
        print(f"    ({name} : BitVec {width})")
        print(f"    ({name}_read : _root_.Mem.loadInt s.dmem {addr} {width//8} = some ({name}.toNat : _root_.Int))")

def render_composed(index, start, prefix):
    _, inputs, _, _ = decode(prefix)
    print(f"abbrev linked_setup_call_{index} (s : MachineData)")
    input_binders(inputs)
    params = " ".join(f"{name} {name}_read" for name, _, _ in inputs)
    print(f"""    :=
  @coupled_call_after_setup abstractSites[{index}]!.1 abstractSites[{index}]!.2
    (fetches ⟨{index}, by decide⟩) prefixCode suffixCode linked closedPrefix sites[{index}]!
    (atSite ⟨{index}, by decide⟩) {start} s _ (by rfl) (NativeSetup.linked_setup_{index} s {params})
""")


def render_proof(index, start, call, prefix):
    _, inputs, outputs, steps = decode(prefix)
    print(f"theorem linked_setup_{index} (s : MachineData)")
    input_binders(inputs)
    regs = "\n        ".join(f"{reg} := {value}" for reg, value in outputs.items())
    print(f"""    :
    Eventually (step1 code.toExecutable) (fun t =>
      t.pc = code.toExecutable.addrOf {call} ∧
      t.data = {{s with regs := {{s.regs with
        {regs}}}}}) ⟨s, code.toExecutable.addrOf {start}⟩ := by""")
    reads = iter(inputs)
    indent = "  "
    for offset, (kind, (_, _, text)) in enumerate(zip(steps, prefix, strict=True)):
        print(f"{indent}sym => kstep 1; tactic =>")
        indent += "  "
        if kind in ("rsp", "rip"):
            name, _, _ = next(reads)
            _, _, _, (_, disp) = instruction(text)
            base = ("BitVec.ofNat 64 s.regs.rsp.toNat" if kind == "rsp" else
                    f"BitVec.ofInt 64 (code.toExecutable.addrOf {start + offset + 1}).toInt")
            address = next(addr for n, addr, _ in inputs if n == name)
            proof = ("by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, "
                     "BitVec.ofNat_uInt64ToNat]; rfl" if kind == "rsp" else "rfl")
            print(f"""{indent}simp (config := {{zetaDelta := true}}) only [
{indent}  address_size, Width.bits, BitVec.setWidth_eq, BitVec.ofInt_toInt,
{indent}  BitVec.ofInt_add, Int.add_zero, Width.bytes, MachineData.load,
{indent}  Int64.reduceToInt, Kraken.Effects.All_require_read_access]
{indent}rw [show {base} + BitVec.ofInt 64 0 + BitVec.ofInt 64 {disp} = {address} from {proof},
{indent}  {name}_read]
{indent}simp only [Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]""")
    print(f"{indent}apply Eventually.done\n{indent}exact ⟨rfl, rfl⟩\n")
