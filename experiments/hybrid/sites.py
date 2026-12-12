"""Emit a Lean layout for the direct CALL instructions and the verified leaf."""
import json
from pathlib import Path
import re
import subprocess
import sys

from arguments import instruction, decode, prefixes, render_abstract_check, render_composed, render_proof
from build import section, symbol
from extract import extract


def calls(binary):
    start, _ = symbol(binary)
    base, text = section(binary, ".text")
    dis = subprocess.check_output(["objdump", "-d", "-j", ".text", binary], text=True)
    sites = []
    for line in dis.splitlines():
        header = re.fullmatch(r"[0-9a-f]+ <([^>]+)>:", line)
        if header:
            caller = header[1]
        if not re.search(r"\bcallq?\s+[a-f0-9]+ <nextelement>$", line):
            continue
        address = int(line.split(":")[0], 16)
        raw = text[address-base:address-base+5]
        if len(raw) != 5 or raw[0] != 0xe8 or address+5+int.from_bytes(raw[1:], "little", signed=True) != start:
            raise ValueError(f"unexpected call encoding at {address:#x}")
        sites.append((address, caller))
    if not sites:
        raise ValueError("no direct calls to nextelement")
    return sites


def compiled_sites(asm, names):
    program = json.loads(asm.read_text())["program"]
    symbols = dict(json.loads(names.read_text()))
    target, = [key for key, name in symbols.items() if name == "nextelement"]
    for key, fd in program[1]:
        if fd[0] == "Gfun" and fd[1][0] == "Internal":
            for index, op in enumerate(fd[1][1][2]):
                if op[:2] == ["Pcall_s", target]:
                    yield symbols[key], int(key), index


def render(binary, asm, names, setup_only=False):
    entry, length = symbol(binary)
    _, _, lengths, addresses = extract(binary)
    decoded = calls(binary)
    abstract = list(compiled_sites(asm, names))
    if [name for _, name in decoded] != [name for name, _, _ in abstract]:
        raise ValueError("symbol/ordering mismatch between CompCert and linked calls")
    sites = [addr for addr, _ in decoded]
    pairs = [(caller_id, offset) for _, caller_id, offset in abstract]
    setups = prefixes(binary, sites)
    chunks = sorted([(prefix[0][0], sum(len(raw) for _, raw, _ in prefix) + 5, i)
                     for i, prefix in enumerate(setups)] + [(entry, length, "leaf")])
    setup_indices = []
    sizes, pcs, indices, prefix, suffix = [], [], [], [], []
    directives = prefix
    cursor = chunks[0][0]
    for address, size, kind in chunks:
        if address < cursor:
            raise ValueError("overlapping fragments")
        if address != cursor:
            directives.append(f".word {address-cursor} (.int64 0)")
            pcs.append(cursor)
            sizes.append(1)
        if kind != "leaf":
            setup_indices.append(len(pcs))
            instructions, _, _, _ = decode(setups[kind])
            for term, (pc, raw, _) in zip(instructions, setups[kind], strict=True):
                directives.append(term)
                pcs.append(pc)
                sizes.append(len(raw))
            indices.append(len(pcs))
            directives.append("directCall")
            pcs.append(sites[kind])
            sizes.append(5)
        else:
            directives = suffix
            pcs.extend(addresses)
            sizes.extend(lengths)
        cursor = address+size
    # Check every directive start, plus the continuation of the final call.
    pcs.append(cursor)
    if setup_only:
        print("import Programs\nimport Kraken.Tactics\nnamespace NautyVerified.Hybrid.NativeSetup")
        print("abbrev directCall : Directive := .instr (.regular .W64 .W64 (.call (.rel "
              "(.sub (.label \"nextelement\") .after_current_instruction))))")
        print(f"def prefixCode : _root_.Program := [{', '.join(prefix)}]")
        print(f"def suffixCode : _root_.Program := [{', '.join(suffix)}]")
        print("abbrev code := (prefixCode ++ leafProgram) ++ suffixCode")
        print(f"private def sizes : Array Nat := #{sizes}")
        print(f"""
instance linked : Kraken.WellFormedLayout code where
  start := {pcs[0]}
  instrSize i := max 1 (sizes[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

example : (List.range (code.length+1)).map code.toExecutable.addrOf =
    {pcs} := by decide +kernel

def sites : Array Nat := #{indices}
""")
        for i, (start, call, setup) in enumerate(zip(setup_indices, indices, setups, strict=True)):
            render_proof(i, start, call, setup)
        print("end NautyVerified.Hybrid.NativeSetup")
        return
    print("import Coupled\nimport Spills\nimport NativeSetup\nnamespace NautyVerified.Hybrid")
    print(f"""
open NativeSetup (prefixCode suffixCode code linked sites)

-- This enumeration reduces the actual kernel-certified compiler output.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem compiled_direct_calls : callsToLeaf Build.denseAsm.program =
    {pairs} := by decide +kernel

private def abstractSites : Array (Nat × Nat) := #{pairs}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem fetches : ∀ i : Fin {len(indices)}, checkedCall denseEnv
    abstractSites[i.val]!.1 abstractSites[i.val]!.2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem externalFetches : ∀ i : Fin {len(indices)}, checkedCall targetEnv
    abstractSites[i.val]!.1 abstractSites[i.val]!.2 = true := by decide +kernel

section
variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

/-- CompCert executes CALL and return for the Kraken external at each listed site,
    for any linked layout of the leaf. -/
abbrev external_calls_return (i : Fin {len(indices)}) (oracle : MachineState → UInt64) :=
  target_returns_source_result oracle (externalFetches i)

end

private theorem atSite : ∀ i : Fin {len(indices)}, code[sites[i.val]!]?
    = some directCall := by decide +kernel

private theorem closedPrefix : (prefixCode ++ KrakenPilot.leaf).usedLabels ⊆
    Kraken.Program.labels (prefixCode ++ KrakenPilot.leaf) := by decide +kernel

/-- Each linked direct call, from CALL through RET, realizes the original Clight call
    under the source contract and the memory/ABI representation at that site. -/
abbrev linked_calls_match_clight (i : Fin {len(indices)}) :=
  @coupled_call abstractSites[i.val]!.1 abstractSites[i.val]!.2 (fetches i) prefixCode suffixCode linked closedPrefix
    sites[i.val]! (atSite i)
""")
    rr = []
    spills = []
    for (caller, call), start, setup in zip(pairs, setup_indices, setups, strict=True):
        for offset, (_, _, text) in enumerate(setup):
            width, dst, _, (kind, src) = instruction(text)
            if kind == "rsp" and width == 64:
                spills.append((caller, call-len(setup)+offset, start+offset, dst.upper(), src))
            if kind == "reg" and width == 64:
                rr.append((caller, call-len(setup)+offset, start+offset, dst.upper(), src.upper()))
    print("private def registerMoves : Array (Nat × Nat × Nat × CompCert4Lean.X86.Asm.ireg × CompCert4Lean.X86.Asm.ireg) := #[")
    for caller, index, k, dst, src in rr:
        print(f"  ({caller}, {index}, {k}, .{dst}, .{src}),")
    print("""]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem regWitness : ∀ i : Fin registerMoves.size,
    let (caller, index, k, dst, src) := registerMoves[i]
    code[k]? = some (regMove dst src) ∧ targetRegMove caller index dst src = true := by decide +kernel

/-- Dual small-step simulation for every register copy preparing a native leaf call. -/
abbrev linked_register_moves (i : Fin registerMoves.size) :=
  @checked_register_move code linked _ _ _ _ _ (regWitness i).1 (regWitness i).2
""")
    for i, (caller, index, k, dst, displacement) in enumerate(spills):
        print(f"""set_option maxRecDepth 100000 in
kernel_rfl spillSource{i} : moveAtIndex {caller} {index} = some (.Pmovq_rm .{dst} (stackOperand {displacement}))
private theorem spillNative{i} : code[{k}]? = some (stackLoad .{dst} {displacement}) := rfl
abbrev linked_spill_load_{i} :=
  @checked_stack_load code linked {k} {caller} {index} .{dst} {displacement} spillNative{i} spillSource{i}
""")
    render_abstract_check(binary, {n: int(k) for k, n in json.loads(names.read_text())}, pairs, setups)
    for i, (start, setup) in enumerate(zip(setup_indices, setups, strict=True)):
        render_composed(i, start, setup)
    print("end NautyVerified.Hybrid")


if __name__ == "__main__":
    setup_only = sys.argv[1] == "--setup"
    render(*(Path(arg) for arg in sys.argv[2 if setup_only else 1:]), setup_only=setup_only)
