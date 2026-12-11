"""Decode the complete linked handwritten search region, including private helpers."""
import argparse
from pathlib import Path
import re
import subprocess


def decode(binary):
    def command(*args):
        return subprocess.check_output([*args, binary], text=True)

    syms = {name: (int(pc, 16), int(size, 16))
            for pc, size, name in re.findall(r"^([0-9a-f]+) ([0-9a-f]+) T (\S+)$", command("nm", "-S"), re.M)}
    start = syms["nv_policy_before_target"][0]
    end = sum(syms["isautom"])
    functions = {pc: name for name, (pc, size) in syms.items() if start <= pc < end}
    if not all(name == "isautom" or name.startswith("nv_") for name in functions.values()):
        raise ValueError("unexpected function in assembly region")
    match = re.search(r"^\s*\d+\s+\.text\s+(\w+)\s+(\w+)\s+\w+\s+(\w+)",
                      command("objdump", "-h"), re.M)
    size, base, offset = (int(x, 16) for x in match.groups())
    if not base <= start < end <= base + size:
        raise ValueError("search is outside .text")
    data = binary.read_bytes()
    cursor = start
    labels = set(functions)
    rows = {}
    for line in command("llvm-objdump", "-d", f"--start-address={start}", f"--stop-address={end}").splitlines():
        row = re.fullmatch(r"\s*([a-f0-9]+):\s+([a-f0-9 ]+)\t(.+)", line)
        if row is None:
            continue
        pc = int(row[1], 16)
        raw = bytes.fromhex(row[2])
        if cursor != pc or not raw or raw != data[offset + pc - base:offset + pc - base + len(raw)]:
            raise ValueError(f"incomplete or inconsistent instruction at {pc:#x}")
        text = " ".join(row[3].split("#")[0].split())
        op, _, operands = text.partition(" ")
        if (op.startswith("j") or op in {"call", "callq"}) and not operands.startswith("*"):
            target = int(operands.split()[0], 16)
            labels.add(target)
            text = f"{op} L{target:x}"
        elif op in {"callq", "jmpq"} and operands.startswith("*"):
            # LLVM prints the AT&T indirection marker. Kraken selects the
            # register or memory target directly from the operand.
            text = f"{op} {operands[1:]}"
        elif op == "rep":
            text = {bytes.fromhex("f3 a5"): "rep movsl", bytes.fromhex("f3 ab"): "rep stosl",
                    bytes.fromhex("f3 48 ab"): "rep stosq"}[raw]
        elif op in {"nopl", "nopw"}:
            if raw not in {bytes.fromhex(enc) for enc in (
                    "0f 1f 00", "0f 1f 40 00", "0f 1f 44 00 00", "66 0f 1f 44 00 00",
                    "0f 1f 80 00 00 00 00", "0f 1f 84 00 00 00 00 00",
                    "66 0f 1f 84 00 00 00 00 00", "66 2e 0f 1f 84 00 00 00 00 00")}:
                raise ValueError(f"unrecognized alignment nop at {pc:#x}")
            text = f"nop {len(raw)}"
        rows[pc] = len(raw), text
        cursor += len(raw)
    if cursor != end or not labels <= rows.keys():
        raise ValueError("incomplete function or direct branch outside linked search")
    return rows, labels, functions, sum(syms["nv_refine"]), sum(syms["nv_policy_before_target"])


def generate(binary, module_dir):
    rows, labels, functions, refine_end, policy_end = decode(binary)
    policy_start = min(rows)
    split = next(pc for pc, name in functions.items() if name == "nv_split_cell")
    refine = next(pc for pc, name in functions.items() if name == "nv_refine")
    recover = next(pc for pc, name in functions.items() if name == "nv_recover_ptn")
    autom = next(pc for pc, name in functions.items() if name == "isautom")
    def label(pc):
        if pc == autom:
            return "isautom"
        if autom < pc:
            return f"A{pc-autom:x}"
        if recover <= pc < split:
            return f"R{pc-recover:x}"
        if policy_start <= pc < policy_end:
            return f"P{pc-policy_start:x}"
        return f"L{pc-split:x}" if split <= pc < refine_end else f"L{pc:x}"
    lines, pcs, sizes = [], [], []
    chunks = []
    module_dir.mkdir(exist_ok=True, parents=True)
    for pc, (size, text) in rows.items():
        if pc in {policy_end, recover, split, refine, refine_end, autom}:
            if lines:
                chunks.append(lines)
                lines = []
            if pc == policy_end:
                policy_chunk = len(chunks)
            elif pc == recover:
                recover_chunk = len(chunks)
            elif pc == split:
                split_chunk = len(chunks)
            elif pc == refine:
                refine_chunk = len(chunks)
            elif pc == refine_end:
                after_chunk = len(chunks)
            else:
                autom_chunk = len(chunks)
        if pc in labels:
            lines.append(f"{label(pc)}:")
            pcs.append(pc)
            sizes.append(1)
        text = re.sub(r"\bL([0-9a-f]+)$", lambda m: label(int(m[1], 16)), text)
        lines.append("  " + text)
        pcs.append(pc)
        sizes.append(size)
        if len(lines) >= 40:
            chunks.append(lines)
            lines = []
    if lines:
        chunks.append(lines)
    modules = []
    for offset in range(0, len(chunks), 8):
        name = f"SearchCode{offset//8:02d}"
        modules.append(name)
        with (module_dir / (name + ".lean")).open("w") as output:
            print("import Kraken.X64.Parser\nopen Kraken.X64.Parser\nnamespace NautyVerified.Standalone.LinkedSearch", file=output)
            for i, lines in enumerate(chunks[offset:offset + 8], start=offset):
                print(f"def part{i} : Program := ⸨prog|\n" + "\n".join(lines) + "\n⸩", file=output)
            print("end NautyVerified.Standalone.LinkedSearch", file=output)
    for name in modules:
        print(f"import {name}")
    print("import AutomProgram\nimport SplitProgram\nimport PolicyProgram\nimport RecoverProgram\nimport SearchLayout\nnamespace NautyVerified.Standalone.LinkedSearch\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0")
    def parts(lo, hi):
        return " ++ ".join(f"part{i}" for i in range(lo, hi))
    print("theorem linked_policy_instructions : " + parts(0, policy_chunk) + " = policyProgram := rfl")
    print("def untilRecover : Program := " + parts(policy_chunk, recover_chunk))
    print("theorem linked_recover_instructions : " + parts(recover_chunk, split_chunk) + " = recoverProgram := rfl")
    print("def untilSplit : Program := untilRecover ++ recoverProgram")
    print("def beforeSplit : Program := policyProgram ++ untilSplit")
    print("def untilAutom : Program := " + parts(after_chunk, autom_chunk))
    print("theorem linked_autom_instructions : " + parts(autom_chunk, len(chunks)) + " = automProgram := rfl")
    print("def afterRefine : Program := untilAutom ++ (automProgram ++ [])")
    print("def afterSplit : Program := refineProgram ++ afterRefine")
    print("theorem linked_refine_instructions : " + parts(refine_chunk, after_chunk) + " = refineProgram := rfl")
    print("theorem linked_split_instructions : " + parts(split_chunk, refine_chunk) + " = splitProgram := rfl")
    print("def search : Program := beforeSplit ++ (splitProgram ++ afterSplit)")
    # A packed width table gives the kernel constant-size arithmetic terms per
    # lookup. Reducing an Array literal at each directive expands its pushes.
    assert all(0 < width < 16 for width in sizes)
    packed = sum(width << (4 * i) for i, width in enumerate(sizes))
    print(f"private def packedWidths : Nat := 0x{packed:x}")
    print("private def width (i : Nat) := max 1 ((packedWidths >>> (4 * i)) % 16)")
    print("@[instance_reducible] def layout : Kraken.WellFormedLayout search where")
    print(f"  start := {pcs[0]}")
    print("  instrSize := width\n  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left ..)")
    print("  no_overflow := by\n    rw [layout_size, width_list]\n    decide +kernel\n  unique_labels := by decide +kernel")
    print("def executable := layout.apply search")
    print("theorem instruction_addresses : executable.withAddresses.map (·.addr) =")
    print(f"  {pcs} := by\n  rw [executable_widthAddresses, executable, layout_widths]\n  decide +kernel")
    increments = [pc for pc, (_, text) in rows.items() if text == "incq 184(%r14)"]
    if len(increments) != 1:
        raise ValueError("expected the 64-bit canonical-update increment in the linked policy")
    print(f"def canupdatesIndex : Nat := {pcs.index(increments[0]) + int(increments[0] in labels)}")
    for pc, name in functions.items():
        print(f"def {name} : Nat := {pcs.index(pc)}")
    print("""private instance fullLayout : Kraken.WellFormedLayout (beforeSplit ++ (splitProgram ++ afterSplit)) := layout

theorem split_execution {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 (splitLayout.apply splitProgram)) post s) :
    Eventually (step1 executable) post s := by
  apply embed_middle (pre := beforeSplit) (mid := splitProgram) (postCode := afterSplit)
    (middle := splitLayout) (whole := fullLayout) (P := post) (state := s) _ _ h
  · apply middle_equal <;> decide +kernel
  · decide +kernel

private instance pairLayout : Kraken.WellFormedLayout (beforeSplit ++ (splitRefineProgram ++ afterRefine)) :=
  layout

theorem refine_execution {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 (splitRefineLayout.apply splitRefineProgram)) post s) :
    Eventually (step1 executable) post s := by
  apply embed_middle (pre := beforeSplit) (mid := splitRefineProgram) (postCode := afterRefine)
    (middle := splitRefineLayout) (whole := pairLayout) (P := post) (state := s) _ _ h
  · apply middle_equal <;> decide +kernel
  · decide +kernel

theorem recover_execution {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 (recoverLayout.apply recoverProgram)) post s) :
    Eventually (step1 executable) post s := by
  let pre := policyProgram ++ untilRecover
  let tail := splitProgram ++ afterSplit
  let whole : Kraken.WellFormedLayout (pre ++ (recoverProgram ++ tail)) := layout
  apply embed_middle (pre := pre) (mid := recoverProgram) (postCode := tail)
    (middle := recoverLayout) (whole := whole) (P := post) (state := s) _ _ h
  · apply middle_equal <;> decide +kernel
  · decide +kernel

theorem autom_execution {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 (automLayout.apply automProgram)) post s) :
    Eventually (step1 executable) post s := by
  let pre := beforeSplit ++ (splitProgram ++ (refineProgram ++ untilAutom))
  let whole : Kraken.WellFormedLayout (pre ++ (automProgram ++ [])) := layout
  apply embed_middle (pre := pre) (mid := automProgram) (postCode := [])
    (middle := automLayout) (whole := whole) (P := post) (state := s) _ _ h
  · apply middle_equal <;> decide +kernel
  · decide +kernel

abbrev afterPolicy : Program := untilSplit ++ (splitProgram ++ afterSplit)

theorem policy_execution {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 (policyLayout.apply policyProgram)) post s) :
    Eventually (step1 executable) post s := by
  let whole : Kraken.WellFormedLayout ([] ++ (policyProgram ++ afterPolicy)) := layout
  apply embed_middle (pre := []) (mid := policyProgram) (postCode := afterPolicy)
    (middle := policyLayout) (whole := whole) (P := post) (state := s) _ _ h
  · apply middle_equal <;> decide +kernel
  · decide +kernel

end NautyVerified.Standalone.LinkedSearch""")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary", type=Path)
    ap.add_argument("module_dir", type=Path)
    args = ap.parse_args()
    generate(args.binary, args.module_dir)
