"""Extract the linked singleton split, with complete symbol byte coverage."""
import argparse
import re
import subprocess
from pathlib import Path


def extract(elf, name, base_pc=None, external_target=None, *, prefix="L"):
    def command(*args):
        return subprocess.check_output([*args, elf], text=True)

    symbol = re.search(rf"(?m)^([\da-f]+) ([\da-f]+) T {name}$", command("nm", "-S"))
    if symbol is None:
        raise ValueError(f"{name} symbol missing")
    start, length = (int(x, 16) for x in symbol.groups())
    section = re.search(r"(?m)^\s*\d+\s+\.text\s+(\w+)\s+(\w+)\s+\w+\s+(\w+)", command("objdump", "-h"))
    if section is None:
        raise ValueError("missing .text")
    size, base, offset = (int(x, 16) for x in section.groups())
    if not base <= start < start + length <= base + size:
        raise ValueError(f"{name} outside .text")
    base_pc = start if base_pc is None else base_pc
    data = elf.read_bytes()
    decoded = {}
    targets = {start}
    next_pc = start
    for line in command("llvm-objdump", f"--disassemble-symbols={name}").splitlines():
        match = re.fullmatch(r"\s*([a-f0-9]+):\s+([a-f0-9 ]+)\t(.+)", line)
        if match is None:
            continue
        pc, encoding, text = match.groups()
        pc = int(pc, 16)
        if pc >= start + length:
            break
        encoding = bytes.fromhex(encoding)
        at = offset + pc - base
        if pc != next_pc or not encoding or data[at:at + len(encoding)] != encoding:
            raise ValueError(f"incomplete or inconsistent disassembly at {pc:#x}")
        text = " ".join(text.split("#", 1)[0].split())
        if text.startswith(("j", "call")):
            op, target = text.split(maxsplit=1)
            address = int(target.split()[0], 16)
            if op.startswith("call"):
                if address != external_target or encoding[0] != 0xe8 or len(encoding) != 5 or (
                    pc + 5 + int.from_bytes(encoding[1:], "little", signed=True) != address
                ):
                    raise ValueError(f"unrecognized direct call at {pc:#x}")
            else:
                targets.add(address)
            text = f"{op} {prefix}{address-base_pc:x}"
        decoded[pc] = len(encoding), text
        next_pc += len(encoding)
    if next_pc != start + length or not targets <= decoded.keys():
        raise ValueError("incomplete function or jump outside the function")
    lines, pcs, sizes = [], [], []
    for pc, (size, text) in decoded.items():
        if pc in targets:
            lines.append(f"{prefix}{pc-base_pc:x}:")
            pcs.append(pc)
            sizes.append(1)
        lines.append("  " + text)
        pcs.append(pc)
        sizes.append(size)
    return start, length, lines, pcs, sizes


def emit_program(name, lines):
    print(f"def {name} : Program := ⸨prog|\n" + "\n".join(lines) + "\n⸩")


def emit_layout(name, program, start, pcs, sizes):
    print(f"private def {name}Sizes : Array Nat := #{sizes}")
    print(f"@[instance_reducible] def {name} : Kraken.WellFormedLayout {program} where")
    print(f"  start := {start}")
    print(f"  instrSize i := max 1 ({name}Sizes[i]?.getD 1)")
    print("  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)")
    print("  no_overflow := by decide +kernel")
    print("  unique_labels := by decide +kernel")
    print(f"example : (List.range {program}.length).map ({name}.apply {program}).addrOf =")
    print(f"    {pcs} := by decide +kernel")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()

    start, length, lines, pcs, sizes = extract(args.elf, "nv_split_cell")
    print("import Kraken.X64.Parser\nimport Kraken.X64.OmniSemantics")
    print("open Kraken.X64.Parser\nnamespace NautyVerified.Standalone")
    emit_program("splitProgram", lines)
    emit_layout("splitLayout", "splitProgram", start, pcs, sizes)
    refine_pc, _, refine_lines, refine_pcs, refine_sizes = extract(
        args.elf, "nv_refine", start, start)
    if refine_pc != start + length:
        raise ValueError("nv_refine and nv_split_cell must be consecutive")
    emit_program("refineProgram", refine_lines)
    print("def splitRefineProgram : Program := splitProgram ++ refineProgram")
    emit_layout("splitRefineLayout", "splitRefineProgram", start,
                pcs + refine_pcs, sizes + refine_sizes)
    calls = [i + len(pcs) for i, line in enumerate(refine_lines) if line.startswith("  call")]
    if len(calls) != 1:
        raise ValueError("expected one direct call from nv_refine to nv_split_cell")
    print(f"def splitCallIndex : Nat := {calls[0]}")
    print("end NautyVerified.Standalone")


if __name__ == "__main__":
    main()
