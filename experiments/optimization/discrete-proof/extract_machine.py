#!/usr/bin/env python3
"""Generate the Kraken instruction list and layout from a linked densenauty."""
import argparse
import re
import subprocess
from pathlib import Path


PREFIX = bytes.fromhex("""
    4c 63 54 24 10 31 c0 44 39 d0 74 18 83 3c 82 00 75 08
    89 04 81 48 ff c0 eb ed bf 4d 00 00 00 e9 00 00 00 00
    45 89 51 0c 41 c7 41 10 00 00 00 00 41 c7 41 14 00 00 00 00
    49 c7 41 18 01 00 00 00 49 c7 41 20 00 00 00 00
    41 c7 41 28 01 00 00 00 49 c7 41 30 00 00 00 00
    49 c7 41 38 01 00 00 00
""")


def read(binary):
    def command(*args):
        return subprocess.check_output([*args, binary], text=True)

    symbols = command("nm", "-S")
    start, size = (int(x, 16) for x in re.search(
        r"(?m)^([a-f\d]+) ([a-f\d]+) T densenauty$", symbols).groups())
    section_size, section_start, section_offset = (int(x, 16) for x in re.search(
        r"(?m)^\s*\d+\s+\.text\s+(\w+)\s+(\w+)\s+\w+\s+(\w+)",
        command("objdump", "-h")).groups())
    if not section_start <= start < start + size <= section_start + section_size:
        raise ValueError("densenauty is outside .text")
    data = Path(binary).read_bytes()
    first = section_offset + start - section_start
    prefix = data[first:first + len(PREFIX)]
    if prefix[:0x20] + bytes(4) + prefix[0x24:] != PREFIX:
        raise ValueError("linked partition or stats instruction bytes changed")
    exit_target = start + 0x24 + int.from_bytes(prefix[0x20:0x24], "little", signed=True)
    pc = start
    decoded = {}
    for line in command("llvm-objdump", "--disassemble-symbols=densenauty").splitlines():
        match = re.fullmatch(r"\s*([a-f0-9]+):\s+([a-f0-9 ]+)\t(.+)", line)
        if match is None:
            continue
        address, raw, instruction = match.groups()
        address = int(address, 16)
        raw = bytes.fromhex(raw)
        offset = section_offset + address - section_start
        if address != pc or not raw or raw != data[offset:offset + len(raw)]:
            raise ValueError(f"instruction coverage mismatch at {address:#x}")
        text = " ".join(instruction.split())
        if text == "stosq %rax, %es:(%rdi)" and raw == bytes.fromhex("48 ab"):
            text = "stosq"
        decoded[address] = (len(raw), text)
        pc += len(raw)
    if pc != start + size:
        raise ValueError("disassembly does not cover the densenauty symbol")
    labels = {start: "entry"}
    external = None
    for address, (width, instruction) in list(decoded.items()):
        op, *args = instruction.split(maxsplit=1)
        if not op.startswith("j"):
            continue
        target, name = re.fullmatch(r"0x([a-f0-9]+) <([^>]+)>", args[0]).groups()
        target = int(target, 16)
        if target not in decoded:
            if op != "jmp" or name != "exit@plt" or target != exit_target or target >= start or external is not None:
                raise ValueError(f"unexpected external target {target:#x}")
            external = target
        label = labels.setdefault(target, f"L{target-start:x}" if target in decoded else "externalExit")
        decoded[address] = (width, f"{op} {label}")
    if external is None:
        raise ValueError("missing exit@plt transfer")
    return start, external, labels, decoded


def generate(binary, whole=False):
    start, external, labels, decoded = read(binary)
    lines = []
    sizes = [1, 1]
    addresses = [external, external]
    for address, (width, instruction) in decoded.items():
        if not whole and address >= start + len(PREFIX):
            break
        if whole and address == start + len(PREFIX):
            lines.append("afterStats:")
            sizes.append(1)
            addresses.append(address)
        if address in labels:
            lines.append(labels[address] + ":")
            sizes.append(1)
            addresses.append(address)
        lines.append("  " + instruction)
        sizes.append(width)
        addresses.append(address)
    if not whole:
        lines.append("afterStats:")
        sizes.append(1)
        addresses.append(start + len(PREFIX))
    print("import Kraken.X64.Parser\nimport Kraken.X64.OmniSemantics")
    print("open Kraken.X64.Parser\nnamespace DiscreteMachine")
    print("def program : Program := ⸨prog| externalExit: ⸩ ++ [.word " + str(start-external) + " (.int64 0)] ++ ⸨prog|\n" + "\n".join(lines) + "\n⸩")
    print(f"private def sizes : Array Nat := #{sizes}")
    print("@[instance_reducible] def layout : Kraken.WellFormedLayout program where")
    print(f"  start := {external}")
    print("  instrSize i := max 1 (sizes[i]?.getD 1)")
    print("  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)")
    print("  no_overflow := by decide +kernel")
    print("  unique_labels := by decide +kernel")
    print("example : (List.range program.length).map (layout.apply program).addrOf =")
    print(f"    {addresses} := by decide +kernel")
    print("end DiscreteMachine")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--whole", action="store_true", help="decode the complete Kraken-compatible ELF")
    args = parser.parse_args()
    generate(args.binary, args.whole)
