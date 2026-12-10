"""Read the two linked symbols with LLVM objdump; emit a Kraken Program."""
from pathlib import Path
import re
import struct
import subprocess
import sys


def output(*args):
    return subprocess.check_output(args, text=True)


def extract(binary):
    decoded = output("llvm-objdump", "--disassemble-symbols=isautom,nextelement", binary)
    instructions = {}
    labels = {}
    symbols = {}
    for line in decoded.splitlines():
        header = re.fullmatch(r"([a-f0-9]+) <(\w+)>:", line)
        if header:
            address, name = header.groups()
            symbols[int(address, 16)] = name
            labels[int(address, 16)] = name
            continue
        match = re.fullmatch(r"\s*([a-f0-9]+):\s+([0-9a-f ]+)\t(.+)", line)
        if match:
            address, raw, instruction = match.groups()
            instructions[int(address, 16)] = (bytes.fromhex(raw), instruction.split("#")[0].strip())
    if set(symbols.values()) != {"isautom", "nextelement"}:
        raise ValueError("missing linked symbols")

    # Ensure the disassembly accounts for every byte in each symbol.
    nm = output("nm", "-S", binary)
    sections = output("objdump", "-h", binary)
    contents = binary.read_bytes()

    def section_bytes(section, start, length):
        match = re.search(rf"\s\.{section}\s+(\w+)\s+(\w+)\s+\w+\s+(\w+)", sections)
        size, vma, offset = (int(x, 16) for x in match.groups())
        if not vma <= start <= start + length <= vma + size:
            raise ValueError(f"address {start:#x} is outside .{section}")
        at = offset + start - vma
        return contents[at:at + length]

    covered = set()
    for start, name in symbols.items():
        size = int(re.search(rf"(?m)^{start:016x} (\w+) T {name}$", nm)[1], 16)
        pc = start
        while pc < start + size:
            raw = instructions[pc][0]
            if not raw or raw != section_bytes("text", pc, len(raw)):
                raise ValueError(f"instruction bytes disagree at {pc:#x}")
            covered.add(pc)
            pc += len(raw)
        if pc != start + size:
            raise ValueError(f"instruction crosses the end of {name}")
    if covered != instructions.keys():
        raise ValueError("unexpected instructions outside the selected symbols")

    starts = {name: addr for addr, name in symbols.items()}
    calls = []
    lines = {}
    bit_addresses = set()
    for address, (raw, instruction) in instructions.items():
        op, *args = instruction.split(maxsplit=1)
        if op.startswith(("j", "call")):
            target = int(re.fullmatch(r"0x([a-f0-9]+) <[^>]+>", args[0])[1], 16)
            if target not in instructions:
                raise ValueError(f"unmodeled target {target:#x}")
            if op.startswith("call"):
                calls.append(symbols.get(target))
            label = labels.setdefault(target, f"L{len(labels)}")
            lines[address] = f"{op} {label}"
        elif op in {"nopl", "nopw", "nop"}:
            lines[address] = f"nop {len(raw)}"
        else:
            table = re.search(r"(\d+)\(,%rcx,8\)", instruction)
            if table:
                bit_addresses.add(int(table[1]))
            lines[address] = " ".join([op, *args])
    if calls != ["nextelement"]:
        raise ValueError(f"unexpected calls {calls}")
    table, = bit_addresses
    # Verify the absolute address actually denotes the 64 MSB-first masks in the ELF.
    masks = struct.unpack("<64Q", section_bytes("rodata", table, 512))
    if masks != tuple(1 << i for i in reversed(range(64))):
        raise ValueError("incorrect bit mask table")

    # Keep the other text between the two symbols opaque. No branch or
    # fallthrough from either function enters this interval.
    blocks = {"isautom": [], "nextelement": []}
    sizes = []
    addresses = []
    previous_end = None
    previous_op = None
    for address, instruction in sorted(lines.items()):
        if address in symbols:
            block = blocks[symbols[address]]
        if address == starts["nextelement"]:
            if previous_end is None or previous_op != "retq":
                raise ValueError("caller does not end in retq")
            gap = address - previous_end
            if gap < 0:
                raise ValueError("overlapping symbols")
            addresses.append(previous_end)
            sizes.append(1)  # the opaque interval is a data directive
        if address in labels:
            block.append(labels[address] + ":")
            addresses.append(address)
            sizes.append(1)  # Kraken assigns zero size to labels
        block.append("  " + instruction)
        addresses.append(address)
        sizes.append(len(instructions[address][0]))
        previous_end = address + sizes[-1]
        previous_op = instruction
    return table, blocks, sizes, addresses, starts, gap


if __name__ == "__main__":
    print("import Kraken.X64.Parser\nimport Kraken.X64.OmniSemantics\nopen Kraken.X64.Parser\n")
    for opt in ("O2", "Os"):
        table, blocks, sizes, addresses, starts, gap = extract(Path(sys.argv[1]) / opt / "dense")
        print(f"def table{opt} : BitVec 64 := {table}")
        for name, block in blocks.items():
            print(f"def {name}{opt} : Program := ⸨prog|")
            print("\n".join(block))
            print("⸩")
        print(f"def prog{opt} : Program := isautom{opt} ++ [.word {gap} (.int64 0)] ++ nextelement{opt}")
        print(f"private def sizes{opt} : Array Nat := #{sizes}")
        print(f"@[instance_reducible] def layout{opt} : Kraken.WellFormedLayout prog{opt} where")
        print(f"  start := {starts['isautom']}")
        print(f"  instrSize i := max 1 (sizes{opt}[i]?.getD 1)")
        print("  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)")
        print("  no_overflow := by decide +kernel")
        print("  unique_labels := by decide +kernel")
        print(f"example : (List.range prog{opt}.length).map (layout{opt}.apply prog{opt}).addrOf =")
        print(f"    {addresses} := by decide +kernel")
    print("abbrev leafProgram := nextelementO2")
