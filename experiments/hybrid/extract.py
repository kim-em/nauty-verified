"""Decode the linked leaf and derive Kraken's per-instruction layout."""
from pathlib import Path
import re
import subprocess
import sys

from build import section, symbol


def extract(binary, name="nextelement", prefix="L", externals=()):
    """Decode symbol `name`. Its internal labels are `{prefix}7`, `{prefix}8`, ... A branch or
    call whose target is the start of one of the symbols `externals` names that symbol."""
    start, size = symbol(binary, name)
    base, code = section(binary, ".text")
    external = {symbol(binary, e)[0]: e for e in externals}
    dis = subprocess.check_output(["llvm-objdump", "-d", f"--start-address={start}",
                                   f"--stop-address={start+size}", binary], text=True)
    labels = {start: name}
    instructions = {}
    cursor = start
    for line in dis.splitlines():
        row = re.fullmatch(r"\s*([a-f0-9]+):\s+([a-f0-9 ]+)\t(.+)", line)
        if not row:
            continue
        addr = int(row[1], 16)
        raw = bytes.fromhex(row[2])
        if addr != cursor or not raw or raw != code[addr-base:addr-base+len(raw)]:
            raise ValueError("incomplete or inconsistent disassembly")
        op, *args = row[3].split("#")[0].split(maxsplit=1)
        if op.startswith("j") or (externals and op.startswith("call")):
            target = int(re.fullmatch(r"0x([0-9a-f]+) <[^>]+>", args[0].strip())[1], 16)
            if target in external:
                args = [external[target]]
            elif op.startswith("call"):
                raise ValueError("call to a target that is not a listed symbol")
            else:
                # Preserve the pilot's internal label spelling for its symbolic proof.
                args = [labels.setdefault(target, f"{prefix}{6+len(labels)}")]
        instructions[addr] = (len(raw), " ".join([op, *args]).strip())
        cursor += len(raw)
    if cursor != start+size or not labels.keys() <= instructions.keys():
        raise ValueError("missing instruction or branch outside leaf")
    lines, sizes, addresses = [], [], []
    for addr, (length, instr) in instructions.items():
        if addr in labels:
            lines.append(labels[addr]+":")
            sizes.append(1)
            addresses.append(addr)
        lines.append("  "+instr)
        sizes.append(length)
        addresses.append(addr)
    return start, lines, sizes, addresses


if __name__ == "__main__":
    # The optional symbol selects another linked routine (default nextelement), then an
    # optional label prefix (default L) and the symbols its branches and calls may target.
    symbol_name = sys.argv[3] if len(sys.argv) > 3 else "nextelement"
    prefix = sys.argv[4] if len(sys.argv) > 4 else "L"
    start, lines, sizes, addresses = extract(Path(sys.argv[1]), symbol_name, prefix, sys.argv[5:])
    name = sys.argv[2] if len(sys.argv) > 2 else "leafProgram"
    print("import Kraken.X64.Parser\nimport Kraken.X64.OmniSemantics\nopen Kraken.X64.Parser")
    print(f"def {name} : Program := ⸨prog|")
    print("\n".join(lines))
    print("⸩")
