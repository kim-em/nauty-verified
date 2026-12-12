"""Count user-space instructions retired (and user CPU time) for dense ELFs on
the 214-graph benchmark corpus. Instruction counts are deterministic for these
programs, so one run per graph suffices; this is the comparison metric on the
saturated host, where wall time is noise.

usage: icount.py ICOUNT_TOOL ELF [ELF...]   (prints per-ELF totals and the
paired geometric-mean ratio of each ELF against the first)"""
import math
from pathlib import Path
import subprocess
import sys

BENCH = Path(__file__).resolve().parents[2] / "threeway"
sys.path.insert(0, str(BENCH))
from run import BUILD, bliss, load_cases  # noqa: E402


def measure(tool, elf, data):
    run = subprocess.run([str(tool), str(elf)], input=data, capture_output=True, timeout=120, check=True)
    instructions, usec = run.stderr.decode().split()[-2:]
    return int(instructions), int(usec), run.stdout


def main():
    tool, *elfs = map(Path, sys.argv[1:])
    graphs = load_cases() + bliss.cases(BUILD / "bliss")
    counts = {elf: [] for elf in elfs}
    for case, data, _ in graphs:
        outputs = set()
        for elf in elfs:
            ins, usec, out = measure(tool, elf, data)
            counts[elf].append((ins, usec))
            outputs.add(out)
        if len(outputs) != 1:
            raise ValueError(f"{case}: outputs differ")
    base = counts[elfs[0]]
    for elf in elfs:
        rows = counts[elf]
        total = sum(i for i, _ in rows)
        user = sum(u for _, u in rows) / 1e6
        geo = math.exp(sum(math.log(b[0] / r[0]) for b, r in zip(base, rows)) / len(rows))
        print(f"{elf}: {total/1e9:.3f} G instructions, {user:.2f} s user; "
              f"total ratio {sum(b for b, _ in base)/total:.3f}x, paired geomean {geo:.3f}x")


if __name__ == "__main__":
    main()
