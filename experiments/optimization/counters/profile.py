"""Per-function cycle profiles of dense or sparse ELFs over the benchmark corpus.

    python3 counters/profile.py dense|sparse ELF... [--rounds N] [--period P] [--cpu C]

Runs each ELF on every corpus input of the variant under `psample` (cycle-sampled user-mode
instruction pointers, works for static ELFs), attributes the samples to the ELF's symbols, and
prints one table: estimated cycles per function (samples * period), per ELF, largest first.
Functions inlined by a compiler are counted in their caller.
"""
import argparse, bisect, collections, os, subprocess, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUTS = ROOT.parent / "opt-bench/.lake/verified-opt/inputs"


def symbols(elf):
    syms = []
    for line in subprocess.check_output(["nm", "-n", str(elf)], text=True).splitlines():
        p = line.split()
        if len(p) == 3 and p[1] in "tTwW":
            syms.append((int(p[0], 16), p[2]))
    return syms


def profile(elf, variant, rounds, period, psample):
    syms = symbols(elf)
    addrs = [a for a, _ in syms]
    with tempfile.NamedTemporaryFile("r", suffix=".pcs") as tmp:
        env = {**os.environ, "PSAMPLE_PERIOD": str(period)}
        for _ in range(rounds):
            for f in sorted(INPUTS.glob(f"*.{variant}.in")):
                with f.open("rb") as i:
                    subprocess.run([str(psample), tmp.name, str(elf)], stdin=i,
                                   stdout=subprocess.DEVNULL, env=env, check=True)
        pcs = [int(l, 16) for l in Path(tmp.name).read_text().split()]
    c = collections.Counter()
    for pc in pcs:
        k = bisect.bisect_right(addrs, pc) - 1
        c[syms[k][1] if k >= 0 else "<other>"] += 1
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("variant", choices=["dense", "sparse"])
    ap.add_argument("elfs", nargs="+", type=Path)
    ap.add_argument("--rounds", type=int, default=1)
    ap.add_argument("--period", type=int, default=200000)
    ap.add_argument("--cpu", type=int)
    ap.add_argument("--psample", type=Path, default=ROOT / ".lake/psample")
    ap.add_argument("--top", type=int, default=25)
    a = ap.parse_args()
    if a.cpu is not None:
        os.sched_setaffinity(0, {a.cpu})
    profs = [profile(e.resolve(), a.variant, a.rounds, a.period, a.psample) for e in a.elfs]
    names = sorted(set().union(*profs), key=lambda k: -max(p[k] for p in profs))
    scale = a.period / 1e6 / a.rounds
    print("Mcycles per round; columns: " + ", ".join(str(e) for e in a.elfs))
    print("  ".join(f"{sum(p.values()) * scale:10.1f}" for p in profs) + "  total")
    for k in names[:a.top]:
        print("  ".join(f"{p[k] * scale:10.1f}" for p in profs) + f"  {k}")


if __name__ == "__main__":
    main()
