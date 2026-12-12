"""Contention-robust comparison of ELFs: user-mode instructions retired (deterministic),
cycles and user CPU time, per instance of the benchmark lane's pinned corpus, via ucount.c.

  python3 counts.py OUT.json dense|sparse BASE_ELF CAND_ELF [--inputs DIR] [--rounds N]

Every candidate run's stdout must equal the baseline's byte for byte. Instructions are
summed over instances (total ratio) and compared per instance (paired geomean). Exploration
only: the benchmark lane's wall-clock runs remain the frame metric.
"""
import argparse, json, math, os, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUTS = ROOT.parent / "opt-bench/.lake/verified-opt/inputs"


def ucount():
    exe = ROOT / ".lake/ucount"
    src = HERE / "ucount.c"
    if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-o", exe, src], check=True)
    return exe


def run(exe, elf, inp):
    with open(inp, "rb") as i:
        p = subprocess.run([exe, elf], stdin=i, capture_output=True, check=True)
    tag, ins, cyc, us = p.stderr.decode().strip().splitlines()[-1].split()
    assert tag == "ucount"
    return int(ins), int(cyc), int(us), p.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("variant", choices=["dense", "sparse"])
    ap.add_argument("base", type=Path)
    ap.add_argument("cand", type=Path)
    ap.add_argument("--inputs", type=Path, default=INPUTS)
    ap.add_argument("--rounds", type=int, default=1, help="cycles/utime take the minimum over rounds")
    a = ap.parse_args()
    a.base, a.cand = a.base.resolve(), a.cand.resolve()
    exe = ucount()
    rows = []
    for inp in sorted(a.inputs.glob(f"*.{a.variant}.in")):
        r = {}
        for label, elf in (("base", a.base), ("cand", a.cand)):
            obs = [run(exe, elf, inp) for _ in range(a.rounds)]
            r[label] = dict(ins=min(o[0] for o in obs), cyc=min(o[1] for o in obs), us=min(o[2] for o in obs))
            r[label + "_out"] = obs[0][3]
        if r["base_out"] != r["cand_out"]:
            sys.exit(f"output mismatch on {inp.name}")
        rows.append(dict(name=inp.name, base=r["base"], cand=r["cand"]))
    summ = {}
    for k in ("ins", "cyc", "us"):
        b = [x["base"][k] for x in rows]; c = [x["cand"][k] for x in rows]
        pairs = [(x, y) for x, y in zip(b, c) if x > 0 and y > 0]
        summ[k] = dict(base_total=sum(b), cand_total=sum(c), total_ratio=sum(b) / sum(c),
                       paired_geomean=math.exp(sum(math.log(x / y) for x, y in pairs) / len(pairs)))
    rep = dict(base=str(a.base), cand=str(a.cand), variant=a.variant, instances=len(rows),
               note="ratios are base/candidate: above 1 means the candidate does less", summary=summ, rows=rows)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    a.out.write_text(json.dumps(rep, indent=1) + "\n")
    print(json.dumps(dict(instances=len(rows), summary=summ), indent=1))


if __name__ == "__main__":
    main()
