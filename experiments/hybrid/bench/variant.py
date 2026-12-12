"""Exploration only (never a frame): build an unproved dense variant with
CompCert4Lean (track 1's explore.build), optionally swapping named functions for
gcc -O2 code (proxy.sh) as a stand-in for hand-written assembly.

usage: variant.py COMPCERT OUT_DIR NAME [--gcc FN ...]
NAME is a track-1 candidate (window2, trivout, ...) or one of the extras below."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments/optimization"))
from c_source import CANDIDATES, replace_once  # noqa: E402
from explore import build  # noqa: E402


def global_trivout(original):
    return replace_once(CANDIDATES["trivout"](original), "static long\nrefine_trivial(", "long\nrefine_trivial(")


def global_bestcell(original):
    return replace_once(CANDIDATES["window2"](original), "static int\nbestcell(", "int\nbestcell(")


EXTRA = {"trivout-global": global_trivout, "bestcell-global": global_bestcell}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("compcert", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("name")
    ap.add_argument("--gcc", nargs="*", default=[])
    args = ap.parse_args()
    rewrite = EXTRA.get(args.name) or CANDIDATES[args.name]
    out = args.out.resolve()
    with tempfile.TemporaryDirectory() as work:
        build("dense", {"naugraph": rewrite}, args.compcert.resolve(), [ROOT / ".lake/guard-headers"],
              Path(work), out / "compcert")
    if args.gcc:
        source = out / "naugraph.c"
        source.write_text(rewrite(ROOT / "c/nauty-2.9.3/naugraph.c"))
        subprocess.run([HERE / "proxy.sh", out / "compcert/dense.s", source, out / "proxy", *args.gcc], check=True)


if __name__ == "__main__":
    main()
