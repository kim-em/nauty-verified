"""Full-output check of a dense (or, with --sparse, sparse) ELF on every corpus instance: each
output's sha256 must equal the manifest's `dense_output_sha256` (`sparse_output_sha256`;
HexGraphIso's `expected`), with exit status 0.

  python3 -I outcheck.py ELF [--sparse] [--workers 16]

Prints one line per mismatch and a summary `OK k/149` or `FAIL ...`. Not trusted.
"""
import argparse, hashlib, json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
VO = HERE.parents[1]
INPUTS = VO.parents[2] / "opt-bench/.lake/verified-opt/inputs"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("elf", type=Path)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--inputs", type=Path, default=INPUTS)
    ap.add_argument("--sparse", action="store_true")
    a = ap.parse_args()
    elf = a.elf.resolve()
    graphs = json.load(open(VO / "corpus/manifest.json"))["graphs"]

    def one(g):
        kind = "sparse" if a.sparse else "dense"
        inp = a.inputs / f"{g['name']}.{kind}.in"
        with open(inp, "rb") as f:
            r = subprocess.run([elf], stdin=f, capture_output=True, timeout=600)
        got = hashlib.sha256(r.stdout).hexdigest()
        ok = r.returncode == 0 and got == g[f"{kind}_output_sha256"]
        return g["name"], ok, r.returncode

    with ThreadPoolExecutor(a.workers) as ex:
        res = list(ex.map(one, graphs))
    bad = [x for x in res if not x[1]]
    for name, _, rc in bad:
        print(f"MISMATCH {name} (exit {rc})")
    print(f"OK {len(res) - len(bad)}/{len(res)}" if not bad else f"FAIL {len(bad)}/{len(res)}")
    sys.exit(1 if bad else 0)


main()
