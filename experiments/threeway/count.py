"""Count the replaced calls in an untimed twin and recheck its full output."""
import argparse
import csv
import os
from pathlib import Path
import subprocess

from run import BUILD, ROOT, bliss, load_cases, sha

HERE = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path)
    ap.add_argument("manifests", nargs="+", type=Path)
    args = ap.parse_args()
    compiled = BUILD / "count"
    objects = BUILD / "O2"
    units = ["nauty", "naugraph", "schreier", "naurng", "dense_main", "zalloc",
             "io_stdio", "timer", "nautil", "leaf"]
    subprocess.run(["clang", "-O2", "-fno-pie", "-no-pie", "-DWORDSIZE=64",
                    "-I", ROOT/"c/nauty-2.9.3", "-Wl,--wrap=nextelement", "-Wl,--wrap=densenauty",
                    HERE/"count.c", *(objects/(u+".o") for u in units), "-o", compiled], check=True)
    graphs = load_cases() + bliss.cases(BUILD/"bliss")
    expected = {}
    for p in args.manifests:
        with p.open() as f:
            expected.update({r["case"]:r for r in csv.DictReader(f)})
    env = dict(os.environ)
    env.pop("NV_REPS", None)
    with args.out.open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["case","replaced_calls","status"])
        for name, data, _ in graphs:
            if name not in expected:
                continue
            row = expected[name]
            if sha(data) != row["input_sha256"]:
                raise ValueError(f"input changed for {name}")
            try:
                r = subprocess.run([compiled], input=data, capture_output=True, timeout=20, check=True, env=env)
            except subprocess.TimeoutExpired:
                writer.writerow([name, "", "timeout"])
                continue
            if sha(r.stdout) != row["output_sha256"]:
                raise ValueError(f"diagnostic disagrees for {name}")
            writer.writerow([name,int(r.stderr),"ok"])


if __name__ == "__main__":
    main()
