"""Check both CompCert builds against each recorded full-output digest."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys

BENCH = Path(__file__).resolve().parents[1] / "threeway"
sys.path.insert(0, str(BENCH))
from run import BUILD, bliss, load_cases, sha


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("baseline", type=Path)
    ap.add_argument("mixed", type=Path)
    args = ap.parse_args()
    graphs = load_cases() + bliss.cases(BUILD/"bliss")
    expected = {}
    for directory in ["results", "published"]:
        with (BENCH/directory/"cases.csv").open() as manifest:
            for row in csv.DictReader(manifest):
                expected[row["case"]] = row
    for case, data, _ in graphs:
        row = expected.pop(case)
        if sha(data) != row["input_sha256"]:
            raise ValueError(f"{case}: input differs")
        for binary in [args.baseline, args.mixed]:
            output = subprocess.check_output([binary.resolve()], input=data, timeout=60)
            if sha(output) != row["output_sha256"]:
                raise ValueError(f"{case}: {binary} output differs")
    if expected:
        raise ValueError(f"missing {len(expected)} graphs")
    print(f"Both executables matched the recorded full outputs on {len(graphs)} graphs.")


if __name__ == "__main__":
    main()
