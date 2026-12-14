"""Check both dense CompCert builds against each recorded full-output digest.
With --sparse, also run the same graphs, in the sparse harness's encoding,
through the stock sparse build (whose output is proved to be expectedSparse) and
the sparse hybrid, and require byte-identical output. Every run must exit 0 with
empty standard error (the static hybrids' runtime traps exit 127 without output)."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys

BENCH = Path(__file__).resolve().parents[1] / "threeway"
sys.path.insert(0, str(BENCH))
from run import BUILD, bliss, load_cases, sha


def run(binary, data):
    """Standard output of one run; fails unless it exits 0 with empty standard error."""
    proc = subprocess.run([binary.resolve()], input=data, capture_output=True, timeout=60)
    if proc.returncode != 0 or proc.stderr:
        raise ValueError(f"{binary}: exit {proc.returncode}, stderr {proc.stderr[:200]!r}")
    return proc.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("baseline", type=Path)
    ap.add_argument("mixed", type=Path)
    ap.add_argument("--sparse", nargs=2, type=Path, metavar=("BASELINE", "MIXED"))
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
            output = run(binary, data)
            if sha(output) != row["output_sha256"]:
                raise ValueError(f"{case}: {binary} output differs")
    if expected:
        raise ValueError(f"missing {len(expected)} graphs")
    print(f"Both executables matched the recorded full outputs on {len(graphs)} graphs.")
    if args.sparse:
        baseline, mixed = args.sparse
        for case, data, _ in graphs:
            encoded = "".join(f"{x}\n" for x in sparse_encoding(data)).encode()
            reference = run(baseline, encoded)
            output = run(mixed, encoded)
            if output != reference:
                raise ValueError(f"{case}: sparse hybrid output differs from the stock sparse build")
        print(f"The sparse hybrid matched the stock sparse build on the same {len(graphs)} graphs.")


def sparse_encoding(data):
    """Re-encode a dense harness input (n, colours, m, edge pairs) for the sparse harness."""
    words = [int(w) for w in data.split()]
    n = words[0]
    colors = words[1:1+n]
    m = words[1+n]
    pairs = words[2+n:2+n+2*m]
    rows = [set() for _ in range(n)]
    for a, b in zip(pairs[::2], pairs[1::2]):
        if a != b:
            rows[a].add(b)
            rows[b].add(a)
    out = [n, *colors, *(len(r) for r in rows)]
    for r in rows:
        out += sorted(r)
    return out


if __name__ == "__main__":
    main()
