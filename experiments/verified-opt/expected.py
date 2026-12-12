"""Expected output of every corpus instance, and the frame-0 agreement check.

For each instance and variant, the HexGraphIso entrant (role "hexgraphiso":
nvDenseBench / nvSparseExpected, which print HexGraphIso's `expected` /
`expectedSparse` write sequence) produces the expected output. Every other
entrant of the variant (stock CompCert, track 4) is run on the same input
and must reproduce it byte for byte: generators in order, labelling, orbits,
canonical graph, all eight statistics. The SHA-256 and length of the
expected output are written into the manifest, which bench.py checks every
run against. Untimed; runs WORKERS instances in parallel.

Usage: expected.py ENTRANTS.json [--manifest M] [--inputs DIR] [--out DIR] [--workers 8]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(exe, inp, timeout):
    with open(inp, "rb") as f:
        try:
            r = subprocess.run([exe], stdin=f, capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None
    if r.returncode or r.stderr:
        raise ValueError(f"{exe} on {inp}: exit {r.returncode}, stderr {r.stderr[:200]!r}")
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("entrants", type=Path)
    ap.add_argument("--manifest", type=Path, default=HERE / "corpus/manifest.json")
    ap.add_argument("--inputs", type=Path, default=ROOT / ".lake/verified-opt/inputs")
    ap.add_argument("--out", type=Path, default=ROOT / ".lake/verified-opt/expected")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout", type=float, default=1800)
    args = ap.parse_args()
    manifest = json.loads(args.manifest.read_text())
    entrants = json.loads(args.entrants.read_text())
    args.out.mkdir(parents=True, exist_ok=True)
    jobs = [(g, v) for g in manifest["graphs"] for v in ("dense", "sparse")]

    def job(gv):
        g, v = gv
        inp = args.inputs / f"{g['name']}.{v}.in"
        spec = next(e for e in entrants[v] if e["role"] == "hexgraphiso")
        want = run(ROOT / spec["path"], inp, args.timeout)
        if want is None:
            return g["name"], v, None, {}
        (args.out / f"{g['name']}.{v}.out").write_bytes(want)
        agree = {}
        for e in entrants[v]:
            if e is spec:
                continue
            got = run(ROOT / e["path"], inp, args.timeout)
            agree[e["label"]] = got == want
        return g["name"], v, want, agree

    results = {}
    with ThreadPoolExecutor(args.workers) as pool:
        for k, (name, v, want, agree) in enumerate(pool.map(job, jobs)):
            results[(name, v)] = (want, agree)
            status = "hex timeout" if want is None else ", ".join(f"{l}={'ok' if a else 'DIFFERS'}" for l, a in agree.items())
            print(f"[{k + 1}/{len(jobs)}] {name} {v}: {status}", file=sys.stderr, flush=True)
    bad = []
    for g in manifest["graphs"]:
        for v in ("dense", "sparse"):
            want, agree = results[(g["name"], v)]
            if want is None or not all(agree.values()):
                bad.append((g["name"], v, "hex timeout" if want is None else agree))
                continue
            g[f"{v}_output_sha256"] = hashlib.sha256(want).hexdigest()
            g[f"{v}_output_bytes"] = len(want)
    manifest["expected"] = dict(
        tool="experiments/verified-opt/expected.py",
        source={v: next(e for e in entrants[v] if e["role"] == "hexgraphiso")["label"] for v in ("dense", "sparse")},
        agreed_byte_for_byte={v: [e["label"] for e in entrants[v] if e["role"] != "hexgraphiso"]
                              for v in ("dense", "sparse")},
        disagreements=[dict(graph=n, variant=v, detail=str(d)) for n, v, d in bad])
    args.manifest.write_text(json.dumps(manifest, indent=1) + "\n")
    print(f"{len(jobs) - len(bad)}/{len(jobs)} instance-variants agree byte for byte", file=sys.stderr)
    if bad:
        print("DISAGREEMENTS / TIMEOUTS:", bad, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
