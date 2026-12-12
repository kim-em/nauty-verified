"""The verified-optimization benchmark corpus.

Candidates are hex-dev's 333-graph comparison corpus
(scripts/bench/graphiso_corpus.py --max-n 3072 --max-hard-n 2048, imported
read-only from a hex-dev checkout) and the 64 bliss graphs of
experiments/threeway/bliss.py. Every graph is uncoloured and is encoded for
both harnesses from one sorted edge list:

  dense  (dense_main.c):  n, n zeros, |E|, then each edge u v with u < v,
                          edges in lexicographic order;
  sparse (sparse_main.c): n, n zeros, the n degrees, then each vertex's
                          neighbours in increasing order.

Subcommands:
  generate OUT            write every candidate's two encodings and
                          OUT/candidates.json
  probe CAND OUT          time the track-4 ELFs (whole process) on every
                          candidate, write OUT (json)
  select CAND PROBE MAN   apply the trimming rule (README) and write the
                          manifest
  materialize MAN OUT     regenerate exactly the manifest's inputs and check
                          their hashes
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "experiments/threeway"))
import bliss  # noqa: E402

HEXDEV_ARGS = dict(max_n=3072, max_hard_n=2048)
BLISS_CACHE = ROOT / ".lake/threeway/bliss"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(n, edges):
    edges = sorted(edges)
    dense = [n, *([0] * n), len(edges), *(v for e in edges for v in e)]
    nbrs = [[] for _ in range(n)]
    for u, v in edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    for x in nbrs:
        x.sort()
    sparse = [n, *([0] * n), *(len(x) for x in nbrs), *(v for x in nbrs for v in x)]
    text = lambda ws: "".join(f"{w}\n" for w in ws).encode()
    return text(dense), text(sparse)


def hexdev_module(hexdev):
    path = Path(hexdev) / "scripts/bench/graphiso_corpus.py"
    spec = importlib.util.spec_from_file_location("graphiso_corpus", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, path


def candidates(hexdev, only=None):
    """(source, family, name, n, edges) for every candidate graph."""
    mod, _ = hexdev_module(hexdev)
    for family, name, m in mod.corpus(**HEXDEV_ARGS):
        if only is not None and name not in only:
            continue
        n = len(m)
        edges = []
        for i in range(n):
            row = m[i]
            if row[i]:
                raise ValueError(f"{name}: loop at {i}")
            for j in range(i + 1, n):
                if row[j] != m[j][i]:
                    raise ValueError(f"{name}: asymmetric at {i},{j}")
                if row[j]:
                    edges.append((i, j))
        yield "hex-dev", family, name, n, edges
    for name, data, _ in bliss.cases(BLISS_CACHE):
        if only is not None and name not in only:
            continue
        family = name.split("__")[0]
        ws = [int(x) for x in data.split()]
        n = ws[0]
        ne = ws[n + 1]
        flat = ws[n + 2:]
        edges = [(flat[2 * i], flat[2 * i + 1]) for i in range(ne)]
        yield "bliss", family, name, n, edges


def hexdev_provenance(hexdev):
    _, path = hexdev_module(hexdev)
    rev = subprocess.run(["git", "-C", str(hexdev), "log", "-1", "--format=%H", "--", str(path)],
                         capture_output=True, text=True).stdout.strip()
    return {"path": "scripts/bench/graphiso_corpus.py", "sha256": sha(path.read_bytes()),
            "last_commit_touching_file": rev, "arguments": "--max-n 3072 --max-hard-n 2048"}


def generate(args):
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    for source, family, name, n, edges in candidates(args.hexdev):
        dense, sparse = encode(n, edges)
        (out / f"{name}.dense.in").write_bytes(dense)
        (out / f"{name}.sparse.in").write_bytes(sparse)
        rows.append(dict(name=name, family=family, source=source, n=n, edges=len(edges),
                         dense_input_sha256=sha(dense), sparse_input_sha256=sha(sparse)))
        print(f"{len(rows):4d} {name} n={n} m={len(edges)}", file=sys.stderr, flush=True)
    (out / "candidates.json").write_text(json.dumps(
        dict(hexdev=hexdev_provenance(args.hexdev), bliss_archives=bliss.ARCHIVES, graphs=rows),
        indent=1) + "\n")


def wall(exe, data, timeout):
    start = time.perf_counter_ns()
    try:
        r = subprocess.run([exe], input=data, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, None
    elapsed = time.perf_counter_ns() - start
    if r.returncode != 0:
        raise ValueError(f"{exe} exited {r.returncode}")
    return elapsed, sha(r.stdout)


def probe(args):
    cand = json.loads(args.candidates.read_text())
    folder = args.candidates.parent
    os.sched_setaffinity(0, {args.cpu})
    result = {}
    for g in cand["graphs"]:
        row = {}
        for kind in ("dense", "sparse"):
            data = (folder / f"{g['name']}.{kind}.in").read_bytes()
            exe = args.track4 / kind
            t, h = wall(exe, data, args.timeout)
            if t is None:
                row[kind] = None
            else:
                ts = [t] + [wall(exe, data, args.timeout)[0] for _ in range(2)] if t < 1e9 else [t]
                row[kind] = statistics.median(ts)
        result[g["name"]] = row
        print(g["name"], row, file=sys.stderr, flush=True)
    args.out.write_text(json.dumps(dict(cpu=args.cpu, timeout_s=args.timeout,
                                        load=os.getloadavg(), probe_ns=result), indent=1) + "\n")


def select(args):
    cand = json.loads(args.candidates.read_text())
    probe_ns = json.loads(args.probe.read_text())["probe_ns"]
    lo, hi = args.min_ms * 1e6, args.max_ms * 1e6
    by_family = {}
    for g in cand["graphs"]:
        by_family.setdefault(g["family"], []).append(g)
    # 1. Hard bounds: every kept instance finishes within the probe timeout and
    #    max_ms in both variants, and takes at least min_ms in one of them.
    #    A family with fewer than min_per_family such instances keeps its
    #    largest instances under max_ms instead, so no family disappears.
    kept, dropped = [], []
    fam_kept = {}
    for family, gs in by_family.items():
        gs.sort(key=lambda g: (g["n"], g["edges"], g["name"]))
        rows = []
        for g in gs:
            t = probe_ns[g["name"]]
            d, s = t["dense"], t["sparse"]
            reason = None
            if d is None or s is None:
                reason = "track-4 timeout in probe"
            elif d > hi or s > hi:
                reason = f"over {args.max_ms:g} ms"
            elif max(d, s) < lo:
                reason = f"under {args.min_ms:g} ms (both variants)"
            rows.append([dict(g, probe_dense_ns=d, probe_sparse_ns=s), reason])
        ok = [r for r in rows if r[1] is None]
        if len(ok) < args.min_per_family:
            small = [r for r in rows if r[1] and r[1].startswith("under")]
            for r in small[len(small) - (args.min_per_family - len(ok)):]:
                r[1] = None
                r[0]["note"] = f"kept below {args.min_ms:g} ms: family has fewer than {args.min_per_family} instances above it"
        fam_kept[family] = [r[0] for r in rows if r[1] is None]
        dropped += [dict(r[0], reason=r[1]) for r in rows if r[1]]
    # 2. Trim to the dense budget: repeatedly drop the largest remaining
    #    instance of the family with the largest dense total, never taking a
    #    family below min_per_family.
    tot = lambda gs: sum(g["probe_dense_ns"] for g in gs)
    while sum(tot(gs) for gs in fam_kept.values()) > args.target_dense_s * 1e9:
        cands = [f for f, gs in fam_kept.items() if len(gs) > args.min_per_family]
        f = max(cands, key=lambda f: tot(fam_kept[f]))
        g = max(fam_kept[f], key=lambda g: (g["n"], g["probe_dense_ns"]))
        fam_kept[f].remove(g)
        dropped.append(dict(g, reason=f"trimmed to the {args.target_dense_s:g} s dense budget"))
    for family in by_family:
        kept += fam_kept[family]
    total = lambda k: sum(g[f"probe_{k}_ns"] for g in kept) / 1e9
    manifest = dict(
        description="verified-opt benchmark corpus: hex-dev comparison corpus + bliss, trimmed per family",
        rule=dict(min_ms_max_variant=args.min_ms, max_ms_each_variant=args.max_ms,
                  min_per_family=args.min_per_family, target_dense_s=args.target_dense_s,
                  probe="track-4 ELFs, whole process, median of 3 (1 if over 1 s), timeout 10 s"),
        hexdev=cand["hexdev"], bliss_archives=cand["bliss_archives"],
        probe=dict(file=str(args.probe.name), total_dense_s=total("dense"), total_sparse_s=total("sparse")),
        graphs=kept, dropped=dropped)
    args.manifest.write_text(json.dumps(manifest, indent=1) + "\n")
    fams = {}
    for g in kept:
        fams.setdefault(g["family"], []).append(g)
    for f, gs in sorted(fams.items()):
        print(f"{f:20s} {len(gs):3d} n {gs[0]['n']}..{gs[-1]['n']}  dense {sum(g['probe_dense_ns'] for g in gs)/1e9:7.3f} s"
              f"  sparse {sum(g['probe_sparse_ns'] for g in gs)/1e9:7.3f} s")
    missing = set(by_family) - set(fams)
    print(f"{len(kept)} kept, {len(dropped)} dropped; dense {total('dense'):.2f} s, sparse {total('sparse'):.2f} s;"
          f" families without instances: {sorted(missing)}")


def materialize(args):
    man = json.loads(args.manifest.read_text())
    want = {g["name"]: g for g in man["graphs"]}
    args.out.mkdir(parents=True, exist_ok=True)
    seen = set()
    for source, family, name, n, edges in candidates(args.hexdev, only=set(want)):
        dense, sparse = encode(n, edges)
        g = want[name]
        if sha(dense) != g["dense_input_sha256"] or sha(sparse) != g["sparse_input_sha256"]:
            raise ValueError(f"{name}: input hash differs from manifest")
        (args.out / f"{name}.dense.in").write_bytes(dense)
        (args.out / f"{name}.sparse.in").write_bytes(sparse)
        seen.add(name)
    if seen != set(want):
        raise ValueError(f"missing: {sorted(set(want) - seen)}")
    print(f"{len(seen)} inputs match the manifest", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--hexdev", type=Path, default=Path.home() / "hex-dev")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("generate"); p.add_argument("out", type=Path)
    p = sub.add_parser("probe"); p.add_argument("candidates", type=Path); p.add_argument("out", type=Path)
    p.add_argument("--track4", type=Path, default=ROOT / ".lake/verified-opt/track4")
    p.add_argument("--cpu", type=int, required=True); p.add_argument("--timeout", type=float, default=10)
    p = sub.add_parser("select"); p.add_argument("candidates", type=Path); p.add_argument("probe", type=Path)
    p.add_argument("manifest", type=Path)
    p.add_argument("--min-ms", type=float, default=5); p.add_argument("--max-ms", type=float, default=5000)
    p.add_argument("--min-per-family", type=int, default=3)
    p.add_argument("--target-dense-s", type=float, default=15)
    p = sub.add_parser("materialize"); p.add_argument("manifest", type=Path); p.add_argument("out", type=Path)
    args = ap.parse_args()
    dict(generate=generate, probe=probe, select=select, materialize=materialize)[args.cmd](args)


if __name__ == "__main__":
    main()
