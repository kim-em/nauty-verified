"""Exploratory timing of an UNPROVED C candidate against stock, both built by CompCert4Lean.

The builds reuse the guard's exact frontend and emission steps (c_guard.regenerate and
c_guard.emit) but skip the proof check, so results are exploration only (plan §4.1): they
never become a frame. Use guarded.py with --candidate-proof for an admitted measurement.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from c_guard import ROOT, HERE, regenerate, lean_env, emit
from c_source import CANDIDATES
from guarded import corpus, measure, sha


def build(label, compcert, includes, work, rewrite):
    tmp = work / f"{label}-work"
    tmp.mkdir()
    if rewrite is None:
        regenerate(tmp, compcert, includes, stock=True)
    else:
        regenerate(tmp, compcert, includes, stock=False, rewrite=rewrite)
    lean, env = lean_env(tmp)
    shutil.copy(HERE / "Candidate.lean", tmp / "Candidate.lean")
    subprocess.run([lean, "-o", "Candidate.olean", "Candidate.lean"], cwd=tmp, env=env, check=True)
    emit(tmp, compcert, lean, env, work / label)
    return {p: sha((work / label / p).read_bytes()) for p in ["asm.json", "names.json", "dense.s", "dense"]}


def summarize(folder):
    import csv, math, statistics
    rows = {}
    with (folder / "samples.csv").open() as f:
        for r in csv.DictReader(f):
            rows.setdefault((r["suite"], r["case"]), {}).setdefault(r["implementation"], []).append(int(r["elapsed_ns"]))
    out = {}
    for suite in ["local", "bliss", "all"]:
        keys = [k for k in rows if suite == "all" or k[0] == suite]
        s = [statistics.median(rows[k]["stock"]) for k in keys]
        c = [statistics.median(rows[k]["candidate"]) for k in keys]
        out[suite] = dict(graphs=len(keys), stock_total_s=sum(s) / 1e9, candidate_total_s=sum(c) / 1e9,
                          total_speedup=sum(s) / sum(c),
                          geomean_speedup=math.exp(sum(math.log(a / b) for a, b in zip(s, c)) / len(keys)))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compcert", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("-I", action="append", default=[], type=Path, dest="includes")
    ap.add_argument("--candidate", choices=sorted(CANDIDATES), default="swar")
    ap.add_argument("--stock-from", type=Path, help="reuse stock-dense(.s) from an earlier exploration directory")
    ap.add_argument("--cpu", type=int, required=True)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--seed", type=int, default=81287)
    args = ap.parse_args()
    if args.out.exists() or args.cpu not in os.sched_getaffinity(0):
        ap.error("use a new output directory and an available CPU")
    subprocess.run(["lake", "build", "NautyVerified.Statement.Final", "nvDenseBench"], cwd=ROOT, check=True)
    args.out.mkdir(parents=True)
    compcert = args.compcert.resolve()
    with tempfile.TemporaryDirectory() as path:
        work = Path(path)
        builds = {}
        if args.stock_from:
            prior = json.loads((args.stock_from / "run.json").read_text())["builds"]["stock"]
            for name in ["dense", "dense.s"]:
                shutil.copy2(args.stock_from / f"stock-{name}", args.out / f"stock-{name}")
            if sha((args.out / "stock-dense").read_bytes()) != prior["dense"]:
                raise ValueError("reused stock binary differs from its recorded hash")
            builds["stock"] = prior
        else:
            builds["stock"] = build("stock", compcert, args.includes, work, None)
        builds["candidate"] = build("candidate", compcert, args.includes, work, CANDIDATES[args.candidate])
        for k in [k for k in builds if not (k == "stock" and args.stock_from)]:
            shutil.copy2(work / k / "dense", args.out / f"{k}-dense")
            shutil.copy2(work / k / "dense.s", args.out / f"{k}-dense.s")
    binaries = {k: args.out / f"{k}-dense" for k in builds}
    graphs = corpus()
    os.sched_setaffinity(0, {args.cpu})
    measure(args.out, graphs, binaries, args.seed, args.rounds)
    report = dict(status="EXPLORATORY: candidate not proved", candidate=args.candidate, builds=builds, cpu=args.cpu,
                  seed=args.seed, rounds=args.rounds, summary=summarize(args.out))
    (args.out / "run.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["summary"], indent=2))


if __name__ == "__main__":
    main()
