"""Measure prepared dense canonical searches on identically encoded inputs."""
import argparse
import csv
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from graph_input import stream
import bliss

BUILD = ROOT / ".lake/threeway"
EXES = {"nauty": BUILD / "O2/baseline", "optimized": BUILD / "O2/dense",
        "hex": ROOT / ".lake/build/bin/nvDenseBench"}
ROUNDS = 12
TARGET_NS = 6_000_000
TIMEOUT = 20
SEED = 38571


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_cases():
    with tempfile.TemporaryDirectory() as inputs:
        subprocess.run([EXES["hex"], "corpus", inputs], check=True)
        cases = [(p.stem, p.read_bytes(), None) for p in sorted(Path(inputs).glob("*.in"))]
    for p in sorted((ROOT / "tests/fixtures").glob("*.json")):
        data = "".join(f"{x}\n" for x in stream(json.loads(p.read_text()))).encode()
        cases.append(("fixtures__" + p.stem, data, p.with_suffix(".out").read_bytes()))
    return cases


def round_orders(executables, rounds, rng):
    if len(executables) <= 3:
        permutations = list(itertools.permutations(executables))
        if rounds % len(permutations) == 0:
            orders = permutations * (rounds // len(permutations))
            rng.shuffle(orders)
            return orders
    if rounds % len(executables):
        raise ValueError("round count must be a multiple of the number of entrants")
    orders = []
    for _ in range(rounds // len(executables)):
        sequence = list(executables)
        rng.shuffle(sequence)
        orders.extend(sequence[i:] + sequence[:i] for i in range(len(sequence)))
    rng.shuffle(orders)
    return orders


def main(entrants=None, rounds=ROUNDS, target_ns=TARGET_NS, reference=None, argv=None, extra_suites=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path, help="a new results directory")
    ap.add_argument("--cpu", required=True, type=int)
    ap.add_argument("--seed", type=int, default=SEED)
    suites = {"local": load_cases, "bliss": lambda: bliss.cases(BUILD / "bliss"), **(extra_suites or {})}
    ap.add_argument("--suite", choices=suites, default="local")
    ap.add_argument("--skip-first", type=int, default=0, metavar="N",
                    help="continue in a new directory after N completed graphs in the same seeded order")
    ap.add_argument("--aa", action="store_true", help="time the same baseline under both native labels")
    args = ap.parse_args(argv)
    executables = {"nauty": EXES["nauty"], "nauty-repeat": EXES["nauty"]} if args.aa else (entrants or EXES)
    args.out.mkdir(parents=True, exist_ok=False)
    os.sched_setaffinity(0, {args.cpu})
    rng = random.Random(args.seed)
    cases = suites[args.suite]()
    if not 0 <= args.skip_first < len(cases):
        ap.error("--skip-first must leave at least one graph")
    rng.shuffle(cases)
    def rev(p):
        return subprocess.check_output(["git", "-C", p, "rev-parse", "HEAD"], text=True).strip()
    metadata = dict(suite=args.suite, cpu=args.cpu, cpu_model=next(x.split(":")[1].strip() for x in
        Path("/proc/cpuinfo").read_text().splitlines() if x.startswith("model name")),
        platform=platform.platform(), base_rev=rev(ROOT), hex_rev=rev(ROOT / ".lake/packages/hex-graph-iso"),
        lean=subprocess.check_output(["lean", "--version"], text=True).strip(),
        clang=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
        artifact_sha256={k: sha(p.read_bytes()) for k,p in executables.items()}, rounds=rounds,
        batch_target_ns=target_ns, timeout_s=TIMEOUT, seed=args.seed, unix_start=time.time())
    if args.skip_first:
        metadata["skipped_first"] = args.skip_first
    manifest = args.out / "run.json"
    manifest.write_text(json.dumps(metadata, indent=2) + "\n")
    with (args.out / "samples.csv").open("w") as sf, (args.out / "cases.csv").open("w") as cf:
        sample = csv.writer(sf, lineterminator="\n")
        case = csv.writer(cf, lineterminator="\n")
        sample.writerow(["case","round","order","implementation","reps","batch_ns","status"])
        case.writerow(["case","vertices","edges","input_sha256","output_sha256","status"])
        for index, (name, data, oracle) in enumerate(cases):
            orders = round_orders(executables, rounds, rng)
            if index < args.skip_first:
                continue
            nums = list(map(int,data.split()))
            n = nums[0]
            if reference is not None and reference[name]["input_sha256"] != sha(data):
                raise ValueError(f"{name}: input differs from reference manifest")
            def run(k, reps):
                cmd = [executables[k], str(reps)] if k == "hex" else [executables[k]]
                p = subprocess.run(cmd, input=data, capture_output=True, timeout=TIMEOUT, env={
                    **os.environ, "NV_REPS": str(reps), "LEAN_NUM_THREADS": "1", "LEAN_ABORT_ON_PANIC": "1"})
                p.check_returncode()
                if not p.stderr.strip().isdigit():
                    raise ValueError(f"{name}/{k}: invalid timing {p.stderr[:500]!r}")
                if oracle is not None and p.stdout != oracle:
                    raise ValueError(f"{name}/{k}: complete result differs from oracle")
                if reference is not None and sha(p.stdout) != reference[name]["output_sha256"]:
                    raise ValueError(f"{name}/{k}: full output differs from reference digest")
                return int(p.stderr), p.stdout
            reps = {}
            failures = set()
            for k in executables:
                try:
                    duration, oracle = run(k, 1)
                    count = max(1, min(65536, target_ns // max(1, duration)))
                    duration, _ = run(k, count)
                    reps[k] = max(1, min(65536, round(count * target_ns / max(1, duration))))
                except subprocess.TimeoutExpired:
                    failures.add(k)
                    sample.writerow([name,-1,-1,k,1,"","timeout"])
            for r, order in enumerate(orders):
                for pos,k in enumerate(order):
                    if k in failures:
                        continue
                    try:
                        ns, _ = run(k, reps[k])
                        sample.writerow([name,r,pos,k,reps[k],ns,"ok"])
                    except subprocess.TimeoutExpired:
                        failures.add(k)
                        sample.writerow([name,r,pos,k,reps[k],"","timeout"])
            case.writerow([name,n,nums[n+1],sha(data),sha(oracle) if oracle is not None else "",
                           "timeout:" + ",".join(sorted(failures)) if failures else "ok"])
            sf.flush()
            cf.flush()
            if (index+1) % 10 == 0:
                print(f"{index+1}/{len(cases)}", flush=True)
    metadata["unix_end"] = time.time()
    manifest.write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
