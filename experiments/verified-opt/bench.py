"""The consolidated whole-process benchmark runner for every lane.

Every observation is one fresh process: the entrant's ELF is started with
its stdin a file holding the instance's harness encoding and its stdout a
file on tmpfs; the wall time runs from just before fork/exec to the return of
wait4, so it includes process startup, input parsing, the search and output.
The parent and the child are pinned to one CPU. After the clock stops the
output is compared byte for byte (SHA-256 of the whole stream) with the
instance's expected output, the one HexGraphIso's `expected` /
`expectedSparse` gives (manifest, see expected.py); exit status 0 and an
empty stderr are also required. A mismatch aborts the run.

Each instance gets ROUNDS rounds; the entrant orders are position balanced
(every permutation of the entrants equally often when there are at most
three, otherwise rotations of shuffled sequences), and the instance order is
shuffled, both from SEED. A run that exceeds the per-instance timeout is
recorded as a timeout and that entrant's remaining rounds on that instance
are recorded as skipped: the instance counts as unsolved for it and is never
imputed.

Usage:
  bench.py ENTRANTS.json VARIANT OUT --cpu N [--rounds 6] [--seed S] [--timeout 30]
           [--manifest M] [--inputs DIR] [--only NAME ...]
ENTRANTS.json: {"dense": [{"label": ..., "path": ..., "role": ...}, ...], "sparse": [...]}
Writes OUT/run.json, OUT/samples.csv, OUT/cases.csv.
"""
import argparse
import csv
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MANIFEST = HERE / "corpus/manifest.json"
INPUTS = ROOT / ".lake/verified-opt/inputs"


def sha_file(path, chunk=1 << 20):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(chunk):
            h.update(b)
    return h.hexdigest()


def round_orders(labels, rounds, rng):
    if len(labels) <= 3:
        perms = list(itertools.permutations(labels))
        if rounds % len(perms) == 0:
            orders = perms * (rounds // len(perms))
            rng.shuffle(orders)
            return orders
    if rounds % len(labels):
        raise ValueError("round count must be a multiple of the number of entrants")
    orders = []
    for _ in range(rounds // len(labels)):
        seq = list(labels)
        rng.shuffle(seq)
        orders.extend(tuple(seq[i:] + seq[:i]) for i in range(len(seq)))
    rng.shuffle(orders)
    return orders


def cpu_busy(cpus, seconds=2.0):
    def snap():
        d = {}
        for line in open("/proc/stat"):
            if line.startswith("cpu") and line[3] != " ":
                p = line.split()
                d[int(p[0][3:])] = list(map(int, p[1:]))
        return d
    a = snap(); time.sleep(seconds); b = snap()
    out = {}
    for c in cpus:
        da = [y - x for x, y in zip(a[c], b[c])]
        tot = sum(da)
        out[c] = round(1 - (da[3] + da[4]) / tot, 4) if tot else None
    allc = [1 - ((b[c][3] + b[c][4]) - (a[c][3] + a[c][4])) / max(1, sum(b[c]) - sum(a[c])) for c in a]
    return dict(selected=out, host_mean=round(sum(allc) / len(allc), 4), loadavg=os.getloadavg())


def run_once(exe, inp, out, err, timeout):
    """Wall, user and system nanoseconds and status of one fresh process."""
    with open(inp, "rb") as fi, open(out, "wb") as fo, open(err, "wb") as fe:
        start = time.perf_counter_ns()
        p = subprocess.Popen([exe], stdin=fi, stdout=fo, stderr=fe, close_fds=True)
        timer = threading.Timer(timeout, p.kill)
        timer.start()
        _, status, ru = os.wait4(p.pid, 0)
        wall = time.perf_counter_ns() - start
        timer.cancel()
    p.returncode = os.waitstatus_to_exitcode(status)
    timed_out = wall >= timeout * 1e9 and p.returncode < 0
    return wall, int(ru.ru_utime * 1e9), int(ru.ru_stime * 1e9), p.returncode, timed_out


def tool(*args):
    try:
        return subprocess.run(args, capture_output=True, text=True).stdout.strip().splitlines()[0]
    except Exception as e:  # noqa: BLE001
        return f"unavailable: {e}"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("entrants", type=Path)
    ap.add_argument("variant", choices=["dense", "sparse"])
    ap.add_argument("out", type=Path)
    ap.add_argument("--cpu", required=True, help="CPU id, or 'auto' for the least busy CPU over 5 s")
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--seed", type=int, default=20261212)
    ap.add_argument("--timeout", type=float, default=30.0, help="seconds per process")
    ap.add_argument("--manifest", type=Path, default=MANIFEST)
    ap.add_argument("--inputs", type=Path, default=INPUTS)
    ap.add_argument("--only", nargs="*", help="restrict to these instance names (smoke tests)")
    args = ap.parse_args()
    if args.out.exists():
        ap.error("use a new output directory")
    if args.cpu == "auto":
        busy = cpu_busy(sorted(os.sched_getaffinity(0)), 5.0)["selected"]
        args.cpu = min(busy, key=lambda c: (busy[c], c))
        print(f"picked CPU {args.cpu} (busy {busy[args.cpu]:.3f} over 5 s)", file=sys.stderr)
    args.cpu = int(args.cpu)
    if args.cpu not in os.sched_getaffinity(0):
        ap.error("CPU not in this process's affinity mask")
    if args.rounds < 6:
        ap.error("the protocol takes at least 6 rounds")
    manifest_bytes = args.manifest.read_bytes()
    manifest = json.loads(manifest_bytes)
    entrants = json.loads(args.entrants.read_text())[args.variant]
    labels = [e["label"] for e in entrants]
    exes = {e["label"]: (ROOT / e["path"]).resolve() for e in entrants}
    exe_sha = {k: sha_file(v) for k, v in exes.items()}
    graphs = [g for g in manifest["graphs"] if not args.only or g["name"] in args.only]
    if not graphs:
        ap.error("no instances selected")
    for g in graphs:
        inp = args.inputs / f"{g['name']}.{args.variant}.in"
        if sha_file(inp) != g[f"{args.variant}_input_sha256"]:
            raise ValueError(f"{g['name']}: input differs from the manifest")
        if f"{args.variant}_output_sha256" not in g:
            raise ValueError(f"{g['name']}: no expected output in the manifest")
    rng = random.Random(args.seed)
    rng.shuffle(graphs)
    os.sched_setaffinity(0, {args.cpu})
    load_before = cpu_busy([args.cpu])
    args.out.parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="nv-bench-", dir="/dev/shm" if Path("/dev/shm").is_dir() else None))
    partial = args.out.with_name(args.out.name + ".partial")
    partial.mkdir()
    started = time.time()
    failure = None
    with (partial / "samples.csv").open("w") as sf:
        samples = csv.writer(sf, lineterminator="\n")
        samples.writerow(["graph", "family", "n", "round", "position", "entrant", "status",
                          "wall_ns", "user_ns", "sys_ns"])
        per = {}
        for gi, g in enumerate(graphs):
            name = g["name"]
            inp = args.inputs / f"{name}.{args.variant}.in"
            want = g[f"{args.variant}_output_sha256"]
            dead = set()
            for r, order in enumerate(round_orders(labels, args.rounds, rng)):
                for pos, label in enumerate(order):
                    if label in dead:
                        samples.writerow([name, g["family"], g["n"], r, pos, label, "skipped-after-timeout", "", "", ""])
                        continue
                    out, err = work / "out", work / "err"
                    wall, user, sys_, code, timed_out = run_once(exes[label], inp, out, err, args.timeout)
                    if timed_out:
                        status = "timeout"
                        dead.add(label)
                    elif code != 0 or err.stat().st_size or sha_file(out) != want:
                        status = "wrong-output" if code == 0 else f"exit-{code}"
                        failure = failure or f"{name}: {label} {status}"
                    else:
                        status = "ok"
                    samples.writerow([name, g["family"], g["n"], r, pos, label, status, wall, user, sys_])
                    per.setdefault((name, label), []).append((status, wall))
            sf.flush()
            print(f"[{gi + 1}/{len(graphs)}] {name}: " + ", ".join(
                f"{l} {statistics.median([w for s, w in per[(name, l)] if s == 'ok']) / 1e6:.1f} ms"
                if all(s == "ok" for s, _ in per[(name, l)]) else f"{l} {per[(name, l)][-1][0]}"
                for l in labels), file=sys.stderr, flush=True)
            if failure:
                break
    with (partial / "cases.csv").open("w") as cf:
        cases = csv.writer(cf, lineterminator="\n")
        cases.writerow(["graph", "family", "n", "entrant", "solved", "median_ns", "samples"])
        for g in graphs:
            for label in labels:
                obs = per.get((g["name"], label))
                if obs is None:
                    continue
                ok = [w for s, w in obs if s == "ok"]
                solved = len(ok) == args.rounds
                cases.writerow([g["name"], g["family"], g["n"], label, int(solved),
                                int(statistics.median(ok)) if solved else "", len(ok)])
    load_after = cpu_busy([args.cpu])
    cpuinfo = Path("/proc/cpuinfo").read_text().splitlines()
    report = dict(
        runner="experiments/verified-opt/bench.py",
        timing="fresh-process wall time: fork/exec, startup, input, search, output, until wait4 returns",
        variant=args.variant, rounds=args.rounds, seed=args.seed, timeout_s=args.timeout,
        cpu=args.cpu, cpu_model=next(l.split(":", 1)[1].strip() for l in cpuinfo if l.startswith("model name")),
        host_cpus=os.cpu_count(), load_before=load_before, load_after=load_after,
        started=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(started)), seconds=round(time.time() - started, 1),
        platform=platform.platform(), python=sys.version.split()[0],
        revision=tool("git", "-C", str(ROOT), "rev-parse", "HEAD"),
        dirty=bool(tool("git", "-C", str(ROOT), "status", "--porcelain", "--untracked-files=no") or ""),
        toolchains=dict(gcc=tool("gcc", "--version"), lean=tool("lean", "--version")),
        manifest=dict(path=str(args.manifest.relative_to(ROOT)) if args.manifest.is_relative_to(ROOT) else str(args.manifest),
                      sha256=hashlib.sha256(manifest_bytes).hexdigest(), graphs=len(graphs)),
        entrants=[dict(e, sha256=exe_sha[e["label"]]) for e in entrants],
        failure=failure)
    for label, exe in exes.items():
        if sha_file(exe) != exe_sha[label]:
            raise ValueError(f"{label}: executable changed during the run")
    (partial / "run.json").write_text(json.dumps(report, indent=2) + "\n")
    for p in work.iterdir():
        p.unlink()
    work.rmdir()
    if failure:
        print(f"FAILED: {failure}; partial results in {partial}", file=sys.stderr)
        sys.exit(1)
    partial.rename(args.out)
    print(f"{len(graphs)} graphs x {args.rounds} rounds, outputs all matched; {args.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
