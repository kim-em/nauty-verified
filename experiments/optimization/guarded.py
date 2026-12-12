"""Build and time C entrants only after auditing their whole-program refinement proofs."""
import argparse
import csv
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent / "threeway"
sys.path.insert(0, str(BENCH))
from run import BUILD, ROOT, bliss, load_cases, round_orders, sha


def command(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def build(label, compcert, proof, includes, swar_lemmas, work):
    out = work / label
    args = [sys.executable, HERE / "c_guard.py", compcert, "--proof", proof, "--build", out]
    for header_dir in includes:
        args.extend(["-I", header_dir.resolve()])
    if label == "stock":
        args.append("--stock")
    elif swar_lemmas:
        args.append("--swar-lemmas")
    subprocess.run(args, cwd=ROOT, check=True)
    return dict(proof_module_sha256=sha(proof.read_bytes()),
                artifacts={p: sha((out / p).read_bytes()) for p in
                           ["asm.json", "names.json", "dense.s", "dense"]})


def corpus():
    suites = {"local": ("results", load_cases()), "bliss": ("published", bliss.cases(BUILD / "bliss"))}
    graphs = []
    for suite, (directory, cases) in suites.items():
        with (BENCH / directory / "cases.csv").open() as f:
            expected = {row["case"]: row for row in csv.DictReader(f)}
        for name, data, _ in cases:
            row = expected.pop(name)
            if sha(data) != row["input_sha256"]:
                raise ValueError(f"{name}: input differs from recorded corpus")
            graphs.append((suite, name, data, row))
        if expected:
            raise ValueError(f"{suite}: missing cases")
    return graphs


def measure(folder, graphs, binaries, seed, rounds):
    rng = random.Random(seed)
    rng.shuffle(graphs)
    with (folder / "samples.csv").open("w") as sf, (folder / "cases.csv").open("w") as cf:
        samples = csv.writer(sf, lineterminator="\n")
        cases = csv.writer(cf, lineterminator="\n")
        samples.writerow(["suite", "case", "round", "order", "implementation", "elapsed_ns"])
        cases.writerow(["suite", "case", "input_sha256", "output_sha256"])
        for suite, name, data, row in graphs:
            for r, order in enumerate(round_orders(binaries, rounds, rng)):
                for pos, label in enumerate(order):
                    start = time.perf_counter_ns()
                    run = subprocess.run([binaries[label]], input=data, capture_output=True, timeout=120, check=True)
                    elapsed = time.perf_counter_ns() - start
                    if run.stderr or sha(run.stdout) != row["output_sha256"]:
                        raise ValueError(f"{name}: {label} differs from reference")
                    samples.writerow([suite, name, r, pos, label, elapsed])
            cases.writerow([suite, name, row["input_sha256"], row["output_sha256"]])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compcert", type=Path, help="configured CompCert source tree")
    ap.add_argument("out", type=Path, help="new directory for the completed run")
    ap.add_argument("-I", action="append", default=[], type=Path, dest="includes", help="frontend include directory")
    ap.add_argument("--swar-lemmas", action="store_true", help="load the SWAR helper and loop proofs for the candidate")
    ap.add_argument("--candidate-proof", type=Path, help="include the modified C program after it passes the same gate")
    ap.add_argument("--stock-run", type=Path, metavar="RUN_JSON",
                    help="take the stock entrant from an earlier guarded run (with --stock-elf) instead of "
                         "re-auditing it; needed once the repository proof covers a later frame")
    ap.add_argument("--stock-elf", type=Path, help="the stock ELF whose hash that run recorded")
    ap.add_argument("--cpu", type=int, required=True)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--seed", type=int, default=81287)
    args = ap.parse_args()
    if args.out.exists() or args.cpu not in os.sched_getaffinity(0):
        ap.error("use a new output directory and an available CPU")
    if args.swar_lemmas and not args.candidate_proof:
        ap.error("--swar-lemmas is used with --candidate-proof")
    if args.rounds < 1 or (args.candidate_proof and args.rounds % 2):
        ap.error("use positive rounds and an even count for paired runs")
    if (args.stock_run is None) != (args.stock_elf is None):
        ap.error("--stock-run and --stock-elf go together")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    proofs = {"stock": HERE / "StockProof.lean"}
    if args.candidate_proof:
        proofs["candidate"] = args.candidate_proof.resolve()
    with tempfile.TemporaryDirectory(dir=args.out.parent.resolve()) as path:
        work = Path(path)
        compcert = args.compcert.resolve()
        builds, binaries = {}, {}
        if args.stock_run is not None:
            prior = json.loads(args.stock_run.read_text())["builds"]["stock"]
            (work / "stock").mkdir()
            shutil.copy2(args.stock_elf, work / "stock" / "dense")
            if sha((work / "stock" / "dense").read_bytes()) != prior["artifacts"]["dense"]:
                raise ValueError("stock ELF differs from the audited run's recorded executable")
            builds["stock"] = dict(prior, audited_in=str(args.stock_run))
            del proofs["stock"]
        builds.update({k: build(k, compcert, proof, args.includes, args.swar_lemmas, work) for k, proof in proofs.items()})
        binaries = {k: work / k / "dense" for k in builds}
        subprocess.run(["lake", "build", "nvDenseBench"], cwd=ROOT, check=True)
        graphs = corpus()
        os.sched_setaffinity(0, {args.cpu})
        result = work / "result"
        result.mkdir()
        measure(result, graphs, binaries, args.seed, args.rounds)
        report = dict(theorem="NautyVerified.Optimization.Candidate.Correct",
                      timing="fresh process wall time including binary startup, input and output",
                      builds=builds, cpu=args.cpu, cpu_model=next(
                          l.split(":", 1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines()
                          if l.startswith("model name")), platform=platform.platform(),
                      lean=command("lean", "--version"), revision=command("git", "rev-parse", "HEAD"),
                      compcert_revision=command("git", "-C", compcert, "rev-parse", "HEAD"),
                      seed=args.seed, rounds=args.rounds, graphs=len(graphs))
        for label, binary in binaries.items():
            if sha(binary.read_bytes()) != builds[label]["artifacts"]["dense"]:
                raise ValueError(f"{label}: measured executable changed during run")
        (result / "run.json").write_text(json.dumps(report, indent=2) + "\n")
        result.rename(args.out)
        print(f"{len(graphs)} graphs, {args.rounds} rounds, all guarded entrants matched.")

if __name__ == "__main__":
    main()
