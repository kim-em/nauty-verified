"""Exploratory timing of an UNPROVED C candidate against a baseline ELF, both built by CompCert4Lean.

The candidate's units go through the guard's frontend step (c_guard.regenerate). The linked
program is compiled by the same `Build.compileJson` that EmitC.lean uses, then printed,
assembled and linked as the guard does. The proof check is skipped, so the results are
exploration only (plan §4.1) and never become a frame. Use guarded.py with --candidate-proof
for an admitted measurement.

Timing uses the pinned whole-process runner and corpus of the benchmark lane (read-only):
`--bench DIR` names its experiments/verified-opt directory, and bench.py runs there with an
entrants file that this script writes.
"""
import argparse
import csv
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from c_guard import ROOT, CONFIGURATION, UNITS, SPARSE_UNITS, regenerate, lean_env, Bridge
from c_source import CANDIDATES, SPARSE_CANDIDATES
from guarded import sha

PROGRAM = """import NautyVerified.Build.Compile
import NautyVerified.Source.DenseKeys

-- The pinned units are not imported here, so their names are free in this namespace.
namespace NautyVerified.Source
{units}
c_link prog := {link} extending denseStock
end NautyVerified.Source

open Lean NautyVerified.Build NautyVerified.Source

{compile}
def main : IO UInt32 := do
  match {compile_fn} prog.fresh prog.program with
  | .error e =>
    IO.eprintln e
    return 1
  | .ok asm =>
    IO.FS.writeFile "asm.json" asm.compress
    let names := prog.names.map fun (i, k) => Json.arr #[.str (toString i), .str (asmName k)]
    IO.FS.writeFile "names.json" (Json.arr names.toArray).compress
    return 0
"""

# `--passes`: compile with additional verified CompCert4Lean passes. Every configuration is
# covered by CompCert4Lean's correctness theorem (`transf_c_program_clight_correct` is
# universally quantified over the configuration and the inlining configuration).
PASSES_COMPILE = """
open CompCert4Lean in
def passCfg : Config.CompilerConfig :=
  Config.pinnedLinuxX86_64 false {float} {tailcall} {constprop} {cse} {redundancy} false

/-- Static functions are the unit-qualified keys (`unit:name`). -/
def staticIds : CompCert4Lean.Lib.Maps.PTree.t Unit :=
  prog.names.foldl (fun t (j, k) => if k.contains ':' then CompCert4Lean.Lib.Maps.PTree.set (CompCert4Lean.Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat j) () t else t) (CompCert4Lean.Lib.Maps.PTree.empty _)

def forcedInline : List String := {forced}

open CompCert4Lean in
def passInline : Backend.Inlining.InliningConfig :=
  {{ enabled := {inline}, functionsCalledOnce := {once},
     inlineStatus := fun id => match prog.names.find? (fun (j, _) => CompCert4Lean.Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat j == id) with
       | some (_, k) => if forcedInline.contains k then .inline else .noSpecifier
       | none => .noSpecifier,
     isStatic := fun id => (CompCert4Lean.Lib.Maps.PTree.get id staticIds).isSome }}

open CompCert4Lean Prototype in
def passCompileJson (fresh : Foundation.Numbers.Rocq.Coq.positive) (p : Cfrontend.Csyntax.program) :
    Except String Json := do
  let target ← match Driver.Compiler.transf_c_program passCfg (selectionFor passCfg) passInline
      (Allocator.regalloc passCfg .empty) enumeration (NautyVerified.Source.freshContext fresh) p with
    | .OK t => pure t
    | .Error e => throw ("Lean compiler: " ++ errorText e)
  return Json.mkObj [("format", .str formatVersion), ("target", .str "x86_64-linux-sysv-O0"),
    ("allocator", .str "irc"), ("program", ← enc_AProgram codecFuel target)]
"""

PASS_NAMES = ["tailcall", "constprop", "cse", "redundancy", "inline-once"]


def passes_compile(spec):
    """`spec`: comma-separated PASS_NAMES and `inline=<key>` (force-inline that function)."""
    items = [x for x in spec.split(",") if x]
    forced = [x.split("=", 1)[1] for x in items if x.startswith("inline=")]
    flags = {x for x in items if not x.startswith("inline=")}
    bad = flags - set(PASS_NAMES)
    if bad:
        raise SystemExit(f"unknown passes {sorted(bad)}")
    b = lambda x: "true" if x in flags else "false"
    return PASSES_COMPILE.format(
        float=2 if "constprop" in flags else 0, tailcall=b("tailcall"), constprop=b("constprop"),
        cse=b("cse"), redundancy=b("redundancy"),
        inline="true" if ("inline-once" in flags or forced) else "false", once=b("inline-once"),
        forced="[" + ", ".join(json.dumps(k) for k in forced) + "]")


def build(variant, rewrites, compcert, includes, work, out, passes=""):
    """Build the variant's ELF from the pinned units with `rewrites` applied, into out/<variant>."""
    units = UNITS if variant == "dense" else SPARSE_UNITS
    regenerate(work, compcert, includes, stock=False, units_list=units, rewrites=rewrites)
    lean, env = lean_env(work)
    (work / "Explore.lean").write_text(PROGRAM.format(
        units="".join(f'c_unit {u} from "c/csyntax/{u}.json"\n' for u in units), link=" ".join(units),
        compile=passes_compile(passes) if passes else "",
        compile_fn="passCompileJson" if passes else "compileJson"))
    subprocess.run([lean, "--run", "Explore.lean"], cwd=work, env=env, check=True)
    bridge = Bridge(compcert, work, time.monotonic() + 90)
    try:
        bridge.request(dict(operation="print_named", root=str(compcert), configuration=CONFIGURATION,
                            names=json.loads((work / "names.json").read_text()),
                            input=str(work / "asm.json"), output=str(work / f"{variant}.s")))
    finally:
        bridge.close()
    subprocess.run([sys.executable, ROOT / "scripts/align_functions.py", work / f"{variant}.s"], check=True)
    cc = os.environ.get("CC", "cc")
    subprocess.run([cc, "-c", f"{variant}.s", "-o", f"{variant}.o"], cwd=work, check=True)
    shim = Path(os.environ.get("NV_SHIM", ROOT / "c/harness/io_stdio.c"))
    subprocess.run([cc, "-O2", "-I", ROOT / "c/harness", "-c", shim,
                    "-o", "io_stdio.o"], cwd=work, check=True)
    subprocess.run([cc, "-no-pie", "-o", variant, f"{variant}.o", "io_stdio.o",
                    compcert / "runtime/libcompcert.a"], cwd=work, check=True)
    out.mkdir(parents=True)
    for name in ["asm.json", "names.json", f"{variant}.s", variant]:
        shutil.copy2(work / name, out / name)
    return sha((out / variant).read_bytes())


def summarize(cases_csv, baseline, candidate):
    med = {}
    with open(cases_csv) as f:
        for r in csv.DictReader(f):
            if r["solved"] == "1":
                med.setdefault(r["graph"], {})[r["entrant"]] = int(r["median_ns"])
    both = [g for g in med if baseline in med[g] and candidate in med[g]]
    b = [med[g][baseline] for g in both]
    c = [med[g][candidate] for g in both]
    return dict(graphs=len(both), baseline_total_s=sum(b) / 1e9, candidate_total_s=sum(c) / 1e9,
                total_ratio=sum(b) / sum(c),
                paired_geomean=math.exp(sum(math.log(x / y) for x, y in zip(b, c)) / len(both)))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("compcert", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("-I", action="append", default=[], type=Path, dest="includes")
    ap.add_argument("--variant", choices=["dense", "sparse"], default="dense")
    ap.add_argument("--candidate", required=True,
                    help=f"dense: one of {sorted(CANDIDATES)}; sparse: one of {sorted(SPARSE_CANDIDATES)}")
    ap.add_argument("--baseline", type=Path, required=True, help="baseline ELF (the current frame)")
    ap.add_argument("--baseline-label", default="baseline")
    ap.add_argument("--bench", type=Path, required=True, help="experiments/verified-opt of the benchmark lane")
    ap.add_argument("--cpu", required=True)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--passes", default="", help=f"extra verified passes: comma-separated {PASS_NAMES}, inline=<key>")
    ap.add_argument("--build-only", action="store_true", help="build the candidate ELF and stop")
    args = ap.parse_args()
    if args.out.exists():
        ap.error("use a new output directory")
    table = dict(CANDIDATES if args.variant == "dense" else SPARSE_CANDIDATES)
    # `file`: the unit's text is read from the file named by NV_CANDIDATE_FILE.
    table["file"] = lambda source: Path(os.environ["NV_CANDIDATE_FILE"]).read_text()
    unit = "naugraph" if args.variant == "dense" else "nausparse"
    if args.candidate not in table and args.candidate != "none":
        ap.error(f"unknown {args.variant} candidate {args.candidate}")
    subprocess.run(["lake", "build", "NautyVerified.Build.Compile", "NautyVerified.Source.DenseKeys"], cwd=ROOT, check=True)
    args.out.mkdir(parents=True)
    compcert = args.compcert.resolve()
    with tempfile.TemporaryDirectory() as path:
        rewrites = {} if args.candidate == "none" else {unit: table[args.candidate]}
        if args.variant == "dense" and args.candidate == "none":
            raise SystemExit("dense: name a candidate (trivout3a is the repository's)")
        candidate_sha = build(args.variant, rewrites, compcert, args.includes,
                              Path(path), args.out / "candidate", args.passes)
    if args.build_only:
        print(json.dumps(dict(candidate=str(args.out / "candidate" / args.variant), sha256=candidate_sha)))
        return
    entrants = {args.variant: [
        dict(label=args.baseline_label, role="baseline", path=str(args.baseline.resolve())),
        dict(label=f"candidate-{args.candidate}", role="exploration",
             path=str((args.out / "candidate" / args.variant).resolve()))]}
    (args.out / "entrants.json").write_text(json.dumps(entrants, indent=1) + "\n")
    subprocess.run([sys.executable, args.bench / "bench.py", args.out / "entrants.json", args.variant,
                    args.out / "run", "--cpu", args.cpu, "--rounds", str(args.rounds)], check=True)
    summary = summarize(args.out / "run/cases.csv", args.baseline_label, f"candidate-{args.candidate}")
    report = dict(status="EXPLORATORY: candidate not proved", variant=args.variant, candidate=args.candidate,
                  candidate_sha256=candidate_sha, baseline=str(args.baseline),
                  baseline_sha256=sha(args.baseline.read_bytes()), summary=summary)
    (args.out / "explore.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
