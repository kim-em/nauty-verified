"""Check a whole-program proof against the actual C candidate and compiler input."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from c_source import CANDIDATES, SPARSE_CANDIDATES, candidate_source, sparse_candidate_source, nv_io_candidate_source, \
    dense_main_candidate_source

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/".lake/packages/compcert4lean/scripts"))
from prototype import Bridge

UNITS = ["dense_main", "nauty", "nautil", "naugraph", "schreier", "naurng", "zalloc", "nv_io"]
CONFIGURATION = dict(pic=False, pie=False, common=False, optimization="O0")


SPARSE_UNITS = ["sparse_main", "nauty", "nautil", "nausparse", "schreier", "naurng", "zalloc", "nv_io"]


def regenerate(work, compcert, includes, stock, rewrite=candidate_source, units_list=UNITS, rewrites=None):
    """Run the CompCert frontend on the C units (by default the dense program's seven) into
    work/c/csyntax. Units are read from the pinned sources; `rewrites` maps a unit name to a
    rewrite of its text (by default `rewrite` for naugraph and nv_io_candidate_source for nv_io
    unless `stock`)."""
    if rewrites is None:
        rewrites = {} if stock else {"naugraph": rewrite, "nv_io": nv_io_candidate_source,
                                     "dense_main": dense_main_candidate_source}
    src = ROOT/"c/nauty-2.9.3"
    tags = subprocess.check_output(["bash", "-c",
        '. "$1"; printf "%s\\n" $NAUTY_FLAGS $NAUTY_ALLOC_FLAG', "_", ROOT/"c/flags.sh"], text=True).splitlines()
    units = work/"c/csyntax"
    units.mkdir(parents=True)
    includes = [f"-I{path.resolve()}" for path in includes]
    for name in units_list:
        dest = units / (name + ".json")
        source_dir = ROOT / "c/harness" if name in ["dense_main", "sparse_main", "zalloc", "nv_io"] else src
        source = source_dir / (name + ".c")
        # Exploration only: NV_HARNESS_DIR replaces harness units that it contains.
        alt = os.environ.get("NV_HARNESS_DIR")
        if alt and source_dir == ROOT / "c/harness" and (Path(alt) / (name + ".c")).exists():
            source = Path(alt) / (name + ".c")
        if name in rewrites:
            wrapper = work / source.name
            wrapper.write_text(rewrites[name](source))
            source = wrapper
        # Use CompCert's supported portable popcount even if the host defines __POPCNT__.
        macros = [] if name in ("zalloc", "nv_io") else [*tags, "-U__POPCNT__"]
        bridge = Bridge(compcert, work, time.monotonic()+90)
        try:
            bridge.request(dict(root=str(compcert), source=str(source),
                                preprocessor=[*macros, f"-I{src}", f"-I{ROOT / 'c/harness'}", *includes],
                                language=[], standard="c99", configuration=CONFIGURATION,
                                preprocessed=str(work/"input.i"), csyntax=str(dest)))
        finally:
            bridge.close()


def check_nv_io():
    """Both programs share the nv_io unit: c/opt/nv_io.c (the one scripts/export_csyntax.sh exports)
    must be c_source.nv_io_candidate_source of c/harness/nv_io.c."""
    if (ROOT/"c/opt/nv_io.c").read_text() != nv_io_candidate_source(ROOT/"c/harness/nv_io.c"):
        raise SystemExit("c/opt/nv_io.c is not c_source.nv_io_candidate_source of c/harness/nv_io.c")


def check_dense_main():
    """The dense program's main unit: c/opt/dense_main.c (the one scripts/export_csyntax.sh exports)
    must be c_source.dense_main_candidate_source of c/harness/dense_main.c. sparse_main is unchanged."""
    if (ROOT/"c/opt/dense_main.c").read_text() != dense_main_candidate_source(ROOT/"c/harness/dense_main.c"):
        raise SystemExit("c/opt/dense_main.c is not c_source.dense_main_candidate_source of c/harness/dense_main.c")


def lean_env(work):
    lean = Path(subprocess.check_output(["lean","--print-prefix"], cwd=ROOT, text=True).strip())/"bin/lean"
    paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=ROOT, text=True).strip()
    return lean, {**os.environ,"LEAN_PATH":f"{work}:{paths}"}


def emit(work, compcert, lean, env, out, variant="dense"):
    """Compile the Candidate (or, for sparse, SparseCandidate) program in work with
    CompCert4Lean, print, assemble and link into out/<variant>."""
    driver = "EmitC.lean" if variant == "dense" else "EmitSparse.lean"
    shutil.copy(HERE/driver, work/driver)
    subprocess.run([lean, "--run", driver], cwd=work, env=env, check=True)
    bridge = Bridge(compcert, work, time.monotonic()+90)
    try:
        bridge.request(dict(operation="print_named", root=str(compcert),
                            configuration=CONFIGURATION, names=json.loads((work/"names.json").read_text()),
                            input=str(work/"asm.json"), output=str(work/f"{variant}.s")))
    finally:
        bridge.close()
    printed = work/f"{variant}.printed.s"
    shutil.copyfile(work/f"{variant}.s", printed)
    subprocess.run([sys.executable, ROOT/"scripts/align_functions.py", work/f"{variant}.s"], check=True)
    # The rewrite is trusted; check mechanically that it changed only .align lines.
    subprocess.run([sys.executable, ROOT/"scripts/check_align_diff.py", printed, work/f"{variant}.s"],
                   check=True)
    cc = os.environ.get("CC", "cc")
    subprocess.run([cc, "-c", f"{variant}.s", "-o", f"{variant}.o"], cwd=work, check=True)
    subprocess.run([cc, "-O2", "-I", ROOT/"c/harness", "-c", ROOT/"c/harness/io_stdio.c",
                    "-o", "io_stdio.o"], cwd=work, check=True)
    subprocess.run([cc, "-no-pie", "-o", variant, f"{variant}.o", "io_stdio.o",
                    compcert/"runtime/libcompcert.a"], cwd=work, check=True)
    out.mkdir(parents=True)
    for name in ["asm.json", "names.json", f"{variant}.s", variant]:
        shutil.copy2(work/name, out/name)




def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compcert", type=Path, help="configured CompCert source tree")
    ap.add_argument("--stock", action="store_true", help="regenerate the compiler inputs from the pinned unmodified sources")
    ap.add_argument("--proof", type=Path,
                    help="module supplying NautyVerified.Optimization.Candidate.accepted")
    ap.add_argument("--build", type=Path, metavar="DIR",
                    help="after proof passes, emit assembly and link the checked program in a new directory")
    ap.add_argument("-I", dest="includes", action="append", type=Path, default=[],
                    help="additional frontend include directory, before system headers")
    ap.add_argument("--candidate", choices=sorted(CANDIDATES), default="cellsps",
                    help="naugraph.c rewrite to check (default: cellsps, the one in c/opt and the repository proof)")
    ap.add_argument("--sparse", choices=sorted(SPARSE_CANDIDATES), nargs="?", const="iasg",
                    help="check the sparse program instead, with this nausparse.c rewrite (default: iasg, "
                         "the one in c/opt and the repository proof; --proof defaults to SparseProof.lean)")
    ap.add_argument("--swar-lemmas", action="store_true",
                    help="compile the SWAR proof modules for use by a candidate whole-program proof")
    ap.add_argument("--check-swar", action="store_true",
                    help="audit the SWAR helper, counting loops and stable identifiers")
    args = ap.parse_args()
    if args.sparse:
        if args.stock or args.check_swar or args.swar_lemmas:
            ap.error("--sparse checks a nausparse.c rewrite; --stock and the SWAR options are dense only")
        if args.build is not None and args.build.exists():
            ap.error("--build requires a new output directory")
        return main_sparse(args)
    if args.check_swar and (args.stock or args.build or args.proof):
        ap.error("--check-swar audits partial SWAR proofs; use --proof for a full build")
    if args.build is not None and args.build.exists():
        ap.error("--build requires a new output directory")
    rewrite = CANDIDATES["swar" if args.check_swar else args.candidate]
    # The repository's own optimized unit must be the default candidate's text.
    if (ROOT/"c/opt/naugraph.c").read_text() != candidate_source(ROOT/"c/nauty-2.9.3/naugraph.c"):
        raise SystemExit("c/opt/naugraph.c is not c_source.candidate_source of the pinned naugraph.c")
    check_nv_io()
    check_dense_main()
    subprocess.run(["lake", "build", "NautyVerified.Statement.Final"], cwd=ROOT, check=True)
    compcert = args.compcert.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        regenerate(work, compcert, args.includes, args.stock, rewrite)
        lean, env = lean_env(work)
        def module(source, name):
            shutil.copy(source, work / (name + ".lean"))
            subprocess.run([lean, "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)

        module(HERE / "Candidate.lean", "Candidate")
        module(HERE.parent / "kraken/Audit.lean", "Audit")
        if args.check_swar or args.swar_lemmas:
            module(HERE / "Popcount.lean", "Popcount")
            for name in ["PopcountClight", "Refine1Count", "RefineCount"]:
                module(HERE / "swar-proof" / (name + ".lean"), name)
            module(HERE / "swar-proof/StableLink.lean", "StableLink")
        if args.check_swar:
            subprocess.run([lean, "--stdin"], cwd=work, env=env, check=True, text=True, input="""import RefineCount
import StableLink
import Audit
#audit NautyVerified.Optimization.Candidate.nv_popcount_satisfies
#audit NautyVerified.Optimization.Candidate.wp_nv_popcount
#audit NautyVerified.Optimization.Candidate.refine_popcount_calls
#audit NautyVerified.Optimization.Candidate.wp_cnt1
#audit NautyVerified.Optimization.Candidate.firstCount_eq
#audit NautyVerified.Optimization.Candidate.firstCount_temps_distinct
#audit NautyVerified.Optimization.Candidate.subsequentCount_eq
#audit NautyVerified.Optimization.Candidate.subsequentCount_temps_distinct
#audit NautyVerified.Optimization.Candidate.wp_popLoop
#audit NautyVerified.Optimization.Candidate.firstLoop_eq
#audit NautyVerified.Optimization.Candidate.firstLoop_temps_distinct
#audit NautyVerified.Optimization.Candidate.subsequentLoop_eq
#audit NautyVerified.Optimization.Candidate.subsequentLoop_temps_distinct
#audit NautyVerified.Optimization.StableCandidate.unchanged_defs
#audit NautyVerified.Optimization.StableCandidate.same_definition_order
#audit NautyVerified.Optimization.StableCandidate.same_public
#audit NautyVerified.Optimization.StableCandidate.same_layouts
#audit NautyVerified.Optimization.StableCandidate.same_entry
#audit NautyVerified.Optimization.StableCandidate.same_fresh
#audit NautyVerified.Optimization.StableCandidate.popcount_id
#audit NautyVerified.Optimization.StableCandidate.same_symbols
""")
            print("SWAR helper, both counting loops and stable-link comparison passed the axiom audit.")
            return
        module(args.proof or HERE / "StockProof.lean", "Proof")
        subprocess.run([lean,"--stdin"],cwd=work,env=env,check=True,text=True,input="""import Candidate
import Proof
import Audit
theorem candidateCertified : NautyVerified.Optimization.Candidate.Correct :=
  NautyVerified.Optimization.Candidate.accepted
#audit candidateCertified
#print axioms candidateCertified
""")
        print("Full C proof passed for this compiler input.", flush=True)
        if args.build is not None:
            emit(work, compcert, lean, env, args.build)
            print(f"Built {args.build/'dense'}.")


def main_sparse(args):
    """The sparse program: SPARSE_UNITS with nausparse.c rewritten, against SparseCandidate.Correct."""
    rewrite = SPARSE_CANDIDATES[args.sparse]
    if (ROOT/"c/opt/nausparse.c").read_text() != sparse_candidate_source(ROOT/"c/nauty-2.9.3/nausparse.c"):
        raise SystemExit("c/opt/nausparse.c is not c_source.sparse_candidate_source of the pinned nausparse.c")
    check_nv_io()
    subprocess.run(["lake", "build", "NautyVerified.Statement.SparseFinal"], cwd=ROOT, check=True)
    compcert = args.compcert.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        regenerate(work, compcert, args.includes, False, units_list=SPARSE_UNITS,
                   rewrites={"nausparse": rewrite, "nv_io": nv_io_candidate_source})
        lean, env = lean_env(work)
        def module(source, name):
            shutil.copy(source, work / (name + ".lean"))
            subprocess.run([lean, "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)

        module(HERE / "SparseCandidate.lean", "SparseCandidate")
        module(HERE.parent / "kraken/Audit.lean", "Audit")
        module(args.proof or HERE / "SparseProof.lean", "Proof")
        subprocess.run([lean,"--stdin"],cwd=work,env=env,check=True,text=True,input="""import SparseCandidate
import Proof
import Audit
theorem candidateCertified : NautyVerified.Optimization.SparseCandidate.Correct :=
  NautyVerified.Optimization.SparseCandidate.accepted
#audit candidateCertified
#print axioms candidateCertified
""")
        print("Full C proof passed for this sparse compiler input.", flush=True)
        if args.build is not None:
            emit(work, compcert, lean, env, args.build, "sparse")
            print(f"Built {args.build/'sparse'}.")


if __name__ == "__main__":
    main()
