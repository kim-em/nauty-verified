"""Check a whole-program proof against the actual C candidate and compiler input."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from c_source import candidate_source

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("compcert", type=Path, help="configured CompCert source tree")
    ap.add_argument("--stock", action="store_true", help="positive control using the pinned unmodified Csyntax units")
    ap.add_argument("--proof", type=Path, default=HERE/"StockProof.lean",
                    help="module supplying NautyVerified.Optimization.Candidate.accepted")
    args = ap.parse_args()
    compcert = args.compcert.resolve()
    src = ROOT/"c/nauty-2.9.3"
    tags = subprocess.check_output(["bash", "-c",
        '. "$1"; printf "%s\\n" $NAUTY_FLAGS $NAUTY_ALLOC_FLAG', "_", ROOT/"c/flags.sh"], text=True).splitlines()
    sys.path.insert(0, str(ROOT/".lake/packages/compcert4lean/scripts"))
    from prototype import Bridge
    lean = Path(subprocess.check_output(["lean","--print-prefix"], cwd=ROOT, text=True).strip())/"bin/lean"
    paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=ROOT, text=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        units = work/"c/csyntax"
        units.mkdir(parents=True)
        for name in ["dense_main", "nauty", "nautil", "naugraph", "schreier", "naurng", "zalloc"]:
            dest = units / (name + ".json")
            if args.stock:
                dest.symlink_to(ROOT / "c/csyntax" / dest.name)
                continue
            source_dir = ROOT / "c/harness" if name in ["dense_main", "zalloc"] else src
            source = source_dir / (name + ".c")
            if name == "naugraph":
                wrapper = work / source.name
                wrapper.write_text(candidate_source(source))
                source = wrapper
            macros = [] if name == "zalloc" else [*tags, "-U__POPCNT__"]
            request = dict(root=str(compcert), source=str(source),
                           preprocessor=[*macros, f"-I{src}", f"-I{ROOT / 'c/harness'}"], language=[],
                           standard="c99", configuration=dict(pic=False,pie=False,common=False,optimization="O0"),
                           preprocessed=str(work/"input.i"), csyntax=str(dest))
            bridge = Bridge(compcert, work, time.monotonic()+90)
            try:
                bridge.request(request)
            finally:
                bridge.close()
        env = {**os.environ,"LEAN_PATH":f"{work}:{paths}"}
        for file, name in [(HERE/"Candidate.lean","Candidate"), (args.proof,"Proof"),
                           (HERE.parent/"kraken/Audit.lean","Audit")]:
            shutil.copy(file, work/(name+".lean"))
            subprocess.run([lean,"-o",name+".olean",name+".lean"],cwd=work,env=env,check=True)
        subprocess.run([lean,"--stdin"],cwd=work,env=env,check=True,text=True,input="""import Proof
import Audit
open NautyVerified.Optimization.Candidate
theorem candidateCertified : Correct := accepted
#audit candidateCertified
""")
        print("Full C candidate proof passed for this compiler input.")


if __name__ == "__main__":
    main()
