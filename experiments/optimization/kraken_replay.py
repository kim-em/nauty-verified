"""Decode the linked handwritten isautom at its real addresses and replay it in pinned Kraken."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"hybrid"))
from extract import extract

PIN = "7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout", type=Path)
    ap.add_argument("binary", type=Path)
    ap.add_argument("receipt", type=Path)
    args = ap.parse_args()
    checkout = args.checkout.resolve()
    rev = subprocess.check_output(["git","rev-parse","HEAD"],cwd=checkout,text=True).strip()
    if rev != PIN:
        raise ValueError("unexpected Kraken commit")
    subprocess.run(["git","diff","--quiet","HEAD","--"],cwd=checkout,check=True)
    subprocess.run(["lake","build","Kraken.X64.Parser","Kraken.X64.OmniSemantics"],cwd=checkout,check=True)
    start, lines, sizes, pcs = extract(args.binary,"isautom")
    with tempfile.TemporaryDirectory() as path:
        work = Path(path)
        source = """import Kraken.X64.Parser
import Kraken.X64.OmniSemantics
open Kraken.X64.Parser
def kernelProgram : Program := ⸨prog|
""" + "\n".join(lines) + f"""
⸩
private def sizes : Array Nat := #{sizes}
def kernelLayout : Kraken.WellFormedLayout kernelProgram where
  start := {start}
  instrSize i := max 1 (sizes[i]?.getD 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel
example : (List.range kernelProgram.length).map (kernelLayout.apply kernelProgram).addrOf =
    {pcs} := by decide +kernel
"""
        (work/"KernelProgram.lean").write_text(source)
        for mod in ["Cases","ReplayCore"]:
            shutil.copy(HERE.parent/"kraken"/(mod+".lean"),work)
        shutil.copy(HERE/"ReplayKernel.lean",work)
        shutil.copy(checkout/"lean-toolchain",work)
        paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=checkout,text=True).strip()
        env = {**os.environ,"LEAN_PATH":f"{work}:{paths}"}
        for mod in ["Cases","ReplayCore","KernelProgram"]:
            subprocess.run(["lean","-o",mod+".olean",mod+".lean"],cwd=work,env=env,check=True)
        result = subprocess.check_output(["lean","--run","ReplayKernel.lean"],cwd=work,env=env,text=True)
        args.receipt.write_text(json.dumps(dict(elf_sha256=hashlib.sha256(args.binary.read_bytes()).hexdigest(),
            kraken=PIN, symbol="isautom", entry=start, decoded_lean_sha256=hashlib.sha256(source.encode()).hexdigest(),
            result=result.strip()),indent=2)+"\n")
        print(result.strip())


if __name__ == "__main__":
    main()
