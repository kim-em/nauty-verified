"""Audit the same ELFs used by the benchmark and save the scope and identities."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PILOT = ROOT / "experiments/kraken"
BINS = ROOT / ".lake/threeway"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt", type=Path)
    ap.add_argument("--run", action="append", type=Path, required=True,
                    help="benchmark run.json to check against the audited O2 executable")
    args = ap.parse_args()
    before = {opt: digest(BINS / opt / "dense") for opt in ["O2", "Os"]}
    for run in args.run:
        if json.loads(run.read_text())["artifact_sha256"]["optimized"] != before["O2"]:
            raise ValueError(f"benchmark used a different optimized binary in {run}")
    log = subprocess.check_output([PILOT / "check.sh"], cwd=ROOT, env={
        **os.environ, "KRAKEN_BIN_DIR": str(BINS)}, text=True)
    # check.sh hashes its private ELF copies, extracts them, then runs Lean.
    for opt,sha in before.items():
        if not any(line.startswith(sha+"  ") and line.endswith("/"+opt+"/dense") for line in log.splitlines()):
            raise ValueError(f"audited image differs from {opt} benchmark build")
    receipt = {"elf_sha256":before, "scope":"SysV x86-64 nextelement and linked dense undirected isautom",
               "whole_program_theorem":None,
               "theorems":["KrakenPilot.linked_isautom_refines_hex","KrakenPilot.linked_empty_refines_hex",
                           "KrakenPilot.nextelement_correct"],
               "kraken_commit":"7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21",
               "allowed_axioms":["propext","Classical.choice","Quot.sound"],
               "proof_sources_sha256":{p.name:digest(p) for p in sorted(PILOT.iterdir())
                                       if p.suffix in {".lean",".py",".sh",".S"}},
               "checks":log.splitlines()[-2:]}
    args.receipt.write_text(json.dumps(receipt, indent=2)+"\n")
    print("\n".join(receipt["checks"]))


if __name__ == "__main__":
    main()
