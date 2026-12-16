#!/usr/bin/env python3
"""orphans.py WORKTREE: list NautyVerified/**/*.lean not in the import closure of check.sh's
`lake build NautyVerified.…` roots, minus an explicit WHITELIST (each entry with a class, a reason and
the commit that orphaned it).  Exit status 1 if any non-whitelisted orphan remains, or if a whitelisted
module has become stale in the other direction (now in the closure, or deleted), so the list is kept honest.

Classes: tool  = lean_exe root or a helper only tools import (built by `lake build <exe>` in scripts/);
         dead  = a Clight proof of C that an asm leaf (or a restructured caller) replaced;
         stale = no longer compiles against the current tree (listed for the write-up).
Proposed by O39 (track 2); see its REPORT.txt for the per-file evidence."""
import re, sys
from pathlib import Path

WHITELIST = {
    # --- tooling (lakefile lean_exe roots and their helpers; on main these are orphans too) ---
    "NautyVerified.Build.Main":       ("tool", "lean_exe nvCompile root (scripts/build_binary.sh)", "fbda8f9a"),
    "NautyVerified.Exec.Main":        ("tool", "lean_exe nvInterp root (scripts/run_interp.sh, CI)", "4128eca5"),
    "NautyVerified.Exec.Interp":      ("tool", "the interpreter, imported only by Exec.Main (nvInterp)", "4128eca5"),
    "NautyVerified.Tools.SparseExpected": ("tool", "lean_exe nvSparseExpected root (scripts/run_expected.sh, CI)", "58f8a9ac"),
    "NautyVerified.Tools.PrintClight": ("tool", "Clight printer, imported only by the default-target root NautyVerified.lean", "none (never in a proof closure)"),
    "NautyVerified.Basic":            ("tool", "repository-setup stub (imports CompCert4Lean, HexGraphIso); only NautyVerified.lean imports it", "5f8c1f89"),
    # --- dead: C proofs replaced by asm leaves / restructured callers ---
    "NautyVerified.Proofs.Permset.Many":      ("dead", "permset's Clight proof; updatecan now calls the asm permset_core", "9375eaf8"),
    "NautyVerified.Proofs.Permset.One":       ("dead", "as Permset.Many", "9375eaf8"),
    "NautyVerified.Proofs.Permset.Satisfies": ("dead", "as Permset.Many (last importer Updatecan/Rows dropped it)", "9375eaf8"),
    "NautyVerified.Proofs.Refine.NontrivialList": ("dead", "dense nontrivial-pass list proof; refine_cells (asm) owns the list", "1fc30cac"),
    "NautyVerified.Proofs.IsautomCore.FunSpec":   ("dead", "C-side funSpec of isautom_core, never consumed (asm leaf; TRUST cites IsautomCore.Spec)", "33fde7e3 (created orphan)"),
    "NautyVerified.Proofs.Sparse.BestcellSgCore.FunSpec": ("dead", "C-side funSpec of bestcell_sg_core, never consumed (asm leaf; TRUST cites BestcellSgCore.Spec)", "b732e51c (created orphan)"),
    "NautyVerified.Proofs.Sparse.Refine.Trivial.CellModel": ("dead", "refine_sg trivial-pass model; refine_sg_pure is asm", "ca0e3301"),
    "NautyVerified.Proofs.Sparse.Refine.Trivial.Pure":      ("dead", "imported only by Trivial.CellModel", "c3094b17 (created orphan)"),
    "NautyVerified.Spec.SparseInts":           ("dead", "sortints spec; only the Ints proofs import it", "ca0e3301"),
}
for _m in ["Finish", "Frame", "Ins", "Main", "Part", "Pivot", "Satisfies", "Scan", "Stack", "Syntax"]:
    WHITELIST[f"NautyVerified.Proofs.Sparse.Ints.{_m}"] = (
        "dead", "sortints' Clight proof; refine_sg's nontrivial pass (Nontrivial/Sort) removed with refine_sg_pure asm", "ca0e3301")
# Entries whose class must become "stale" if they stop compiling: set STALE below from REPORT.txt.
STALE = {"NautyVerified.Proofs.Refine.NontrivialList"}  # 3 errors (Tmp.ok gone, wp_loop vs cellLoopNL), O39 private compile
for _m in STALE:
    c, r, h = WHITELIST[_m]; WHITELIST[_m] = ("stale", r, h)

R = Path(sys.argv[1]); cs = (R/"experiments/hybrid/check.sh").read_text()
roots = []
for line in cs.splitlines():
    m = re.match(r'\s*lake build (NautyVerified\..*)', line)
    if m: roots += [t for t in m.group(1).split() if t.startswith("NautyVerified")]
def path(mod): return R/(mod.replace(".", "/") + ".lean")
seen = set(); stack = list(roots)
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m); p = path(m)
    if not p.exists(): continue
    for im in re.findall(r'^import\s+(\S+)', p.read_text(), re.M):
        if im.startswith("NautyVerified"): stack.append(im)
allf = sorted(str(p.relative_to(R))[:-5].replace("/", ".") for p in (R/"NautyVerified").rglob("*.lean"))
orph = [m for m in allf if m not in seen]
bad = [m for m in orph if m not in WHITELIST]
listed_in = [m for m in WHITELIST if m in seen]
gone = [m for m in WHITELIST if m not in allf]
print(f"roots {len(roots)}; closure {len(seen)}; NautyVerified files {len(allf)}; "
      f"orphans {len(orph)} (whitelisted {len(orph) - len(bad)})")
for m in orph:
    if m in WHITELIST:
        c, r, h = WHITELIST[m]; print(f"WHITELISTED {c:5} {m}  [{h}] {r}")
for m in bad: print("ORPHAN", m)
for m in listed_in: print("WHITELIST-STALE (now checked, remove entry)", m)
for m in gone: print("WHITELIST-STALE (file deleted, remove entry)", m)
sys.exit(1 if bad or listed_in else 0)
