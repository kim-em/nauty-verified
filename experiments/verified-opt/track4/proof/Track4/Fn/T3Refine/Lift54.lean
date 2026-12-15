import Track4.Fn.T3Refine.ContractNext

/-!
# `t3Prog` placed as `chunk054` (iteration 12)

Since iteration 12, `t3_refine` jumps out of its chunk (to `t3_rsel`, `t3_rout`) and back, so
the segments that pass through those chunks are stated over the dense program. `L54` is the
layout of `t3Prog` that the dense image induces; `lift54` turns a run of `t3Prog` under it into
a run of the image; `a54`: its addresses are `dA3`'s.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk054 chunk054_layout chunk054_eventually' chunk054_addrOf')

set_option maxRecDepth 100000

/-- `t3Prog` placed as chunk054. -/
noncomputable def L54 : WellFormedLayout t3Prog := chunk054_eq ▸ chunk054_layout

theorem exe_cast3 {p q : Program} (h : q = p) (L : WellFormedLayout q) :
    (letI : WellFormedLayout p := h ▸ L; p.toExecutable) = (letI := L; q.toExecutable) := by
  subst h; rfl

theorem exe54 : (letI := L54; t3Prog.toExecutable) = (letI := chunk054_layout; chunk054.toExecutable) :=
  exe_cast3 (p := t3Prog) (q := chunk054) chunk054_eq chunk054_layout

theorem lift54 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L54; Eventually (step1 t3Prog.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk054_eventually' (by rw [exe54] at h; exact h)

theorem a54 (k : Nat) : (@tA L54 k) = (letI := chunk054_layout; chunk054.toExecutable.addrOf k) := by
  show (letI := L54; t3Prog.toExecutable).addrOf k = _; rw [exe54]

theorem a54d (k : Nat) (hk : k ≤ 596) : (@tA L54 k) = dA3 k := by
  rw [a54]; exact chunk054_addrOf' k hk

end Track3.Refine
