import Track4.Sp.Fn.RefineSg.Iface
import Track4.Sp.Fn.RefineSg.RipB
import Track4.Sp.Fn.RefineSg.RipC
import Track4.Sp.Fn.RefineSg.Calls

/-!
# `refine_sg`: transfer from `refineSgProg` to `sparseProg`, and the entry address

Segment proofs run `kstep` over `refineSgProg` under an arbitrary `WellFormedLayout`, given the
`rip`-relative and call-target facts `AddrOk` of that layout (`RipA/B/C`, `Calls`, generated);
`xfer` moves the result to `sparseProg` at the addresses `sA = sgA`, instantiating the layout
with `refineSgProg`'s own sized layout `sgWF`, where `AddrOk` holds (`addrOk_sgA`), and moving
the run by the shadow lemma `sg_shadow`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64
open Track4.Sparse

/-- All the address facts of a layout of `refine_sg`. -/
structure AddrOk (A : Nat → Int64) : Prop where
  ripA : RipA A
  ripB : RipB A
  ripC : RipC A
  calls : Calls A

theorem addrOk_sgA : AddrOk sgA := ⟨ripa_sgA, ripb_sgA, ripc_sgA, calls_sgA⟩

/-- **Transfer** a run of `refineSgProg` (any layout with the address facts) to `sparseProg`:
instantiate the layout with `refineSgProg`'s own (`sgWF`, where `AddrOk` holds), then move the
run by the shadow lemma (`sg_shadow`). Addresses past the end are clamped (`min j 1555`). -/
theorem xfer (F : (Nat → Int64) → MachineState → Prop) (k : Nat) (_hk : k ≤ 1555)
    (s : MachineData)
    (h : ∀ [WellFormedLayout refineSgProg],
      AddrOk (fun j => refineSgProg.toExecutable.addrOf j) →
      Eventually (step1 refineSgProg.toExecutable)
        (F fun j => refineSgProg.toExecutable.addrOf (min j 1555))
        ⟨s, refineSgProg.toExecutable.addrOf k⟩) :
    Eventually (step1 sparseProg.toExecutable) (F fun j => sA (min j 1555)) ⟨s, sA k⟩ := by
  have key : ∀ q : Program, q = refineSgProg → ∀ [WellFormedLayout q],
      AddrOk (fun j => q.toExecutable.addrOf j) →
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf (min j 1555))
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _ ha; exact h ha
  have h1 := @key (sgD.map Prod.fst) sgD_fst sgWF (by rw [sgWF_exe]; exact addrOk_sgA)
  rw [sgWF_exe] at h1
  exact sg_shadow h1

/-- `refine_sg`'s entry is directive 0. -/
theorem sA_zero : sA 0 = Int64.ofInt Track4.SparseDispatch.refineSgA := by
  show sgA 0 = _; simp only [sgA_eq]; decide

end Track4.Sp.Fn.RefineSg
