import Track4.Sp.Fn.RefineSg.Iface
import Track4.Sp.Fn.RefineSg.RipB
import Track4.Sp.Fn.RefineSg.RipC
import Track4.Sp.Fn.RefineSg.Calls

/-!
# `refine_sg`: transfer from `refineSgProg` to `sparseProg`, and the entry address

Segment proofs run `kstep` over `refineSgProg` under an arbitrary `WellFormedLayout`, given the
`rip`-relative and call-target facts `AddrOk` of that layout (`RipA/B/C`, `Calls`, generated);
`xfer` moves the result to `sparseProg` at the addresses `sA`, instantiating the layout with
`chunk060_WF`, where `AddrOk` holds (`addrOk_sgA`).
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

/-- **Transfer** a run of `refineSgProg` (any layout with the address facts) to `sparseProg`.
Addresses past the end are clamped (`min j 1555`), as in the dense `xfer`. -/
theorem xfer (F : (Nat → Int64) → MachineState → Prop) (k : Nat) (hk : k ≤ 1555)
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
  have h1 := chunk060_eventually (@key chunk060 chunk060_eq chunk060_WF addrOk_sgA)
  have e : (fun j => (letI := chunk060_WF; chunk060.toExecutable.addrOf (min j 1555))) =
      fun j => sA (min j 1555) := funext fun j => chunk060_addrOf _ (Nat.min_le_right _ _)
  rw [e, chunk060_addrOf k hk] at h1
  exact h1

theorem sg_entry_layout : (letI := chunk060_layout; chunk060.toExecutable.addrOf 0) = 0x40aa40 := by
  decide +kernel

/-- `refine_sg`'s entry is directive 0. -/
theorem sA_zero : sA 0 = Int64.ofInt Track4.SparseDispatch.refineSgA := by
  rw [sA, ← chunk060_addrOf' 0 (by decide), sg_entry_layout]
  decide

end Track4.Sp.Fn.RefineSg
