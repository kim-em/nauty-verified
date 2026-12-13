import Track4.Sp.Fn.Sortints.PartScanR
import Track4.Sp.Fn.Sortints.PartPiv
import Track4.Sp.Fn.Sortints.PartPush

/-!
# `sortints`'s partition block: `PartB` from its four straight-line regions and the partition
loop (`PartScanR.scan_loop`)

* `PivB`  (idx 18 → 46, `PartPiv.piv_b`): pivot, spill `nn`, cursors; `PHead` of the first pass.
* `RunLB` (idx 62 → 143): `ba`, `dc` spilled, the left block copy.
* `RunRB` (idx 143 → 219): the right block copy; the array is `(partition …).1`.
* `PushB` (idx 219 → 323 / 240, `PartPush.push_b`): the pushes of `children`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.Sortints.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortints
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

section Blocks
variable [WellFormedLayout sortintsProg]

/-- idx 62 (`L4080d2`) to idx 143 (`L4081e3`). -/
def RunLB (P : Par) : Prop :=
  ∀ a s0 nn rest s, P.Out a ((s0, nn) :: rest) → 10 < nn → PExit P a s0 nn rest s →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ PRunL P a s0 nn rest st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 62⟩

/-- idx 143 (`L4081e3`) to idx 219 (`L4082de`). -/
def RunRB (P : Par) : Prop :=
  ∀ a s0 nn rest s, P.Out a ((s0, nn) :: rest) → 10 < nn → PRunL P a s0 nn rest s →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ PRunR P a s0 nn rest st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 143⟩

theorem part_of_regions (P : Par) (hok : P.Ok) (hPv : PivB P) (hL : RunLB P) (hR : RunRB P)
    (hPu : PushB P) : PartB P := by
  intro a s0 nn rest s hd hn
  have hout := hd.1
  have hob := outer_bounds hout
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  refine eventually_trans _ _ _ _ (hPv a s0 nn rest s hd hn) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hh⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _ ((scan_loop P hok a s0 nn rest hseg (2 * nn + 1) (nn + 1) nn a
    s0 s0 (s0 + nn) (s0 + nn) d1).1 (by omega) hh) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, hh⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _ (hL a s0 nn rest d2 hout hn hh) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc, hh⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _ (hR a s0 nn rest d3 hout hn hh) ?_
  rintro ⟨d4, pc4⟩ ⟨hpc, hh⟩
  simp only at hpc; subst hpc
  exact hPu a s0 nn rest d4 hout hn hh

end Blocks

end Track4.Sp.Fn.Sortints.Part
