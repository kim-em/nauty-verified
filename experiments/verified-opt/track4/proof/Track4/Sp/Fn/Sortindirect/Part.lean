import Track4.Sp.Fn.Sortindirect.PartScan

/-!
# `sortindirect`'s partition block: `PartB` from its four straight-line regions and the
partition loop (`PartScan.scan_loop`)

* `PivB`  (idx 18 → 50): pivot (median of 3 / of 9), spill `nn`, cursors; `PHead` of the first pass.
* `RunLB` (idx 66 → 147): `ba`, `dc` spilled, the left block swap.
* `RunRB` (idx 147 → 223): the right block swap; the array is `(partition …).1`.
* `PushB` (idx 223 → 330 / 244): the pushes of `children`, then `L407d81` or `L407c38`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.Sortindirect.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortindirect
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

section Blocks
variable [WellFormedLayout sortindirectProg]

/-- idx 18 (`L407930`) to the first left scan head. -/
def PivB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtDisp P a s0 nn rest s → 10 < nn →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 50 ∧
        PHead P a s0 nn rest (nn + 1) nn a s0 s0 (s0 + nn) (s0 + nn) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 18⟩

/-- idx 66 (`L4079e2`) to idx 147 (`L407af3`). -/
def RunLB (P : Par) : Prop :=
  ∀ a s0 nn rest s, P.Out a ((s0, nn) :: rest) → 10 < nn → PExit P a s0 nn rest s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ PRunL P a s0 nn rest st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 66⟩

/-- idx 147 (`L407af3`) to idx 223 (`L407be9`). -/
def RunRB (P : Par) : Prop :=
  ∀ a s0 nn rest s, P.Out a ((s0, nn) :: rest) → 10 < nn → PRunL P a s0 nn rest s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ PRunR P a s0 nn rest st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 147⟩

/-- idx 223 (`L407be9`): the pushes, to `L407d81` or `L407c38` (the post of `PartB`). -/
def PushB (P : Par) : Prop :=
  ∀ a s0 nn rest s, P.Out a ((s0, nn) :: rest) → 10 < nn → PRunR P a s0 nn rest s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      let stk := children s0 nn (partition a P.Y s0 nn).2.1 (partition a P.Y s0 nn).2.2 rest
      (st.pc = sortindirectProg.toExecutable.addrOf 330 ∧ AtNext P (partition a P.Y s0 nn).1 stk st.data) ∨
      ∃ s1 n1 rest1, stk = (s1, n1) :: rest1 ∧ st.pc = sortindirectProg.toExecutable.addrOf 244 ∧
        AtPop P (partition a P.Y s0 nn).1 s1 n1 rest1 st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 223⟩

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

end Track4.Sp.Fn.Sortindirect.Part
