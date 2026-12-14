import Track4.Sp.Fn.RefineSg.Prog
import Track4.Dense.LayoutShadow

/-!
# `refine_sg`: its own layout, and the shadow facts against piece 60

`refineSgProg` (the old literal, a trap at 509) placed at `0x40aa40` with the sizes `szs` of its
directives (`sgD`) is its own sized layout `sgLayout`; `sgA k` are its addresses. `sgA_eq`
reduces `sgA k` to a prefix sum of `szs`; `sgaval` proves address equations. `sg_walk` and
`sg_labels` (kernel-checked) make `sgD` a shadow of today's piece 60 (`chunk060_expected`), and
`sg_shadow` moves a run of `sgD` to `sparseProg` (`eventually_chunk_shadow`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Track4.Sparse Track4.Dense

set_option maxRecDepth 100000

/-- The sizes of `refineSgProg`'s 1555 directives (labels 0), those of piece 60 before the slice. -/
def szs : List Nat := [2, 3, 3, 2, 3, 2, 2, 3, 1, 1, 7, 4, 8, 5, 5, 4, 7, 5, 4, 5, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 7, 3, 2, 3, 6, 0, 5, 5, 7, 5, 5, 3, 7, 6, 6, 8, 0, 7, 7, 3, 2, 3, 6, 0, 5, 5, 7, 5, 7, 3, 6, 6, 8, 5, 0, 5, 2, 5, 5, 5, 8, 3, 3, 4, 5, 2, 7, 0, 7, 4, 4, 0, 2, 3, 3, 5, 2, 2, 2, 5, 5, 5, 2, 6, 7, 8, 2, 7, 3, 2, 2, 0, 3, 3, 2, 2, 0, 3, 4, 4, 2, 3, 2, 4, 0, 5, 3, 2, 4, 5, 2, 2, 2, 2, 0, 5, 2, 4, 6, 5, 6, 7, 3, 5, 3, 4, 6, 7, 8, 2, 3, 3, 3, 2, 6, 2, 3, 2, 8, 3, 4, 3, 5, 8, 2, 7, 3, 3, 4, 3, 5, 8, 5, 8, 3, 6, 3, 3, 3, 5, 8, 3, 2, 0, 3, 0, 8, 6, 0, 5, 3, 4, 4, 8, 4, 3, 2, 5, 4, 4, 4, 7, 3, 6, 5, 3, 3, 2, 0, 4, 3, 4, 3, 2, 0, 4, 3, 2, 3, 2, 5, 3, 5, 2, 6, 3, 5, 2, 0, 3, 6, 3, 6, 4, 3, 4, 3, 4, 3, 3, 5, 3, 3, 3, 0, 5, 4, 4, 5, 6, 0, 4, 4, 3, 3, 4, 3, 2, 3, 4, 3, 3, 4, 3, 4, 3, 3, 2, 3, 2, 0, 7, 5, 5, 5, 5, 0, 5, 5, 3, 3, 5, 6, 5, 5, 2, 3, 6, 0, 3, 3, 3, 3, 1, 0, 7, 6, 7, 3, 5, 3, 8, 4, 6, 4, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 2, 4, 4, 3, 8, 4, 6, 3, 2, 4, 4, 3, 8, 4, 6, 3, 2, 4, 4, 3, 8, 4, 6, 0, 5, 5, 5, 4, 8, 3, 2, 4, 8, 3, 3, 8, 3, 3, 4, 5, 6, 3, 5, 5, 7, 4, 3, 6, 8, 4, 6, 0, 7, 5, 3, 7, 7, 5, 7, 8, 6, 0, 5, 5, 4, 4, 5, 4, 3, 6, 5, 3, 5, 4, 4, 2, 5, 0, 4, 0, 4, 3, 2, 0, 3, 4, 8, 3, 2, 3, 4, 4, 2, 5, 4, 4, 4, 4, 5, 0, 4, 4, 7, 5, 2, 5, 3, 2, 0, 5, 0, 6, 5, 5, 6, 5, 5, 6, 3, 5, 5, 4, 6, 6, 0, 9, 5, 3, 3, 4, 0, 5, 5, 5, 4, 5, 7, 8, 3, 4, 4, 6, 4, 3, 5, 3, 4, 3, 4, 6, 4, 2, 2, 0, 4, 4, 6, 0, 4, 2, 3, 3, 2, 5, 3, 5, 3, 5, 5, 6, 3, 5, 2, 10, 0, 3, 6, 2, 6, 4, 5, 4, 5, 3, 4, 3, 3, 5, 3, 2, 3, 0, 4, 3, 5, 2, 0, 4, 2, 3, 3, 3, 2, 2, 3, 4, 4, 3, 4, 3, 3, 4, 3, 4, 3, 3, 3, 5, 2, 0, 5, 5, 5, 6, 3, 5, 6, 3, 5, 5, 3, 6, 5, 2, 3, 7, 4, 0, 4, 8, 2, 6, 4, 7, 4, 0, 5, 5, 3, 3, 5, 5, 5, 3, 4, 4, 4, 3, 2, 6, 3, 3, 6, 2, 8, 3, 3, 4, 2, 3, 3, 8, 3, 6, 3, 5, 3, 2, 7, 0, 6, 5, 4, 6, 3, 5, 0, 5, 0, 6, 5, 0, 5, 4, 2, 2, 6, 0, 10, 5, 4, 6, 3, 3, 4, 4, 3, 4, 3, 2, 0, 8, 2, 7, 1, 1, 2, 2, 2, 2, 1, 9, 0, 3, 3, 4, 3, 4, 2, 5, 8, 0, 3, 6, 4, 3, 4, 4, 3, 3, 5, 0, 3, 8, 3, 5, 3, 3, 3, 8, 4, 3, 5, 0, 3, 0, 5, 5, 5, 3, 8, 2, 2, 3, 8, 3, 3, 3, 4, 5, 7, 3, 5, 5, 7, 0, 3, 7, 4, 6, 0, 7, 4, 8, 4, 6, 0, 4, 5, 5, 4, 4, 5, 6, 5, 3, 6, 7, 5, 3, 7, 7, 5, 7, 4, 4, 8, 2, 9, 0, 3, 5, 4, 3, 2, 3, 4, 4, 2, 4, 3, 3, 4, 0, 4, 3, 2, 5, 4, 3, 5, 5, 3, 6, 6, 0, 7, 7, 9, 5, 10, 0, 5, 5, 3, 5, 4, 7, 3, 3, 5, 4, 6, 3, 0, 4, 3, 5, 2, 0, 4, 4, 3, 5, 2, 3, 4, 3, 5, 2, 0, 3, 4, 4, 4, 5, 6, 3, 2, 3, 0, 7, 4, 5, 5, 4, 3, 6, 0, 3, 2, 8, 5, 4, 5, 3, 8, 0, 4, 4, 4, 4, 3, 3, 2, 4, 3, 2, 6, 2, 6, 5, 3, 3, 2, 2, 5, 7, 4, 4, 0, 2, 2, 5, 7, 3, 4, 0, 5, 5, 2, 5, 2, 6, 5, 5, 5, 5, 3, 4, 3, 4, 3, 2, 2, 8, 2, 3, 3, 3, 8, 4, 3, 3, 2, 3, 3, 2, 6, 0, 6, 5, 4, 6, 5, 6, 0, 2, 8, 2, 3, 3, 3, 8, 4, 2, 2, 3, 0, 7, 2, 4, 5, 5, 3, 3, 5, 0, 3, 6, 3, 4, 3, 3, 5, 3, 0, 3, 4, 4, 3, 2, 5, 0, 5, 3, 2, 5, 4, 5, 7, 5, 3, 5, 6, 5, 2, 3, 5, 5, 3, 8, 3, 5, 5, 8, 5, 3, 3, 3, 2, 4, 2, 3, 3, 3, 4, 6, 5, 6, 3, 6, 0, 5, 3, 5, 5, 5, 8, 1, 0, 5, 4, 3, 3, 5, 7, 3, 2, 3, 2, 2, 3, 3, 4, 2, 8, 4, 3, 4, 5, 3, 3, 3, 8, 3, 3, 7, 3, 2, 5, 5, 0, 3, 4, 4, 3, 2, 0, 5, 2, 3, 2, 0, 3, 2, 2, 3, 8, 6, 4, 4, 2, 5, 4, 0, 4, 3, 6, 5, 5, 5, 4, 6, 0, 5, 8, 3, 3, 2, 4, 3, 3, 8, 3, 3, 6, 5, 4, 8, 2, 2, 3, 8, 3, 2, 3, 4, 3, 3, 5, 0, 7, 4, 5, 0, 5, 2, 5, 5, 5, 5, 0, 5, 3, 5, 5, 5, 5, 0, 2, 5, 6, 3, 5, 5, 3, 6, 5, 5, 0, 7, 3, 2, 7, 4, 2, 5, 5, 5, 0, 5, 6, 7, 5, 0, 7, 3, 2, 7, 4, 2, 5, 5, 5, 0, 5, 5, 7, 5, 0, 7, 3, 2, 7, 4, 2, 5, 5, 5, 0, 5, 6, 7, 5, 0, 5, 5, 10, 3, 3, 2, 3, 3, 4, 4, 3, 3, 4, 3, 2, 5, 0, 5, 7, 5, 5, 0, 3, 8, 3, 3, 3, 5, 0, 7, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 0, 5, 5, 5, 5, 0, 5, 5, 5, 5, 0, 5, 5, 5, 0, 5, 5, 0, 3, 6, 4, 3, 4, 3, 3, 3, 5, 0, 3, 3, 4, 3, 4, 3, 5, 0, 5, 5, 6, 3, 5, 6, 3, 5, 5, 3, 6, 4, 2, 3, 7, 7, 3, 0, 3, 8, 2, 6, 4, 7, 7, 3, 0, 5, 5, 3, 3, 3, 5, 5, 5, 4, 3, 3, 6, 2, 2, 3, 2, 3, 3, 3, 3, 3, 8, 4, 3, 3, 2, 3, 4, 3, 3, 3, 5, 0, 3, 5, 0, 2, 2, 4, 3, 3, 3, 3, 8, 4, 3, 5, 0, 5, 5, 4, 0, 3, 3, 5, 2, 4, 3, 4, 5, 5, 5, 5, 2, 5, 2, 3, 5, 2, 2, 3, 3, 3, 3, 5, 5, 4, 8, 4, 3, 4, 6, 5, 8, 4, 6, 0, 7, 4, 3, 5, 0, 5, 3, 3, 4, 5, 6, 3, 5, 5, 5, 3, 3, 3, 2, 3, 4, 5, 3, 4, 3, 8, 4, 5, 3, 3, 3, 2, 8, 4, 4, 2, 5, 2, 0, 5, 3, 3, 4, 4, 2, 0, 5, 2, 4, 2, 0, 3, 3, 3, 4, 8, 6, 5, 4, 4, 2, 4, 3, 0, 4, 4, 6, 3, 6, 0, 3, 3, 2, 4, 3, 3, 8, 3, 3, 2, 5, 3, 5, 7, 4, 3, 6, 5, 3, 2, 3, 8, 3, 2, 3, 4, 3, 3, 3, 5, 0, 5, 7, 3, 5, 0, 4, 3, 5, 4, 0, 3, 5, 0, 4, 6, 4, 4, 5, 1, 0, 2, 6, 3, 7, 4, 2, 3, 5, 0, 3, 4, 4, 3, 2, 5, 0, 5, 5, 0, 5, 7, 3, 5, 5, 2, 5, 1]

theorem szs_length : szs.length = 1555 := by decide

theorem refineSgProg_length : refineSgProg.length = 1555 := by decide +kernel

/-- The trap at 509 has the size of the `jg` it stands for (piece 60's directive 508). -/
theorem sg_trap : refineSgProg[509]? = some (trap 6) ∧ szs[509]? = some 6 ∧
    chunk060_expected[508]? =
      some (.instr (.regular .W64 .W64 (.jcc .g "L40dd80")), 6) := by decide +kernel

/-- `refineSgProg` with its sizes. -/
def sgD : List (Directive × Nat) := refineSgProg.zip szs

theorem sgD_fst : sgD.map Prod.fst = refineSgProg :=
  List.map_fst_zip (by rw [refineSgProg_length, szs_length]; exact Nat.le_refl _)

theorem sgD_snd : sgD.map Prod.snd = szs :=
  List.map_snd_zip (by rw [refineSgProg_length, szs_length]; exact Nat.le_refl _)

theorem sgD_ok : sgD.all SizeOk = true := by decide +kernel

theorem sgD_sz : (sgD.map Prod.snd).sum < 2 ^ 64 := by rw [sgD_snd]; decide

theorem sgD_nd : (Kraken.Program.labels (sgD.map Prod.fst)).Nodup := by decide +kernel

/-- `sgD` is a shadow of piece 60: the same directives with the same sizes, but for the trap
(where piece 60 has the retargeted `jg`) and the labels (`L40b198` gone, `L40b25b` new). -/
theorem sg_walk : shadowWalk sgD chunk060_expected = true := by decide +kernel

/-- Every label `sgD` uses (outside the trap) is at the same offset in piece 60. -/
theorem sg_labels : labelsAgree sgD chunk060_expected = true := by decide +kernel

/-- `refineSgProg` at `0x40aa40` with its own sizes. -/
@[instance_reducible]
noncomputable def sgWF : WellFormedLayout (sgD.map Prod.fst) :=
  sizedWF 0x40aa40 sgD sgD_ok sgD_sz sgD_nd

/-- `sgWF` as a layout of `refineSgProg`. -/
@[instance_reducible]
noncomputable def sgLayout : WellFormedLayout refineSgProg := sgD_fst ▸ sgWF

theorem sgWF_exe : (letI := sgWF; (sgD.map Prod.fst).toExecutable) = placedExe 0x40aa40 sgD :=
  sizedWF_apply 0x40aa40 sgD sgD_ok sgD_sz sgD_nd

/-- `refineSgProg`'s directive addresses (its own sized layout at `0x40aa40`). -/
abbrev sgA (k : Nat) : Int64 := (placedExe 0x40aa40 sgD).addrOf k

theorem sgA_eq (k : Nat) : sgA k = 0x40aa40 + Int64.ofNat ((szs.take k).sum) := by
  rw [sgA, placedExe_addrOf, List.map_take, sgD_snd]

/-- Prove an equation between addresses of `refine_sg` (`sgA k` with literal `k`) and literals. -/
macro "sgaval" : tactic => `(tactic| (simp only [sgA_eq]; decide))

/-- Piece 60, placed by the whole program, is `chunk060_expected` at `0x40aa40`. -/
theorem sg_placed :
    (sparse_chunkWF 60 (by decide)).toLayout.apply sparseProgs[60] =
      placedExe 0x40aa40 chunk060_expected :=
  chunk060_exe.trans (placed_eq_sized 0x40aa40 chunk060_expected chunk060_sizeOk).symm

/-- **Shadow transfer**: a run of `refineSgProg` at its own addresses is a run of `sparseProg`. -/
theorem sg_shadow {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 (placedExe 0x40aa40 sgD)) post init) :
    Eventually (step1 sparseProg.toExecutable) post init :=
  eventually_chunk_shadow sparseProgs sparseLayoutCat 60 (by decide) 0x40aa40 sgD
    chunk060_expected sg_placed sgD_ok sgD_sz sgD_nd sg_walk sg_labels h

end Track4.Sp.Fn.RefineSg
