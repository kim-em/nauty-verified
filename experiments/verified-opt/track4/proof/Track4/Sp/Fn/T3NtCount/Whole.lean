import Track4.Sp.Fn.T3NtCount.Layout
import Track4.Sp.Fn.T3NtCount.Labels

/-!
# `t3s_ntcount`: the slice in the whole sparse program

`nt_whole`: `nt_body_own` moved to `sparseProg`. The slice `ntProg` (placed at `0x40dd80` with
`ntSizes`) is the shadow of piece 080 (`chunk080`, open: its exit `jmp L40b25b` at index 45
leaves the piece), with a trap at 45; `eventually_chunk_shadow` moves its run to the whole
program, and `chunk_jmp_back` steps the exit `jmp` to `L40b25b` (`0x40b25b`, piece 060's
index 509). The placements and labels are in `Labels.lean`.
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Track4.Dense
open Track4.Sparse
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

set_option maxRecDepth 100000

theorem ntSized_nd : (Kraken.Program.labels (ntSized.map Prod.fst)).Nodup := by
  rw [ntSized_fst]; exact ntProg_labels_nodup

theorem ntSized_sz : (ntSized.map Prod.snd).sum < 2 ^ 64 := by
  rw [ntSized_snd, ntSizes_sum]; decide

theorem nt_shadowWalk : shadowWalk ntSized chunk080_expected = true := by decide +kernel

theorem nt_labelsAgree : labelsAgree ntSized chunk080_expected = true := by decide +kernel

/-- `ntLayout`'s executable is `ntSized` placed at `0x40dd80`. -/
theorem ntLayout_exe :
    (letI := ntLayout; ntProg.toExecutable) = placedExe 0x40dd80 ntSized :=
  (placed_eq_sized' ntSized_fst ntSized_snd ntSized_sizeOk).symm

/-- **`t3s_ntcount` in the whole sparse program**: from `OH q` at piece 080's entry `0x40dd80`
to `OX` at `L40b25b` (`0x40b25b`), after the exit `jmp`. -/
theorem nt_whole (t : MachineData) (P : RP) (st : Hex.GraphIso.Nauty.Sparse.RefineSt P.n)
    (split : Nat) (V0 V : BV) (q : Nat) (s : MachineData)
    (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n)
    (hqe : q ≤ (withScrX st V0.w3).cellend[split]!)
    (hO : OH t P st split V0 V q s) (hci : CInv P.G (sX P st V0.w3) split q 0) :
    Eventually (step1 sparseProg.toExecutable) (fun m =>
      m.pc = 0x40b25b ∧ ∃ V', OX t P st split V0 V' m.data) ⟨s, 0x40dd80⟩ := by
  have hown := nt_body_own t P st split V0 V q s hF hv hcell hce hqe hO hci
  rw [ntLayout_exe] at hown
  have hrun : Eventually (step1 sparseProg.toExecutable) (fun m =>
      m.pc = 0x40de03 ∧ ∃ V', OX t P st split V0 V' m.data) ⟨s, 0x40dd80⟩ :=
    eventually_chunk_shadow sparseProgs sparseLayoutCat 80 (by decide) 0x40dd80 ntSized
      chunk080_expected chunk080_placed ntSized_sizeOk ntSized_sz ntSized_nd nt_shadowWalk
      nt_labelsAgree hown
  have ha : (@Kraken.Program.toExecutable _ _ sparseProgs[80]
      (chunkWF sparseProgs sparseLayoutCat 80 (by decide)).toLayout).addrOf 45 = 0x40de03 := by
    rw [chunk080_placed']; decide +kernel
  refine chunk_jmp_back sparseProgs sparseLayoutCat 80 (by decide) (k := 45) (aw := .W64)
    (ow := .W64) (lbl := "L40b25b") (by decide +kernel) sparse_label_L40b25b
    (R := fun d => ∃ V', OX t P st split V0 V' d) ?_ ?_
  · rw [ha]; exact hrun
  · intro d hd
    exact .done _ ⟨rfl, hd⟩

end Track4.Sp.Fn.T3NtCount
