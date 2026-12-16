import Track4.Sp.Fn.T3NtCount4.Layout
import Track4.Sp.Fn.T3NtCount4.JmpRaw
import Track4.Sp.Fn.T3NtCount.Labels

/-!
# `t3s_ntc4`: the slice in the whole sparse program (n16 L0)

`nt_whole`: `nt_body_own` moved to `sparseProg`, with the statement of the iteration-6
`T3NtCount.nt_whole` (`OH q` at `0x40dd80` to `OX` at `0x40b25b`). Piece 080 at `0x40dd80` is
now a stub `jmp` (raw displacement 2043) to piece 086 (`t3s_ntc4`, `0x40e580`). The slice
`ntcProg` (placed at `0x40e580` with `ntcSizes`) is the shadow of `chunk086_expected` (closed,
its exit at index 242 a raw `jmp` with displacement -13861 to `0x40b25b`) with a trap at 242;
`eventually_chunk_shadow` moves its run to the whole program, `chunk_jmp_raw_back` steps the
exit `jmp`, and `chunk_jmp_raw` the stub.
-/

namespace Track4.Sp.Fn.T3NtCount4
open Kraken (Layout WellFormedLayout)
open Track4.Dense
open Track4.Sparse
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.T3NtCount (chunk080_placed')

set_option maxRecDepth 100000

/-- Piece 086 placed by the whole layout is `chunk086_expected` at `0x40e580`. -/
theorem chunk086_placed :
    (chunkWF sparseProgs sparseLayoutCat 86 (by decide)).toLayout.apply sparseProgs[86] =
      placedExe 0x40e580 Sparse.chunk086_expected :=
  (sparse_chunk_exe 86 (by decide) _ Sparse.chunk086_start).trans
    (placed_eq_sized 0x40e580 Sparse.chunk086_expected Sparse.chunk086_sizeOk).symm

theorem chunk086_placed' :
    (@Kraken.Program.toExecutable _ _ sparseProgs[86]
      (chunkWF sparseProgs sparseLayoutCat 86 (by decide)).toLayout) =
      placedExe 0x40e580 Sparse.chunk086_expected := chunk086_placed

theorem ntcSized_nd : (Kraken.Program.labels (ntcSized.map Prod.fst)).Nodup := by
  rw [ntcSized_fst]; exact ntcProg_labels_nodup

theorem ntcSized_sz : (ntcSized.map Prod.snd).sum < 2 ^ 64 := by
  rw [ntcSized_snd, ntcSizes_sum]; decide

theorem ntc_shadowWalk : shadowWalk ntcSized Sparse.chunk086_expected = true := by decide +kernel

theorem ntc_labelsAgree : labelsAgree ntcSized Sparse.chunk086_expected = true := by decide +kernel

/-- `ntcLayout`'s executable is `ntcSized` placed at `0x40e580`. -/
theorem ntcLayout_exe :
    (letI := ntcLayout; ntcProg.toExecutable) = placedExe 0x40e580 ntcSized :=
  (placed_eq_sized' ntcSized_fst ntcSized_snd ntcSized_sizeOk).symm

theorem p86_jmp : sparseProgs[86][242]? =
    some (.instr (.regular .W64 .W64 (.jmp (.rel (.int64 (-13861)))))) := by
  show Sparse.chunk086[242]? = _; decide +kernel

theorem p80_jmp : sparseProgs[80][1]? =
    some (.instr (.regular .W64 .W64 (.jmp (.rel (.int64 2043))))) := by
  show Sparse.chunk080[1]? = _; decide +kernel

/-- **`t3s_ntc4` in the whole sparse program**: from `OH q` at the stub `0x40dd80` (piece 080)
to `OX` at `0x40b25b`, after the exit `jmp`. -/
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
  rw [ntcLayout_exe] at hown
  have hrun : Eventually (step1 sparseProg.toExecutable) (fun m =>
      m.pc = 0x40e87b ∧ ∃ V', OX t P st split V0 V' m.data) ⟨s, 0x40e580⟩ :=
    eventually_chunk_shadow sparseProgs sparseLayoutCat 86 (by decide) 0x40e580 ntcSized
      Sparse.chunk086_expected chunk086_placed ntcSized_sizeOk ntcSized_sz ntcSized_nd ntc_shadowWalk
      ntc_labelsAgree hown
  have ha : (@Kraken.Program.toExecutable _ _ sparseProgs[86]
      (chunkWF sparseProgs sparseLayoutCat 86 (by decide)).toLayout).addrOf 242 = 0x40e87b := by
    rw [chunk086_placed']; decide +kernel
  have hb : (@Kraken.Program.toExecutable _ _ sparseProgs[86]
      (chunkWF sparseProgs sparseLayoutCat 86 (by decide)).toLayout).addrOf (242 + 1) +
      (-13861) = 0x40b25b := by
    rw [chunk086_placed']; decide +kernel
  have h1 : (@Kraken.Program.toExecutable _ _ sparseProgs[80]
      (chunkWF sparseProgs sparseLayoutCat 80 (by decide)).toLayout).addrOf 1 = 0x40dd80 := by
    rw [chunk080_placed']; decide +kernel
  have h2 : (@Kraken.Program.toExecutable _ _ sparseProgs[80]
      (chunkWF sparseProgs sparseLayoutCat 80 (by decide)).toLayout).addrOf (1 + 1) + 2043 =
      0x40e580 := by
    rw [chunk080_placed']; decide +kernel
  have hexit : Eventually (step1 sparseProg.toExecutable) (fun m =>
      m.pc = 0x40b25b ∧ ∃ V', OX t P st split V0 V' m.data) ⟨s, 0x40e580⟩ := by
    refine chunk_jmp_raw_back sparseProgs sparseLayoutCat 86 (by decide) p86_jmp hb
      (R := fun d => ∃ V', OX t P st split V0 V' d) ?_ ?_
    · rw [ha]; exact hrun
    · intro d hd
      exact .done _ ⟨rfl, hd⟩
  have hstub := chunk_jmp_raw sparseProgs sparseLayoutCat 80 (by decide) p80_jmp
    (h2 ▸ hexit)
  rw [h1] at hstub
  exact hstub

end Track4.Sp.Fn.T3NtCount4
