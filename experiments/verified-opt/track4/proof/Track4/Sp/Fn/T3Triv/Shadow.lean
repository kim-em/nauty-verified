import Track4.Sp.Fn.T3Triv.Layout
import Track4.Sp.Fn.T3Triv.WLabels

/-!
# TPMC: `tpProg` in the whole sparse program

`tpSized` (`tpProg` with its ELF sizes) is a shadow of pieces 082-084 (`tpPieces`, traps at
26 / 31 / 213 / 216): `tp_shadowWalk`, `tp_labelsAgree` (kernel-checked). `tp_shadow` moves a run
of `tpSized` placed at `0x40de80` to `sparseProg` (`tp_window_shadow`); `tpLayout_exe` says that
is `tpProg` under `tpLayout`, and `tp_whole` composes the two. `tp_addrOf`: `tpLayout`'s
addresses are those of the placed `tpSized`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Track4.Dense
open Track4.Sparse

set_option maxRecDepth 100000

theorem tpSized_nd : (Kraken.Program.labels (tpSized.map Prod.fst)).Nodup := by
  rw [tpSized_fst]; exact tpProg_labels_nodup

theorem tpSized_sz : (tpSized.map Prod.snd).sum < 2 ^ 64 := by
  rw [tpSized_snd, tpSizes_sum]; decide

theorem tp_shadowWalk : shadowWalk tpSized tpPieces = true := by decide +kernel

theorem tp_labelsAgree : labelsAgree tpSized tpPieces = true := by decide +kernel

/-- `tpLayout`'s executable is `tpSized` placed at `0x40de80`. -/
theorem tpLayout_exe :
    (letI := tpLayout; tpProg.toExecutable) = placedExe 0x40de80 tpSized :=
  (placed_eq_sized' tpSized_fst tpSized_snd tpSized_sizeOk).symm

/-- `tpLayout`'s addresses. -/
theorem tp_addrOf (k : Nat) :
    (placedExe 0x40de80 tpSized).addrOf k = (letI := tpLayout; tA k) := by
  rw [← tpLayout_exe]

/-- **`tpProg` in the whole sparse program**: a run of `tpSized` placed at `0x40de80` is a run
of `sparseProg`. -/
theorem tp_shadow {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 (placedExe 0x40de80 tpSized)) post init) :
    Eventually (step1 sparseProg.toExecutable) post init :=
  tp_window_shadow tpSized tpSized_sizeOk tpSized_sz tpSized_nd tp_shadowWalk tp_labelsAgree h

/-- `tp_shadow` from a run of `tpProg` under `tpLayout`. -/
theorem tp_whole {post : MachineState → Prop} {init : MachineState}
    (h : letI := tpLayout; Eventually (step1 tpProg.toExecutable) post init) :
    Eventually (step1 sparseProg.toExecutable) post init :=
  tp_shadow (by rw [← tpLayout_exe]; exact h)

end Track4.Sp.Fn.T3Triv
