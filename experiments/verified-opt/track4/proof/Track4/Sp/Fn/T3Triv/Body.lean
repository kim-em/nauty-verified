import Track4.Sp.Fn.T3Triv.Glue
import Track4.Sp.Fn.T3Triv.GlueGcc

/-!
# TPMC's trivial pass in the process, from the whole-program facts `TPGlue`

`seg_trivial_tp_of`: `SegTrivialTP SortintsSpec tpA` from `TPGlue` and gcc's cell loop
(`CellLoopOk`). From `PassIn` at 22: `RESETMARKS1` and the `jg` at 26 (taken: gcc's 1180,
`triv1180`); `RESETMARKS2` and the `jg` at 31 (taken: gcc's 1165, `triv1165`); else `tail_run`
from 32 to 683 / 686 / `t3s_sortints` (`seg_sort3`, back at 276, `ret_run` to 683). The result's
scratch is `W = V.w3` (the pass input's `HITS`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg
open Track4.Dense (placedExe)

theorem tpA_call : tpA 276 + -2247 = Int64.ofInt Track4.Sp.Fn.SortStmt.t3sSortintsA := by
  decide +kernel

theorem tpA_22 : tpA 22 = 0x40deda := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem seg_trivial_tp_of (G : TPGlue) (hCL : CellLoopOk) : SegTrivialTP SortintsSpec tpA := by
  intro hSI t P st split V s os Q hF hP hle
  intro r hPE hBI
  have hPF : PF t P st split := ⟨hF, hP.sti, hP.lt, hP.start, hle⟩
  -- from gcc's 781 state at 32: the tail, `sortints`, the return
  have kT : ∀ V1 s1, T781 t P st split V1 s1 → BitVec.ofInt 64 (V1.fr .s40) = P.p2 →
      RomInv sparseImage.romMem sparseBit 512 s1 →
      Eventually (Proc.step sparseImage) Q ⟨⟨s1, tpA 32⟩, os, none⟩ := by
    intro V1 s1 hT hs40 hrom1
    refine pro_lift (tail_run G V.w3 hPF hT hs40) hrom1 ?_
    rintro ⟨d, pc⟩ (⟨hpc, V', hE⟩ | ⟨hpc, V', hB⟩ | ⟨hpc, -, V', hK⟩) hrom2
    · obtain rfl : pc = _ := hpc
      exact hPE V' d hE
    · obtain rfl : pc = _ := hpc
      exact hBI V' d hB
    · obtain rfl : pc = _ := hpc
      rw [tpA_call]
      refine seg_sort3 hSI t P st split V' (tpA 276) d os Q hF hK hrom2 fun V3 s3 hR => ?_
      refine pro_lift (ret_run G V.w3 hPF hR) hR.at_.mach.rom ?_
      rintro ⟨d', pc'⟩ ⟨hpc', V4, hE⟩ -
      obtain rfl : pc' = _ := hpc'
      exact hPE V4 d' hE
  -- the two stamps and their `jg`s, in the whole program
  have hrun : Eventually (step1 sparseProg.toExecutable) (fun m =>
      (m.pc = sA 1180 ∧ TrOv1 t P st split V m.data) ∨
      (m.pc = sA 1165 ∧ TrOv2 t P st split { V with st1 := V.st1 + 1 } m.data) ∨
      (m.pc = tpA 32 ∧ T781 t P st split
        { ({ V with st1 := V.st1 + 1 } : BV) with st2 := V.st2 + 1 } m.data))
      ⟨s, tpA 22⟩ := by
    refine G.j26 (R := J1 t P st split V)
      (tp_run G (fun A m => m.pc = A 26 ∧ J1 t P st split V m.data) 22 s
        fun {_} => seg_stamp1 t P st split V s hP) ?_ ?_
    · intro d hJ hg
      rcases hJ with ⟨-, -, hO⟩ | ⟨-, hng, -⟩
      · exact .done _ (Or.inl ⟨rfl, hO⟩)
      · rw [hng] at hg; exact absurd hg (by decide)
    · intro d hJ hng
      rcases hJ with ⟨-, hg, -⟩ | ⟨-, -, hA⟩
      · rw [hng] at hg; exact absurd hg (by decide)
      refine G.j31 (R := J2 t P st split { V with st1 := V.st1 + 1 })
        (tp_run G (fun A m => m.pc = A 31 ∧ J2 t P st split { V with st1 := V.st1 + 1 } m.data)
          27 d fun {_} => seg_stamp2 t P st split _ d hA) ?_ ?_
      · intro d' hJ hg
        rcases hJ with ⟨-, -, hO⟩ | ⟨-, hng', -⟩
        · exact .done _ (Or.inr (Or.inl ⟨rfl, hO⟩))
        · rw [hng'] at hg; exact absurd hg (by decide)
      · intro d' hJ hng'
        rcases hJ with ⟨-, hg, -⟩ | ⟨-, -, hT⟩
        · rw [hng'] at hg; exact absurd hg (by decide)
        exact .done _ (Or.inr (Or.inr ⟨rfl, hT⟩))
  refine pro_lift hrun hP.at_.mach.rom ?_
  rintro ⟨d, pc⟩ (⟨hpc, hO⟩ | ⟨hpc, hO⟩ | ⟨hpc, hT⟩) hrom
  · obtain rfl : pc = _ := hpc
    exact triv1180 hCL hSI V.w3 hF hP.sti hP.lt hP.start hle hPE hBI _ _ hO hrom
  · obtain rfl : pc = _ := hpc
    exact triv1165 hCL hSI V.w3 hF hP.sti hP.lt hP.start hle hPE hBI _ _ hO hrom
  · obtain rfl : pc = _ := hpc
    exact kT _ _ hT hP.s40 hrom

end Track4.Sp.Fn.T3Triv
