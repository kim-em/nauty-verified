import Track4.Sp.Fn.T3Triv.BSetup
import Track4.Sp.Fn.T3Triv.BPart
import Track4.Sp.Fn.T3Triv.BNext

/-!
# TPMC half B: the cell loop composed (280 -> 395)

`seg_cells_of`: `SegSplit → SegCells` (the set-up, then per cell the partition, the split and
the bottom, by induction on the cells left).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

theorem bc_loop (hsp : SegSplit) [WellFormedLayout tpProg] (t : MachineData) (P : RP)
    (st : RefineSt P.n) (split : Nat) (W : Nat → Int) (hPF : PF t P st split) (d : Nat) :
    ∀ (q : Nat) (V : BV) (s : MachineData), q + d = (tlL P st split).size →
      TPH t P st split W q V s →
      Eventually (step1 tpProg.toExecutable) (fun m =>
        m.pc = tA 395 ∧
          ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data)
        ⟨s, tA 286⟩ := by
  induction d with
  | zero => intro q V s hd hH; exact absurd hH.hq (by omega)
  | succ d ih =>
    intro q V s hd hH
    refine eventually_trans _ _ _ _ (seg_partition t P st split V W q s hPF hH) ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, V1, hD⟩
    simp only at hpc1; subst hpc1
    refine eventually_trans _ _ _ _ (hsp t P st split V1 W q s1 hPF hD) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, V2, hN⟩
    simp only at hpc2; subst hpc2
    refine eventually_trans _ _ _ _ (seg_cell_next t P st split V2 W (q + 1) s2 hPF hN) ?_
    rintro ⟨s3, pc3⟩ (⟨hpc3, V3, hH3⟩ | ⟨hpc3, -, V3, hE⟩)
    · simp only at hpc3; subst hpc3
      exact ih (q + 1) V3 s3 (by omega) hH3
    · exact .done _ ⟨hpc3, V3, hE⟩

/-- **Half B composed**, given the split segment. -/
theorem seg_cells_of (hsp : SegSplit) : SegCells := by
  intro _ t P st split V W s hPF hT
  refine eventually_trans _ _ _ _ (seg_cell_setup t P st split V W s hPF hT) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, V1, hH⟩
  simp only at hpc1; subst hpc1
  exact bc_loop hsp t P st split W hPF (tlL P st split).size 0 V1 s1 (by omega) hH

end Track4.Sp.Fn.T3Triv
