import Track4.Sp.Fn.RefineSg.NtLHd
import Track4.Sp.Fn.RefineSg.NtLPure
import Track4.Sp.Fn.RefineSg.NtLCell

/-!
# `refine_sg`'s nontrivial pass, the cell loop in the process (`SegNtCells`)

`nl_loop`: from the head (525) at turn `i` with `LInv`, by induction on `T.size - i`; each turn by
`NtCellSeg`, then `nl_674` back to the head or out to `PassEnd` (683). `segNtCells_of`: from
`NtMid` (519, `nl_519`, `linv_init`); the fold is `splitNontrivial` (`ntS_split`).
`segNtCells_of3` takes the three pieces (`cell_of`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (bcount)
open Hex.GraphIso.Nauty.Sparse (RefineSt splitCounts)

/-- **The cell loop** from its head (525) at turn `i`. -/
theorem nl_loop (hC : NtCellSeg) (hSI : SortindirectSpec) {t : MachineData} {P : RP} {os : OS}
    {Q : Proc → Prop} (hF : Fixed t P) {len : Nat} {ends : Array Nat} {s0 : RefineSt P.n}
    {T : Array Nat} (hb0 : s0.numcells + P.n ≤ 2 * P.n + bcount s0.ptn P.level P.n)
    (hT : T.size ≤ P.n)
    (kEnd : ∀ V' m', PassEnd t P (T.toList.foldl (fun t first => splitCounts P.level first false t)
        s0) V' m' → Eventually (Proc.step sparseImage) Q ⟨⟨m', sA 683⟩, os, none⟩) :
    ∀ (k i : Nat) (b : RefineSt P.n) (V : BV) (m : MachineData), T.size - i ≤ k →
      LInv P len ends s0 T i b → NlH t P T i b V m →
      Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 525⟩, os, none⟩ := by
  intro k
  induction k with
  | zero =>
    intro i b V m hk _ hH
    exact absurd hH.lt (by omega)
  | succ k ih =>
    intro i b V m hk hI hH
    have hiT := hH.lt
    refine hC hSI t P T i b V m os Q hF hH (linv_pre hI hiT) fun V1 m1 hE => ?_
    have hI1 := linv_next hI hiT hb0
    refine pro_lift (xfer (fun A m' => ∃ V',
        (m'.pc = A 525 ∧ i + 1 < T.size ∧ NlH t P T (i + 1) (splitCounts P.level T[i]! false b) V'
          m'.data) ∨
        (m'.pc = A 683 ∧ i + 1 = T.size ∧ PassEnd t P (splitCounts P.level T[i]! false b) V'
          m'.data)) 674 (by omega) m1
      fun {_} _ => nl_674 t P T i _ V1 m1 hF hE hiT hT) hE.cm.at_.mach.rom ?_
    rintro ⟨m2, pc2⟩ ⟨V2, ⟨hpc, -, hH2⟩ | ⟨hpc, he, hP2⟩⟩ _
    · obtain rfl : pc2 = _ := hpc
      exact ih (i + 1) _ V2 m2 (by omega) hI1 hH2
    · obtain rfl : pc2 = _ := hpc
      have e := linv_end (he ▸ hI1)
      exact kEnd V2 m2 (by rw [← e]; exact hP2)

/-- **`SegNtCells`** from one turn of the loop. -/
theorem segNtCells_of (hC : NtCellSeg) : SegNtCells SortindirectSpec := by
  intro hSI t P st split W V s os Q hF hM k
  have hI0 := linv_init (W := W) hM.sti.valid hM.lt hM.start hM.sti.budget
  have hT : (ntT P st W split).size ≤ P.n := by
    have := nl_len_le (n := P.n) _ hI0.fold.nodup fun a ha => by
      have := hI0.fold.cells a (by simpa using ha); omega
    simpa using this
  refine pro_lift (xfer (fun A m' => m'.pc = A 525 ∧
      ∃ V', NlH t P (ntT P st W split) 0 (ntS P st W split) V' m'.data) 519 (by omega) s
    fun {_} _ => nl_519 t P st split W V s hF hM hT) hM.at_.mach.rom ?_
  rintro ⟨m1, pc1⟩ ⟨hpc, V1, hH⟩ _
  obtain rfl : pc1 = _ := hpc
  refine nl_loop hC hSI hF (s0 := ntS P st W split) hM.sti.budget hT (fun V' m' hP => k V' m' ?_)
    _ 0 _ V1 m1 (Nat.le_refl _) hI0 hH
  rw [ntS_split]; exact hP

/-- **`SegNtCells`** from the three pieces of a turn. -/
theorem segNtCells_of3 (hR : NtRunSeg) (hI : NtInsSeg) (hT : NtTailSeg) :
    SegNtCells SortindirectSpec :=
  segNtCells_of (cell_of hR hI hT)

end Track4.Sp.Fn.RefineSg
