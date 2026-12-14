import Track4.Sp.Fn.RefineSg.TrivLH
import Track4.Sp.Fn.RefineSg.TrivLI
import Track4.Sp.Fn.RefineSg.TrivLR
import Track4.Sp.Fn.RefineSg.TrivZ

/-!
# `refine_sg`'s trivial pass: the touched-cell loop (830 -> 683)

`tl_cell`: one cell, 836 -> 836 (`TLH (q + 1)`) or 683 (`PassEnd`); `tl_loop`: the remaining
cells; `cellLoopOk : CellLoopOk`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (cellT)

section
variable [WellFormedLayout refineSgProg]

/-- **One touched cell** (836 -> 954 -> 836 / 683). -/
theorem tl_cell (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hF : Fixed t P) (hv : st.Valid P.level) (hsp : split < P.n) (q : Nat)
    (hq : q < (tlL P st split).size) (hLn : (tlL P st split).size ≤ P.n) (V : BV) (s : MachineData)
    (hH : TLH t P (tlL P st split) q (tlu P st split W q) V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 836 1555) ∧ q + 1 < (tlL P st split).size ∧
        ∃ V', TLH t P (tlL P st split) (q + 1) (tlu P st split W (q + 1)) V' m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf 683 ∧ q + 1 = (tlL P st split).size ∧
        ∃ V', PassEnd t P (tlu P st split W (q + 1)) V' m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 836⟩ := by
  have hn1 := hF.nm.nlt
  have hCF := tl_facts P st split W hv hsp hq
  have hqn : (cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q)).queue.size ≤ P.n := by
    rw [← tlu_succ P st split W hq]; exact tl_qle P st split W hv hsp (q + 1)
  rw [tlu_succ P st split W hq]
  have k954 : ∀ (s' : MachineData) (V' : BV), TLH t P (tlL P st split) q
      (cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q)) V' s' →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        (m.pc = refineSgProg.toExecutable.addrOf (min 836 1555) ∧ q + 1 < (tlL P st split).size ∧
          ∃ V', TLH t P (tlL P st split) (q + 1)
            (cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q)) V' m.data) ∨
        (m.pc = refineSgProg.toExecutable.addrOf 683 ∧ q + 1 = (tlL P st split).size ∧
          ∃ V', PassEnd t P (cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q)) V' m.data))
        ⟨s', refineSgProg.toExecutable.addrOf 954⟩ :=
    fun s' V' h => tl_954 t P _ q _ V' s' hF h (by omega)
  have k883 : ∀ (s' : MachineData) (V' : BV),
      TLR0 t P (tlL P st split) q (tlu P st split W q) (tlL P st split)[q]! V' s' →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        (m.pc = refineSgProg.toExecutable.addrOf (min 836 1555) ∧ q + 1 < (tlL P st split).size ∧
          ∃ V', TLH t P (tlL P st split) (q + 1)
            (cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q)) V' m.data) ∨
        (m.pc = refineSgProg.toExecutable.addrOf 683 ∧ q + 1 = (tlL P st split).size ∧
          ∃ V', PassEnd t P (cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q)) V' m.data))
        ⟨s', refineSgProg.toExecutable.addrOf 883⟩ := by
    intro s' V' h
    refine eventually_trans _ _ _ _ (tl_883 t P _ q _ _ V' s' hF hCF hqn h) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc, V2, hH2⟩
    simp only at hpc; subst hpc
    exact k954 s2 V2 hH2
  refine eventually_trans _ _ _ _ (tl_836 t P _ q _ V s hF hH hCF (by omega)) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc, V1, hP⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _ (tl_part t P _ q _ _ V1 s1 hF hCF hP) ?_
  rintro ⟨s2, pc2⟩ (⟨hpc, V2, hE⟩ | ⟨hpc, V2, hE⟩)
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (tl_875 t P _ q _ _ V2 s2 hF hCF hE) ?_
    rintro ⟨s3, pc3⟩ (⟨hpc, V3, hH3⟩ | ⟨hpc, V3, hR⟩)
    · simp only at hpc; subst hpc
      exact k954 s3 V3 hH3
    · subst hpc
      exact k883 s3 V3 hR
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (tl_973 t P _ q _ _ V2 s2 hF hCF hE) ?_
    rintro ⟨s3, pc3⟩ ⟨hpc, V3, hR⟩
    simp only at hpc; subst hpc
    exact k883 s3 V3 hR

/-- **The remaining cells** (836 -> 683). -/
theorem tl_loop (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hF : Fixed t P) (hv : st.Valid P.level) (hsp : split < P.n)
    (hLn : (tlL P st split).size ≤ P.n) (d : Nat) :
    ∀ (q : Nat) (V : BV) (s : MachineData), q + d + 1 = (tlL P st split).size →
      TLH t P (tlL P st split) q (tlu P st split W q) V s →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        m.pc = refineSgProg.toExecutable.addrOf (min 683 1555) ∧
          ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data)
        ⟨s, refineSgProg.toExecutable.addrOf 836⟩ := by
  induction d with
  | zero =>
    intro q V s hd hH
    refine eventually_trans _ _ _ _ (tl_cell t P st split W hF hv hsp q (by omega) hLn V s hH) ?_
    rintro ⟨s1, pc1⟩ (⟨-, hlt, -⟩ | ⟨hpc, he, V1, hE⟩)
    · exact absurd hlt (by omega)
    · rw [← tlu_full P st split W, ← he]
      exact .done _ ⟨hpc, V1, hE⟩
  | succ d ih =>
    intro q V s hd hH
    refine eventually_trans _ _ _ _ (tl_cell t P st split W hF hv hsp q (by omega) hLn V s hH) ?_
    rintro ⟨s1, pc1⟩ (⟨hpc, -, V1, hH1⟩ | ⟨-, he, -⟩)
    · simp only at hpc; subst hpc
      exact ih (q + 1) V1 s1 (by omega) hH1
    · exact absurd he (by omega)

end

/-- **The touched-cell loop** (830 -> 683). -/
theorem cellLoopOk : CellLoopOk := by
  intro t P st split W V s os Q hF hSti hsp _ _ hpos hT hrom hPE
  letI : WellFormedLayout refineSgProg := chunk060_eq ▸ Track4.Sparse.chunk060_WF
  have hv := hSti.valid
  have hLn : (tlL P st split).size ≤ P.n := by
    rw [tlL, sortCells_size]; exact hT.sp.size_le
  refine pro_lift (xfer (fun A m => m.pc = A 683 ∧
      ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data)
    830 (by omega) s fun {_} hAd => ?_) hrom ?_
  · refine eventually_trans _ _ _ _ (tl_830 t P st split W V s hAd hF hpos hT) ?_
    rintro ⟨s1, pc1⟩ ⟨hpc, V1, hH⟩
    simp only at hpc; subst hpc
    exact tl_loop t P st split W hF hv hsp hLn ((tlL P st split).size - 1) 0 V1 s1
      (by rw [tlL, sortCells_size]; omega) hH
  · rintro ⟨s2, pc2⟩ ⟨hpc, V2, hB⟩ _
    obtain rfl : pc2 = _ := hpc
    exact hPE V2 s2 hB

end Track4.Sp.Fn.RefineSg
