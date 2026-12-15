import Track4.Sp.Fn.RefineSg.MainPure
import Track4.Sp.Fn.RefineSg.Pro0
import Track4.Sp.Fn.RefineSg.IfaceAt

/-!
# `refine_sg`'s assembly: the main loop in the process

`rm_loop`: from the head (335) with a state `st` from which HexGraphIso's main loop with `F` more
turns reaches a state `Same` as `fin` (Clight `MainLoop.LoopInv`), by induction on `F`. Each turn
is `SegPickAt e`, then the trivial (at `e`; gcc: 770) or nontrivial (443) pass on the scratch the C finds, then
`SegBottom` (`rm_after`) back to the head or to the finish. `rm_turn_t`/`rm_turn_n` relate the
pass back to HexGraphIso's `selected`, `loop_same` carries `Same` through the remaining turns.
`fin` is saturated (`entry_saturated`), so with no turn left the loop stops by its own test.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitSingleton splitNontrivial)
open NautyVerified.Spec.SortC (iterF)
open NautyVerified.Proofs.Sparse.Refine (Same loopStep loop_same)

/-- The loop's continuation at the finish (692): any state `Same` as `fin`. -/
def FinK (t : MachineData) (P : RP) (fin : RefineSt P.n) (os : OS) (Q : Proc → Prop) : Prop :=
  ∀ (st : RefineSt P.n) (V : BV) (s : MachineData), Same fin st → FinEntry t P st V s →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 692⟩, os, none⟩

/-- The loop invariant's continuation at the head (335) with `F` turns left. -/
def HeadK (t : MachineData) (P : RP) (fin : RefineSt P.n) (os : OS) (Q : Proc → Prop) (F : Nat) :
    Prop :=
  ∀ (st : RefineSt P.n) (V : BV) (s : MachineData),
    Same fin (iterF (loopStep P.g P.level) F st) → Head t P st V s →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 335⟩, os, none⟩

theorem rm_isEmpty_false {a : Array Nat} (h : 0 < a.size) : a.isEmpty = false := by
  unfold Array.isEmpty; exact decide_eq_false (by omega)

theorem rm_size_of_isEmpty {a : Array Nat} (h : a.isEmpty = true) : a.size = 0 := by
  unfold Array.isEmpty at h; simpa using h

theorem rm_go {n : Nat} {st : RefineSt n} (hq : 0 < st.queue.size) (hlt : st.numcells < n) :
    (st.queue.isEmpty || decide (st.numcells ≥ n)) = false := by
  rw [rm_isEmpty_false hq, Bool.false_or]; exact decide_eq_false (by omega)

theorem rm_same_stop {P : RP} {fin st : RefineSt P.n} {F : Nat}
    (h : Same fin (iterF (loopStep P.g P.level) F st))
    (hs : (st.queue.isEmpty || decide (st.numcells ≥ P.n)) = true) : Same fin st := by
  rwa [rm_iterF_stop hs] at h

/-- **After a pass**: the bottom test (683 or 686), then the head (`ih`) or the finish. -/
theorem rm_after (hB : SegBottom) {t : MachineData} {P : RP} {fin : RefineSt P.n} {os : OS}
    {Q : Proc → Prop} (hF : Fixed t P) (kF : FinK t P fin os Q) {F : Nat}
    (ih : HeadK t P fin os Q F) {r : RefineSt P.n} {V : BV} {s : MachineData} {k : Nat}
    (hin : k = 683 ∧ PassEnd t P r V s ∨ k = 686 ∧ BotIn t P r V s) (hsti : StI P r)
    (hsame : Same fin (iterF (loopStep P.g P.level) F r)) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA k⟩, os, none⟩ := by
  have hrom : RomInv sparseImage.romMem sparseBit 512 s := by
    rcases hin with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.at_.mach.rom
    · exact h.at_.mach.rom
  refine pro_lift (hB t P r V s k hF hin hsti) hrom ?_
  rintro ⟨s', pc⟩ (⟨hpc, hq, V', hH⟩ | ⟨hpc, hq, V', hE⟩) _
  · simp only at hpc; subst hpc; exact ih r V' s' hsame hH
  · simp only at hpc; subst hpc
    exact kF r V' s' (rm_same_stop hsame (by simp [Array.isEmpty, hq])) hE

/-- **The main loop** from its head, by induction on the turns left. -/
theorem rm_loop {SI SD : Prop} {e : Int64} (hPick : SegPickAt e) (hB : SegBottom)
    (hT : SegTrivialAt SI e)
    (hN : SegNontrivial SI SD) (hsi : SI) (hsd : SD) {t : MachineData} {P : RP}
    {fin : RefineSt P.n} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hsat : fin.queue.isEmpty = true ∨ P.n ≤ fin.numcells) (kF : FinK t P fin os Q) :
    ∀ F, HeadK t P fin os Q F := by
  intro F
  induction F with
  | zero =>
    intro st V s hsame hH
    have hs : Same fin st := hsame
    refine pro_lift (hPick t P st V s hF hH) hH.at_.mach.rom ?_
    rintro ⟨d, pc⟩ (⟨hpc, hge, V', hE⟩ | ⟨hlt, V', hpass, _⟩) _
    · simp only at hpc; subst hpc; exact kF st V' d hs hE
    · exfalso
      have hq := hH.ne
      rw [← hs.queue] at hq
      rw [← hs.numcells] at hlt
      rcases hsat with h | h
      · have := rm_size_of_isEmpty h; omega
      · omega
  | succ F ih =>
    intro st V s hsame hH
    have hsti := hH.sti
    refine pro_lift (hPick t P st V s hF hH) hH.at_.mach.rom ?_
    rintro ⟨d, pc⟩ (⟨hpc, hge, V', hE⟩ | ⟨hlt, V', hpass, ⟨hpc, hptn⟩ | ⟨hpc, hptn, hr9⟩⟩) _
    · simp only at hpc; subst hpc
      exact kF st V' d (rm_same_stop hsame (by simp [hge])) hE
    · simp only at hpc; subst hpc
      have hgo := rm_go hH.ne hlt
      rw [rm_iterF_go F hgo] at hsame
      obtain ⟨hsti', hsame'⟩ := rm_turn_t hsti hH.ne V'.w3 hptn
      have hS : Same fin (iterF (loopStep P.g P.level) F (trivR P st V'.w3)) :=
        hsame.trans (loop_same P.G P.level F _ _
          (hsti.valid.selected P.G P.level _ st (RefineSt.position_lt P.level st hH.ne))
          hsti'.valid hsame').2.2
      exact hT hsi t P _ _ V' d os Q hF hpass hptn
        (fun V2 s2 hE => rm_after hB hF kF ih (Or.inl ⟨rfl, hE⟩) hsti' hS)
        (fun V2 s2 hE => rm_after hB hF kF ih (Or.inr ⟨rfl, hE⟩) hsti' hS)
    · simp only at hpc; subst hpc
      have hgo := rm_go hH.ne hlt
      rw [rm_iterF_go F hgo] at hsame
      obtain ⟨hsti', hsame'⟩ := rm_turn_n hsti hH.ne V'.w3 hptn
      have hS : Same fin (iterF (loopStep P.g P.level) F (ntR P st V'.w3)) :=
        hsame.trans (loop_same P.G P.level F _ _
          (hsti.valid.selected P.G P.level _ st (RefineSt.position_lt P.level st hH.ne))
          hsti'.valid hsame').2.2
      exact hN hsi hsd t P _ _ V' d os Q hF hpass hptn hr9
        (fun V2 s2 hE => rm_after hB hF kF ih (Or.inl ⟨rfl, hE⟩) hsti' hS)
        (fun V2 s2 hE => rm_after hB hF kF ih (Or.inr ⟨rfl, hE⟩) hsti' hS)

end Track4.Sp.Fn.RefineSg
