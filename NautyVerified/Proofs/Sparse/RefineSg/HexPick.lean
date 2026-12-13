import NautyVerified.Proofs.Sparse.RefineSg.HexCommon
import NautyVerified.Proofs.Sparse.RefineSg.HexSelect

/-!
# Taking the splitter off the queue

`pick_rep`: the start of the model's `step` (the splitter choice, the queue removal, `DELELEMENT`
and the `MASH` of the splitter) is the start of HexGraphIso's `selected` at `position`.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt)

variable {n : Nat}

/-- The splitter choice of `step`: `(isplit, triv, s)`. -/
def pickC (P : Par) (s : St) : Nat × Bool × St :=
  match firstTrivial P s with
  | some i => ((s.act i).toNat, true, { s with act := upd s.act i (s.act (s.nactive - 1)), nactive := s.nactive - 1 })
  | none =>
    let isplit := (s.act (s.nactive - 1)).toNat
    (isplit, decide (s.ptn isplit ≤ P.level), { s with nactive := s.nactive - 1 })

/-- HexGraphIso's state in `selected` before the pass, at position `pos`. -/
def removed (pos : Nat) (b : RefineSt n) : RefineSt n :=
  ({ b with queue := (b.queue.set! pos b.queue[b.queue.size - 1]!).pop, active := b.active.erase b.queue[pos]! } : RefineSt n).hash b.queue[pos]!

theorem getElem!_pop (a : Array Nat) {j : Nat} (h : j < a.size - 1) : a.pop[j]! = a[j]! := by
  rw [getElem!_pos a.pop j (by simp; omega), getElem!_pos a j (by omega)]
  simp [Array.getElem_pop]

/-- The removal's C state, without the set and code updates. -/
theorem pick_rep {P : Par} {s : St} {level : Nat} {b : RefineSt n} (hc : Corr P s b)
    (hq : ∀ i < b.queue.size, b.queue[i]! < n) (hl : P.level = (level : Int)) (hne : 0 < b.queue.size)
    {pos : Nat} (hpos0 : RefineSt.position level b = pos) :
    (pickC P s).1 = b.queue[pos]! ∧ (pickC P s).2.1 = decide (b.ptn[b.queue[pos]!]! ≤ level) ∧
      (∃ A, (pickC P s).2.2 = { s with act := A, nactive := s.nactive - 1 }) ∧
      Corr P { (pickC P s).2.2 with active := delElt (pickC P s).2.2.active b.queue[pos]!, longcode := mash (pickC P s).2.2.longcode b.queue[pos]! }
        (removed pos b) := by
  have hpos := firstTrivial_position hc hq hl
  rw [hpos0] at hpos
  have hsz := hc.nactive
  have hlast : b.queue.size - 1 < b.queue.size := by omega
  -- the queue of `removed`
  have hqs : (removed pos b).queue.size = b.queue.size - 1 := by simp [removed, RefineSt.hash]
  have hplt : pos < b.queue.size := hpos0 ▸ RefineSt.position_lt level b hne
  have hqj : ∀ j < b.queue.size - 1, (removed pos b).queue[j]! =
      if j = pos then b.queue[b.queue.size - 1]! else b.queue[j]! := by
    intro j hj
    simp only [removed, RefineSt.hash]
    rw [getElem!_pop _ (by simpa using hj)]
    by_cases e : j = pos
    · subst e; rw [if_pos rfl, getElem!_set!_eq _ _ hplt]
    · rw [if_neg e, getElem!_set!_ne _ _ e]
  have hbase : ∀ (A : Nat → Int), (∀ j < b.queue.size - 1, A j = ((removed pos b).queue[j]! : Int)) →
      Corr P { ({ s with act := A, nactive := s.nactive - 1 } : St) with active := delElt s.active b.queue[pos]!, longcode := mash s.longcode b.queue[pos]! } (removed pos b) := by
    intro A hA
    refine ⟨hc.lab, hc.ptn, setRep_delElt hc.active _, ?_, ?_, hc.numcells, ?_⟩
    · simp only; rw [hqs, hsz]
    · intro j hj; rw [hqs] at hj; exact hA j hj
    · simp only [removed, RefineSt.hash]; rw [hc.longcode, mash_nat]
  cases hft : firstTrivial P s with
  | some i =>
    rw [hft] at hpos
    simp only [Option.getD_some] at hpos
    have hfind := hft
    unfold firstTrivial at hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [List.mem_range] at hmem
    have hi : i < b.queue.size := by omega
    have hact : (s.act i).toNat = b.queue[i]! := by rw [hc.queue i hi, Int.toNat_natCast]
    have hpt : s.ptn (s.act i).toNat = (b.ptn[b.queue[i]!]! : Int) := by rw [hact]; exact hc.ptn _ (hq i hi)
    simp only [decide_eq_true_eq] at hpred
    rw [hpt, hl] at hpred
    simp only [pickC, hft]
    subst hpos
    refine ⟨hact, ?_, ⟨_, rfl⟩, ?_⟩
    · exact (decide_eq_true (by omega)).symm
    ·
      apply hbase
      intro j hj
      show upd s.act i (s.act (s.nactive - 1)) j = _
      rw [hqj j hj, upd_apply]
      by_cases e : j = i
      · rw [if_pos e, if_pos e, hsz]; exact hc.queue _ hlast
      · rw [if_neg e, if_neg e]; exact hc.queue j (by omega)
  | none =>
    rw [hft] at hpos
    simp only [Option.getD_none] at hpos
    rw [hsz] at hpos
    have hact : (s.act (s.nactive - 1)).toNat = b.queue[b.queue.size - 1]! := by
      rw [hsz, hc.queue _ hlast, Int.toNat_natCast]
    simp only [pickC, hft]
    subst hpos
    rw [hact]
    refine ⟨rfl, ?_, ⟨_, rfl⟩, ?_⟩
    · rw [hc.ptn _ (hq _ hlast), hl]; simp
    · apply hbase
      intro j hj
      rw [hqj j hj, if_neg (by omega)]
      exact hc.queue j (by omega)

/-- After `resetMarks`, no entry below `sz` carries the new mark. -/
theorem resetMarks_fresh (sz : Nat) (vm : Nat → Int) (mv : Int) (hmv : 1 ≤ mv ∧ mv ≤ 32000)
    (hb : ∀ i < sz, 0 ≤ vm i ∧ vm i ≤ mv) :
    1 ≤ (resetMarks sz vm mv).2 ∧ (resetMarks sz vm mv).2 ≤ 32000 ∧
      ∀ i < sz, 0 ≤ (resetMarks sz vm mv).1 i ∧ (resetMarks sz vm mv).1 i < (resetMarks sz vm mv).2 := by
  unfold resetMarks
  split
  · refine ⟨by simp, by simp, fun i hi => ?_⟩
    simp only [if_pos hi]; omega
  · refine ⟨by omega, by omega, fun i hi => ?_⟩
    have := hb i hi; simp only; omega

end NautyVerified.Sparse.RefineSg
