import NautyVerified.Proofs.Sparse.RefineSg.Corr
import HexGraphIso.Nauty.Sparse.RefineSelect

/-!
# The splitter choice

The model's `firstTrivial` scan of the first ten queue entries picks HexGraphIso's
`RefineSt.position`: the first entry naming a singleton, else the last entry.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt)

theorem forIn_find (c : Nat → Bool) : ∀ (l : List Nat) (d : Nat),
    (forIn (m := Id) l d fun i r => if c i then pure (ForInStep.done i) else pure (ForInStep.yield r)) =
      (l.find? c).getD d
  | [], _ => rfl
  | i :: l, d => by
    rw [List.forIn_cons, List.find?_cons]
    cases c i
    · simp only [Bool.false_eq_true, ite_false]; exact forIn_find c l d
    · simp only [ite_true]; rfl

theorem position_eq {n : Nat} (level : Nat) (t : RefineSt n) : RefineSt.position level t =
    ((List.range (min t.queue.size 10)).find? fun i => decide (t.ptn[t.queue[i]!]! ≤ level)).getD
      (t.queue.size - 1) := by
  unfold RefineSt.position
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Id.run]
  rw [List.range_eq_range', ← forIn_find]
  simp only [bind_pure, decide_eq_true_eq]

theorem find?_congr' {p q : Nat → Bool} : ∀ (l : List Nat), (∀ i ∈ l, p i = q i) → l.find? p = l.find? q
  | [], _ => rfl
  | i :: l, h => by
    rw [List.find?_cons, List.find?_cons, h i (by simp), find?_congr' l (fun j hj => h j (by simp [hj]))]

/-- `firstTrivial` is the singleton-preferring scan of `RefineSt.position`. -/
theorem firstTrivial_eq {n level : Nat} {P : Par} {s : St} {t : RefineSt n} (hc : Corr P s t)
    (hq : ∀ i < t.queue.size, t.queue[i]! < n) (hl : P.level = (level : Int)) :
    firstTrivial P s =
      (List.range (min t.queue.size 10)).find? fun i => decide (t.ptn[t.queue[i]!]! ≤ level) := by
  unfold firstTrivial
  rw [hc.nactive]
  apply find?_congr'
  intro i hi
  have hi' : i < t.queue.size := by simp at hi; omega
  rw [hc.queue i hi', Int.toNat_natCast, hc.ptn _ (hq i hi'), hl]
  simp only [decide_eq_decide]
  omega

theorem firstTrivial_position {n level : Nat} {P : Par} {s : St} {t : RefineSt n} (hc : Corr P s t)
    (hq : ∀ i < t.queue.size, t.queue[i]! < n) (hl : P.level = (level : Int)) :
    (firstTrivial P s).getD (s.nactive - 1) = RefineSt.position level t := by
  rw [firstTrivial_eq hc hq hl, position_eq, hc.nactive]

end NautyVerified.Sparse.RefineSg
