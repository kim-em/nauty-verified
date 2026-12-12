import NautyVerified.Spec.Setwords
import NautyVerified.Spec.CountWin

/-!
# The pure facts of the counting phase

`popcnt` of a one-word set is its cardinality (`cpop_card`); of the `and` of two one-word sets
it is `VSet.cardInter` (`cpop_and`). The counts of a cell are at most `n`.
-/

namespace Track4.Fn.Refine1.Count

open NautyVerified.Spec Hex.GraphIso.Nauty

theorem cpopNatRec_countP (x : BitVec 64) :
    ∀ k, x.cpopNatRec k 0 = (List.range k).countP fun i => x.getLsbD i
  | 0 => rfl
  | k + 1 => by
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, cpopNatRec_countP x k, List.range_succ,
      List.countP_append]
    cases h : x.getLsbD k <;> simp [h]

/-- `popcnt` counts the bits from the most significant end. -/
theorem cpop_countMsb (x : BitVec 64) :
    x.cpop.toNat = (List.range 64).countP fun j => x.getMsbD j := by
  rw [BitVec.toNat_cpop, cpopNatRec_countP]
  have h1 : ((List.range 64).countP fun i => x.getLsbD i) =
      (List.range 64).countP ((fun j => x.getMsbD j) ∘ fun i => 0 + 64 - 1 - i) := by
    apply List.countP_congr
    intro i hi
    have hi := List.mem_range.mp hi
    simp only [BitVec.getLsbD_eq_getMsbD, Function.comp, hi, decide_true, Bool.true_and]
  rw [h1, ← List.countP_map, ← List.reverse_range', List.countP_reverse, ← List.range_eq_range']

/-- One setword: `popcnt` is the cardinality. -/
theorem cpop_card {n : Nat} {x : BitVec 64} {s : VSet n} (h : SetRep (fun _ => x) 1 s) :
    x.cpop.toNat = s.card := by
  rw [cpop_countMsb, VSet.card_eq_countBelow, VSet.countBelow]
  have hn : n ≤ 64 := by have := h.1; omega
  have e1 : ((List.range 64).countP fun j => x.getMsbD j) = (List.range 64).countP s.mem := by
    apply List.countP_congr
    intro j hj
    have hj := List.mem_range.mp hj
    have := h.2 j (by omega)
    simp only [SetwordsMem, Nat.mod_eq_of_lt hj] at this
    rw [this]
  rw [e1, show (64 : Nat) = n + (64 - n) by omega, List.range_add, List.countP_append,
    List.countP_map]
  have h0 : List.countP (s.mem ∘ fun x => n + x) (List.range (64 - n)) = 0 :=
    List.countP_eq_zero.mpr fun v _ hv => by
      rw [Function.comp_apply] at hv
      exact absurd (VSet.mem_lt hv) (by omega)
  rw [h0, Nat.add_zero]

/-- One setword each: `popcnt` of the `and` is `cardInter`. -/
theorem cpop_and {n : Nat} {x y : BitVec 64} {s t : VSet n} (hs : SetRep (fun _ => x) 1 s)
    (ht : SetRep (fun _ => y) 1 t) : (x &&& y).cpop.toNat = s.cardInter t := by
  rw [VSet.cardInter_eq]
  exact cpop_card (setRep_inter hs ht)

/-- A one-word `SetRep` only reads word `0`. -/
theorem setRep_one {n : Nat} {ws : Nat → BitVec 64} {s : VSet n} (h : SetRep ws 1 s) :
    SetRep (fun _ => ws 0) 1 s :=
  ⟨h.1, fun v hv => by
    rw [← h.2 v hv]
    simp only [SetwordsMem, Nat.div_eq_of_lt (show v < 64 by omega)]⟩

theorem card_le {n : Nat} (s : VSet n) : s.card ≤ n := by
  rw [VSet.card_eq_countBelow, VSet.countBelow]
  exact Nat.le_trans List.countP_le_length (by simp)

theorem cardInter_le {n : Nat} (s t : VSet n) : s.cardInter t ≤ n := by
  rw [VSet.cardInter_eq]; exact card_le _

/-- The counts of a cell. -/
theorem countsOf_length {n : Nat} (ctx : Ctx n) (lab : Array Nat) (ws : VSet n) (c1 c2 : Nat) :
    (countsOf ctx lab ws c1 c2).length = c2 + 1 - c1 := by
  simp [countsOf]

theorem countsOf_get {n : Nat} (ctx : Ctx n) (lab : Array Nat) (ws : VSet n) {c1 c2 o : Nat}
    (ho : o < c2 + 1 - c1) :
    (countsOf ctx lab ws c1 c2)[o]! = ws.cardInter ctx.g[lab[c1 + o]!]! := by
  rw [getElem!_pos _ o (by rw [countsOf_length]; exact ho)]
  simp [countsOf]

theorem countsOf_le {n : Nat} (ctx : Ctx n) (lab : Array Nat) (ws : VSet n) (c1 c2 : Nat) :
    ∀ o : Nat, (countsOf ctx lab ws c1 c2)[o]! ≤ n := by
  intro o
  by_cases ho : o < c2 + 1 - c1
  · rw [countsOf_get ctx lab ws ho]; exact cardInter_le _ _
  · rw [getElem!_neg (countsOf ctx lab ws c1 c2) o (by rw [countsOf_length]; exact ho)]
    exact Nat.zero_le _

end Track4.Fn.Refine1.Count
