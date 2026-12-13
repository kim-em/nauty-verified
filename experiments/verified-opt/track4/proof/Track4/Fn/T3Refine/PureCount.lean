import Track4.Fn.T3Refine.Model
import Track4.Fn.T3Refine.PureCellsHex

/-!
# The member count of `t3_refine` is HexGraphIso's `cardInter`

`vcount` counts a vertex into the splitter in two ways (`Model.lean`): by two bit tests for a
two-member splitter (`clpair`) and by the popcount of `workset ∧ row` over the window otherwise.
Both are `ws.cardInter ctx.g[v]!` (`vcount_pair`, `vcount_window`); the first is the clpair lemma
(`cardInter_pair`: the count into `{a, b}` is two membership bits, one if `a = b`).
-/

namespace Track3.Refine

open NautyVerified.Spec Hex.GraphIso.Nauty

theorem insert_insert_eq_union {n : Nat} (a b : Nat) :
    (((VSet.empty : VSet n).insert a).insert b) =
      ((VSet.empty : VSet n).insert a).union ((VSet.empty : VSet n).insert b) :=
  VSet.ext fun w => by
    rw [VSet.mem_insert, VSet.mem_union, VSet.mem_singleton, VSet.mem_singleton]

/-- **clpair**: the count into a two-member set `{a, b}` is the sum of the two membership bits,
the second only if `b ≠ a`. -/
theorem cardInter_pair {n : Nat} {a b : Nat} (ha : a < n) (hb : b < n) (x : VSet n) :
    (((VSet.empty : VSet n).insert a).insert b).cardInter x =
      (if x.mem a then 1 else 0) + (if b ≠ a ∧ x.mem b = true then 1 else 0) := by
  by_cases hab : b = a
  · subst hab
    have : (((VSet.empty : VSet n).insert b).insert b) = (VSet.empty : VSet n).insert b :=
      VSet.ext fun w => by rw [VSet.mem_insert, VSet.mem_singleton]; cases (b == w && decide (b < n)) <;> rfl
    rw [this, VSet.cardInter_singleton]; simp
  · rw [insert_insert_eq_union, VSet.cardInter_union_disjoint, VSet.cardInter_singleton,
      VSet.cardInter_singleton]
    · by_cases h : x.mem b = true <;> simp [hab, h]
    · exact VSet.ext fun w => by
        rw [VSet.mem_inter, VSet.mem_singleton, VSet.mem_singleton, VSet.mem_empty]
        by_cases h1 : a = w <;> by_cases h2 : b = w <;> simp_all

/-- The splitter set of a two-member splitter cell. -/
theorem worksetOf_pair {n : Nat} (lab : Array Nat) (s : Nat) :
    worksetOf n lab s (s + 1) = (((VSet.empty : VSet n).insert lab[s]!).insert lab[s + 1]!) := by
  simp [worksetOf, show s + 1 + 1 - s = 2 by omega, List.range_succ]

/-- The graph test of the model is the membership in the represented row. -/
theorem adj_eq {n : Nat} {ctx : Ctx n} {P : Par}
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!) {v c : Nat} (hv : v < n)
    (hc : c < n) : adj P v c = ctx.g[v]!.mem c := by
  have h := hg v hv
  have := Cells.isElt_eq h (c := c) (by have := h.1; omega)
  exact this

/-- **The clpair count**: for a two-member splitter `{v1, v2}` the two bit tests give the count
into the splitter set. -/
theorem vcount_pair {n : Nat} {ctx : Ctx n} {P : Par}
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!)
    (ws : Nat → BitVec 64) {sp : Spl} (hp : sp.pair = true) (h1 : sp.v1 < n) (h2 : sp.v2 < n)
    {v : Nat} (hv : v < n) :
    vcount P ws sp v =
      (((VSet.empty : VSet n).insert sp.v1).insert sp.v2).cardInter ctx.g[v]! := by
  rw [cardInter_pair h1 h2, vcount, ite_eq_left hp, adj_eq hg hv h1, adj_eq hg hv h2]

/-- The window count is track 2's `rowCount`. -/
theorem winCount_eq (P : Par) (ws : Nat → BitVec 64) (wlo wn v : Nat) :
    winCount P ws wlo wn v =
      Cells.rowCount { n := P.n, m := P.m, wlo, wn, level := P.level, g := P.g, ws } v := by
  simp only [winCount, Cells.rowCount, Nat.mul_comm P.m v]

/-- The window count is the count into the splitter set. -/
theorem vcount_window {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    {w : Nat → BitVec 64} {sp : Spl} (hp : sp.pair = false)
    (H : Cells.Hyp ctx ws level
      { n := P.n, m := P.m, wlo := sp.wlo, wn := sp.wn, level := P.level, g := P.g, ws := w })
    {v : Nat} (hv : v < n) :
    vcount P w sp v = ws.cardInter ctx.g[v]! := by
  rw [vcount, if_neg (by simp [hp]), winCount_eq]
  exact Cells.rowCount_eq H hv

end Track3.Refine
