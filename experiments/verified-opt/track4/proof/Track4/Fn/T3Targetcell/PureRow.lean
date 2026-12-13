import Track4.Fn.T3Targetcell.PureBasic
import HexGraphIso.Nauty.Equitable.Basic

/-!
# `t3_targetcell`'s model: one row

A row of the model (`pairRow`, `winRow`) is the generic row `gRow D` for its per-pair test `D`;
`gRow_spec` relates `gRow` to HexGraphIso's `bestcellRow` steps (`Bestcell.rowStep`) when `D` is
HexGraphIso's test "meets the set and is not contained in it". `pair_test` is that test for a
two-position cell (the XOR of two bit tests); `win_*` the window test (`W1`..`W5`).
-/

namespace Track3.Targetcell.Pure

open Hex.GraphIso.Nauty (VSet Ctx cells worksetOf)
open NautyVerified.Spec (SetRep SetwordsMem bitAt getMsbD_bitAt cellEnd_spec)
open NautyVerified.Spec.Bestcell

local notation "hce" => Hex.GraphIso.Nauty.cellEnd

/-! ## The generic row -/

/-- The row `v2` with the per-pair test `D`. -/
def gRow (D : Nat → Bool) (v2 : Nat) : Nat → Nat → (Nat → Int) → Int → (Nat → Int) × Int
  | 0, _, bk, c2 => (bk, c2)
  | k + 1, v1, bk, c2 =>
    if v1 < v2 then
      gRow D v2 k (v1 + 1) (upd bk v1 (bk v1 + if D v1 then 1 else 0)) (c2 + if D v1 then 1 else 0)
    else (bk, c2)

theorem pairRow_eq (P : Par) (wp : Nat → Int) (nnt a b v2 : Nat) :
    ∀ k v1 bk c2, pairRow P wp nnt a b v2 k v1 bk c2 =
      gRow (fun v => adj P (wp (nnt + v)).toNat a != adj P (wp (nnt + v)).toNat b) v2 k v1 bk c2 := by
  intro k
  induction k with
  | zero => intro v1 bk c2; rfl
  | succ k ih =>
    intro v1 bk c2
    simp only [pairRow, gRow]
    split
    · exact ih _ _ _
    · rfl

theorem winRow_eq (P : Par) (wp : Nat → Int) (ws : Nat → BitVec 64) (nnt lo hi v2 : Nat) :
    ∀ k v1 bk c2, winRow P wp ws nnt lo hi v2 k v1 bk c2 =
      gRow (fun v =>
        let s := winWords P ws (wp (nnt + v)).toNat hi (hi + 1 - lo) lo 0 0
        decide (s.1 ≠ 0 ∧ s.2 ≠ 0)) v2 k v1 bk c2 := by
  intro k
  induction k with
  | zero => intro v1 bk c2; rfl
  | succ k ih =>
    intro v1 bk c2
    simp only [winRow, gRow, decide_eq_true_eq]
    split
    · exact ih _ _ _
    · rfl

section
variable {n : Nat} (ctx : Ctx n) (lab startArr : Array Nat) (W : VSet n) (v2 N : Nat)

/-- HexGraphIso's per-pair test of `bestcellRow`. -/
def hexTest (v : Nat) : Prop :=
  ¬ W.interIsEmpty ctx.g[lab[startArr[v]!]!]! = true ∧ ¬ W.subset ctx.g[lab[startArr[v]!]!]! = true

instance (v : Nat) : Decidable (hexTest ctx lab startArr W v) := by unfold hexTest; infer_instance

theorem rowStep_val (C : Array Nat) {v1 : Nat} (hv : v1 ≠ v2) (x : Nat) :
    (rowStep ctx lab startArr W v2 C v1)[x]! = C[x]! +
      (if hexTest ctx lab startArr W v1 ∧ (x = v1 ∨ x = v2) ∧ x < C.size then 1 else 0) := by
  unfold rowStep
  by_cases ht : hexTest ctx lab startArr W v1
  · have ht' := ht
    unfold hexTest at ht'
    rw [ite_eq_left ht', get_set, get_set, Array.size_set!]
    by_cases h1 : x < C.size
    · by_cases e1 : x = v2
      · subst e1; simp [ht, h1]
      · by_cases e2 : x = v1
        · subst e2; simp [ht, h1, e1, Ne.symm e1]
        · simp [ht, h1, e1, Ne.symm e1, e2, Ne.symm e2]
    · simp [h1]
  · have ht' := ht
    unfold hexTest at ht'
    rw [ite_eq_right ht']
    simp [ht]

theorem gRow_spec (D : Nat → Bool) (hv2 : v2 < N)
    (hD : ∀ v < v2, D v = true ↔ hexTest ctx lab startArr W v) :
    ∀ k v1 bk c2 (C : Array Nat), v1 ≤ v2 → v2 - v1 ≤ k → C.size = N →
      (∀ x < N, x ≠ v2 → bk x = (C[x]! : Int)) → c2 = (C[v2]! : Int) →
      (∀ x < N, x ≠ v2 → (gRow D v2 k v1 bk c2).1 x =
        (((List.range' v1 (v2 - v1)).foldl (rowStep ctx lab startArr W v2) C)[x]! : Int)) ∧
      (gRow D v2 k v1 bk c2).2 =
        (((List.range' v1 (v2 - v1)).foldl (rowStep ctx lab startArr W v2) C)[v2]! : Int) := by
  intro k
  induction k with
  | zero =>
    intro v1 bk c2 C h1 h2 hC hbk hc2
    rw [show v2 - v1 = 0 by omega]
    exact ⟨hbk, hc2⟩
  | succ k ih =>
    intro v1 bk c2 C h1 h2 hC hbk hc2
    by_cases hv : v1 < v2
    · rw [show v2 - v1 = (v2 - (v1 + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]
      simp only [gRow, ite_eq_left hv]
      have hs := size_rowStep ctx lab startArr W v2 C v1
      have hne : v1 ≠ v2 := by omega
      apply ih (v1 + 1) _ _ _ (by omega) (by omega) (by rw [hs, hC])
      · intro x hx hxv
        rw [rowStep_val ctx lab startArr W v2 C hne x]
        have hiff := hD v1 hv
        by_cases e : x = v1
        · subst e
          by_cases hd : D x = true
          · simp [upd, hd, hiff.1 hd, hC, hx, hbk x hx hxv]
          · have : ¬ hexTest ctx lab startArr W x := fun h => hd (hiff.2 h)
            simp [upd, hd, this, hbk x hx hxv]
        · simp [upd, e, hxv, hbk x hx hxv]
      · rw [rowStep_val ctx lab startArr W v2 C hne v2, hc2]
        have hiff := hD v1 hv
        by_cases hd : D v1 = true
        · simp [hd, hiff.1 hd, hC, hv2]
        · have : ¬ hexTest ctx lab startArr W v1 := fun h => hd (hiff.2 h)
          simp [hd, this]
    · have : v1 = v2 := by omega
      subst this
      simp only [gRow, ite_eq_right hv, Nat.sub_self]
      exact ⟨hbk, hc2⟩

/-- A whole row from `v1 = 0` with `c2 = 0`, followed by `bucket[v2] = c2`: HexGraphIso's
`rowsStep`, when `bucket[v2]` was `0`. -/
theorem row_spec (D : Nat → Bool) (hv2 : v2 < N)
    (hD : ∀ v < v2, D v = true ↔ hexTest ctx lab startArr W v)
    (bk : Nat → Int) (B : Array Nat) (hB : B.size = N) (hbk : ∀ x < N, bk x = (B[x]! : Int))
    (h0 : B[v2]! = 0) :
    ∀ x < N, (let r := gRow D v2 v2 0 bk 0; upd r.1 v2 r.2) x =
      (((List.range v2).foldl (rowStep ctx lab startArr W v2) B)[x]! : Int) := by
  have := gRow_spec ctx lab startArr W v2 N D hv2 hD v2 0 bk 0 B (by omega) (by omega) hB
    (fun x hx _ => hbk x hx) (by rw [h0]; rfl)
  rw [Nat.sub_zero, ← List.range_eq_range'] at this
  intro x hx
  simp only [upd]
  by_cases e : x = v2
  · subst e; rw [ite_eq_left rfl]; exact this.2
  · rw [ite_eq_right e]; exact this.1 x hx e

end

/-! ## The two-position test -/

theorem pairCell_mem {n : Nat} (lab : Array Nat) (s : Nat) (ha : lab[s]! < n) (hb : lab[s + 1]! < n)
    (v : Nat) : (worksetOf n lab s (s + 1)).mem v = (v == lab[s]! || v == lab[s + 1]!) := by
  rw [Hex.GraphIso.Nauty.worksetOf_split (j := s) (Nat.le_refl s) (by omega),
    Hex.GraphIso.Nauty.worksetOf_singleton, Hex.GraphIso.Nauty.worksetOf_singleton,
    VSet.mem_union, VSet.mem_insert, VSet.mem_insert, VSet.mem_empty]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_or]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp
  · rintro (rfl | rfl)
    · exact .inl ⟨rfl, ha⟩
    · exact .inr ⟨rfl, hb⟩

/-- A row splits the set `{lab[s], lab[s+1]}` exactly when it holds one member and not the
other (track 1's `pairCell_test`). -/
theorem pairCell_test {n : Nat} (lab : Array Nat) (s : Nat) (r : VSet n) (ha : lab[s]! < n)
    (hb : lab[s + 1]! < n) :
    (¬ (worksetOf n lab s (s + 1)).interIsEmpty r = true ∧
      ¬ (worksetOf n lab s (s + 1)).subset r = true) ↔ r.mem lab[s]! ≠ r.mem lab[s + 1]! := by
  have hW := pairCell_mem lab s ha hb
  have e1 : (worksetOf n lab s (s + 1)).interIsEmpty r = true ↔
      (r.mem lab[s]! = false ∧ r.mem lab[s + 1]! = false) := by
    rw [VSet.interIsEmpty_eq, VSet.isEmpty_iff, VSet.eq_empty_iff]
    simp only [VSet.mem_inter, hW]
    constructor
    · intro h; exact ⟨by simpa using h lab[s]!, by simpa using h lab[s + 1]!⟩
    · rintro ⟨h1, h2⟩ v
      by_cases e : v = lab[s]!
      · subst e; simp [h1]
      · by_cases e' : v = lab[s + 1]!
        · subst e'; simp [h2]
        · simp [e, e']
  have e2 : (worksetOf n lab s (s + 1)).subset r = true ↔
      (r.mem lab[s]! = true ∧ r.mem lab[s + 1]! = true) := by
    rw [VSet.subset_iff]
    simp only [hW]
    constructor
    · intro h; exact ⟨h _ (by simp), h _ (by simp)⟩
    · rintro ⟨h1, h2⟩ v hv
      simp only [Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with rfl | rfl <;> assumption
  rw [e1, e2]
  cases r.mem lab[s]! <;> cases r.mem lab[s + 1]! <;> simp

/-! ## The window -/

/-- The first `k` members `lab[s], …, lab[s+k-1]` of a cell (track 1's `part`). -/
def part (n : Nat) (lab : Array Nat) (s k : Nat) : VSet n :=
  (List.range k).foldl (fun w o => w.insert lab[s + o]!) .empty

theorem part_succ (n : Nat) (lab : Array Nat) (s k : Nat) :
    part n lab s (k + 1) = (part n lab s k).insert lab[s + k]! := by
  simp only [part, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem worksetOf_part (n : Nat) (lab : Array Nat) (s e : Nat) :
    worksetOf n lab s e = part n lab s (e + 1 - s) := rfl

/-- The words `[lo, hi]` of `ws` hold `X`, and `X` has no members outside those words. -/
def WinRep {n : Nat} (ws : Nat → BitVec 64) (lo hi : Nat) (X : VSet n) : Prop :=
  (∀ w, lo ≤ w → w ≤ hi → ∀ b < 64, (ws w).getMsbD b = X.mem (64 * w + b)) ∧
    (∀ v, X.mem v = true → lo ≤ v / 64 ∧ v / 64 ≤ hi)

theorem winRep_empty {n : Nat} {ws : Nat → BitVec 64} {lo hi : Nat}
    (h : ∀ w, lo ≤ w → w ≤ hi → ws w = 0) : WinRep ws lo hi (VSet.empty : VSet n) :=
  ⟨fun w h1 h2 b _ => by rw [h w h1 h2]; simp, fun v hv => by simp at hv⟩

theorem winRep_insert {n : Nat} {ws : Nat → BitVec 64} {lo hi : Nat} {X : VSet n}
    (h : WinRep ws lo hi X) {c : Nat} (hc : c < n) (h1 : lo ≤ c / 64) (h2 : c / 64 ≤ hi) :
    WinRep (addElt ws c) lo hi (X.insert c) := by
  refine ⟨fun w hw1 hw2 b hb => ?_, fun v hv => ?_⟩
  · rw [VSet.mem_insert_of_lt X hc, ← h.1 w hw1 hw2 b hb]
    simp only [addElt, upd]
    by_cases e : w = c / 64
    · subst e
      rw [ite_eq_left rfl, BitVec.getMsbD_or, bit_eq,
        getMsbD_bitAt (Nat.mod_lt _ (by decide)) hb]
      congr 1
      by_cases e2 : b = c % 64
      · rw [decide_eq_true e2]; symm; exact beq_iff_eq.2 (by omega)
      · rw [decide_eq_false e2]; symm; exact beq_eq_false_iff_ne.2 (by omega)
    · rw [ite_eq_right e]
      symm
      have : (c == 64 * w + b) = false := by simp only [beq_eq_false_iff_ne]; omega
      rw [this, Bool.or_false]
  · rw [VSet.mem_insert_of_lt X hc] at hv
    simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with hv | rfl
    · exact h.2 v hv
    · exact ⟨h1, h2⟩

theorem wClear_spec (hi : Nat) :
    ∀ k w (ws : Nat → BitVec 64), hi + 1 - w ≤ k →
      ∀ x, wClear hi k w ws x = if w ≤ x ∧ x ≤ hi then 0 else ws x := by
  intro k
  induction k with
  | zero =>
    intro w ws hk x
    rw [ite_eq_right (by omega)]; rfl
  | succ k ih =>
    intro w ws hk x
    by_cases hw : w ≤ hi
    · simp only [wClear, ite_eq_left hw]
      rw [ih (w + 1) _ (by omega) x]
      simp only [upd]
      by_cases e : x = w
      · subst e; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
      · by_cases h1 : w + 1 ≤ x ∧ x ≤ hi
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right e, ite_eq_right (by omega)]
    · simp only [wClear, ite_eq_right hw]
      rw [ite_eq_right (by omega)]

theorem ne_zero_iff (a : BitVec 64) : a ≠ 0 ↔ ∃ b < 64, a.getMsbD b = true := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => h (BitVec.eq_of_getMsbD_eq fun b hb => ?_)
    have : ¬ a.getMsbD b = true := fun e => hc ⟨b, hb, e⟩
    simpa using this
  · rintro ⟨b, hb, e⟩ h
    subst h
    simp at e

theorem or_ne_zero (a b : BitVec 64) : a ||| b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [ne_zero_iff, ne_zero_iff, ne_zero_iff]
  simp only [BitVec.getMsbD_or, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact .inl ⟨i, hi, h⟩
    · exact .inr ⟨i, hi, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, .inl h⟩
    · exact ⟨i, hi, .inr h⟩

theorem winWords_spec (P : Par) (ws : Nat → BitVec 64) (r hi : Nat) :
    ∀ k w s1 s2, hi + 1 - w ≤ k →
      ((winWords P ws r hi k w s1 s2).1 ≠ 0 ↔
        s1 ≠ 0 ∨ ∃ w', w ≤ w' ∧ w' ≤ hi ∧ ws w' &&& P.g (P.m * r + w') ≠ 0) ∧
      ((winWords P ws r hi k w s1 s2).2 ≠ 0 ↔
        s2 ≠ 0 ∨ ∃ w', w ≤ w' ∧ w' ≤ hi ∧ ws w' &&& ~~~P.g (P.m * r + w') ≠ 0) := by
  intro k
  induction k with
  | zero =>
    intro w s1 s2 hk
    simp only [winWords]
    constructor
    · constructor
      · exact .inl
      · rintro (h | ⟨w', h1, h2, _⟩)
        · exact h
        · omega
    · constructor
      · exact .inl
      · rintro (h | ⟨w', h1, h2, _⟩)
        · exact h
        · omega
  | succ k ih =>
    intro w s1 s2 hk
    by_cases hw : w ≤ hi
    · simp only [winWords, ite_eq_left hw]
      have := ih (w + 1) (s1 ||| (ws w &&& P.g (P.m * r + w)))
        (s2 ||| (ws w &&& ~~~P.g (P.m * r + w))) (by omega)
      rw [this.1, this.2, or_ne_zero, or_ne_zero]
      constructor
      · constructor
        · rintro ((h | h) | ⟨w', h1, h2, h3⟩)
          · exact .inl h
          · exact .inr ⟨w, Nat.le_refl _, hw, h⟩
          · exact .inr ⟨w', by omega, h2, h3⟩
        · rintro (h | ⟨w', h1, h2, h3⟩)
          · exact .inl (.inl h)
          · by_cases e : w' = w
            · subst e; exact .inl (.inr h3)
            · exact .inr ⟨w', by omega, h2, h3⟩
      · constructor
        · rintro ((h | h) | ⟨w', h1, h2, h3⟩)
          · exact .inl h
          · exact .inr ⟨w, Nat.le_refl _, hw, h⟩
          · exact .inr ⟨w', by omega, h2, h3⟩
        · rintro (h | ⟨w', h1, h2, h3⟩)
          · exact .inl (.inl h)
          · by_cases e : w' = w
            · subst e; exact .inl (.inr h3)
            · exact .inr ⟨w', by omega, h2, h3⟩
    · simp only [winWords, ite_eq_right hw]
      constructor
      · constructor
        · exact .inl
        · rintro (h | ⟨w', h1, h2, _⟩)
          · exact h
          · omega
      · constructor
        · exact .inl
        · rintro (h | ⟨w', h1, h2, _⟩)
          · exact h
          · omega

/-- The window test is HexGraphIso's test. -/
theorem win_test {n : Nat} (P : Par) (ws : Nat → BitVec 64) (lo hi r : Nat) (W R : VSet n)
    (hW : WinRep ws lo hi W) (hhi : hi < P.m) (hR : SetRep (fun w => P.g (P.m * r + w)) P.m R) :
    (let s := winWords P ws r hi (hi + 1 - lo) lo 0 0; s.1 ≠ 0 ∧ s.2 ≠ 0) ↔
      (¬ W.interIsEmpty R = true ∧ ¬ W.subset R = true) := by
  have hs := winWords_spec P ws r hi (hi + 1 - lo) lo 0 0 (Nat.le_refl _)
  simp only
  rw [hs.1, hs.2]
  simp only [ne_eq, not_true_eq_false, false_or]
  have hx : ∀ w b, w ≤ hi → b < 64 → (P.g (P.m * r + w)).getMsbD b = R.mem (64 * w + b) := by
    intro w b hw hb
    have := hR.2 (64 * w + b) (by omega)
    rw [← this]; simp only [SetwordsMem]
    rw [show (64 * w + b) / 64 = w by omega, show (64 * w + b) % 64 = b by omega]
  have e1 : (¬ W.interIsEmpty R = true) ↔ ∃ v, W.mem v = true ∧ R.mem v = true := by
    rw [VSet.interIsEmpty_eq, VSet.isEmpty_iff, VSet.eq_empty_iff]
    simp only [VSet.mem_inter, Classical.not_forall, Bool.not_eq_false, Bool.and_eq_true]
  have e2 : (¬ W.subset R = true) ↔ ∃ v, W.mem v = true ∧ R.mem v = false := by
    rw [VSet.subset_iff]
    simp only [Classical.not_forall, Bool.not_eq_true, exists_prop]
  rw [e1, e2]
  constructor
  · rintro ⟨⟨w, h1, h2, h3⟩, ⟨w', h1', h2', h3'⟩⟩
    rw [← ne_eq, ne_zero_iff] at h3 h3'
    obtain ⟨b, hb, e⟩ := h3
    obtain ⟨b', hb', e'⟩ := h3'
    rw [BitVec.getMsbD_and, hW.1 w h1 h2 b hb, hx w b h2 hb, Bool.and_eq_true] at e
    rw [BitVec.getMsbD_and, BitVec.getMsbD_not, hW.1 w' h1' h2' b' hb', hx w' b' h2' hb',
      Bool.and_eq_true] at e'
    simp only [hb', decide_true, Bool.true_and, Bool.not_eq_true'] at e'
    exact ⟨⟨_, e⟩, ⟨_, e'⟩⟩
  · rintro ⟨⟨v, h1, h2⟩, ⟨v', h1', h2'⟩⟩
    have wv := hW.2 v h1
    have wv' := hW.2 v' h1'
    refine ⟨⟨v / 64, wv.1, wv.2, ?_⟩, ⟨v' / 64, wv'.1, wv'.2, ?_⟩⟩
    · rw [← ne_eq, ne_zero_iff]
      refine ⟨v % 64, Nat.mod_lt _ (by decide), ?_⟩
      rw [BitVec.getMsbD_and, hW.1 _ wv.1 wv.2 _ (Nat.mod_lt _ (by decide)),
        hx _ _ wv.2 (Nat.mod_lt _ (by decide)), Nat.div_add_mod, h1, h2]; rfl
    · rw [← ne_eq, ne_zero_iff]
      refine ⟨v' % 64, Nat.mod_lt _ (by decide), ?_⟩
      rw [BitVec.getMsbD_and, BitVec.getMsbD_not, hW.1 _ wv'.1 wv'.2 _ (Nat.mod_lt _ (by decide)),
        hx _ _ wv'.2 (Nat.mod_lt _ (by decide)), Nat.div_add_mod, h1', h2']
      simp [Nat.mod_lt v' (by decide : 64 > 0)]

end Track3.Targetcell.Pure
