import Track4.Lib.SparseDispatch
import NautyVerified.Proofs.Sparse.Testcanlab.Rows

/-!
# `testcanlab_sg`: the model facts (pure)

The machine's row `i` (`rowCode` of `NautyVerified.Proofs.Sparse.Testcanlab.Rows`):
the mark pass leaves `mk x = stamp` exactly on the stored row (`MarkP`); the candidate pass
(`UnP`) follows `unmark`; the result is the first row with an outcome (`scan_first`,
`scan_all`). Marks are `Int`-valued (the machine's `short`s), `stamp ≥ 1`.
-/

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse
open NautyVerified.Proofs.Sparse (stored candidate unmark unmarkStep rowCode Scan unmark_concat
  unmark_nil)

/-! ## The result -/

theorem scan_first {n : Nat} {f : Nat → Option Int} {r : Int × Nat} (hS : Scan n f r) {i : Nat}
    (hi : i < n) (hpre : ∀ i' < i, f i' = none) {v : Int} (hf : f i = some v) : r = (v, i) := by
  rcases hS with ⟨-, hall⟩ | ⟨hlt, hbef, hr⟩
  · rw [hall i hi] at hf; cases hf
  · rcases Nat.lt_trichotomy r.2 i with h | h | h
    · rw [hpre _ h] at hr; cases hr
    · rw [h] at hr; rw [hf] at hr; cases hr; ext <;> simp [h]
    · rw [hbef _ h] at hf; cases hf

theorem scan_all {n : Nat} {f : Nat → Option Int} {r : Int × Nat} (hS : Scan n f r)
    (hall : ∀ i < n, f i = none) : r = (0, n) := by
  rcases hS with ⟨h, -⟩ | ⟨hlt, -, hr⟩
  · exact h
  · rw [hall _ hlt] at hr; cases hr

/-! ## The mark pass -/

/-- After marking the entries `S` with stamp `sv`: below `n` a mark equals `sv` exactly on
`S`; every mark below `cap` lies in `[0, sv]`. -/
def MarkP (n cap : Nat) (mk : Nat → Int) (sv : Int) (S : List Nat) : Prop :=
  (∀ x < n, (mk x = sv ↔ x ∈ S)) ∧ ∀ x < cap, 0 ≤ mk x ∧ mk x ≤ sv

theorem markP_nil {n cap : Nat} {mk : Nat → Int} {sv : Int} (hn : n ≤ cap)
    (h : ∀ x < cap, 0 ≤ mk x ∧ mk x < sv) : MarkP n cap mk sv [] :=
  ⟨fun x hx => by have := h x (by omega); simp only [List.not_mem_nil, iff_false]; omega,
    fun x hx => by have := h x hx; omega⟩

theorem markP_step {n cap : Nat} {mk : Nat → Int} {sv : Int} {S : List Nat} (hP : MarkP n cap mk sv S)
    (h0 : 0 ≤ sv) {k : Nat} :
    MarkP n cap (upd mk k sv) sv (S ++ [k]) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [upd, List.mem_append, List.mem_singleton]
    by_cases e : x = k
    · simp [e]
    · simp only [e, ↓reduceIte, or_false]; exact hP.1 x hx
  · simp only [upd]; split
    · omega
    · exact hP.2 x hx

/-! ## The candidate pass -/

/-- After the candidate entries `B`, from the marks `M0` and least entry `n`. -/
def UnP (n cap : Nat) (M0 : Nat → Bool) (mk : Nat → Int) (sv : Int) (B : List Nat) (mina : Nat) :
    Prop :=
  (∀ x < n, (mk x = sv ↔ (unmark B M0 n).1 x = true)) ∧ mina = (unmark B M0 n).2 ∧
    ∀ x < cap, 0 ≤ mk x ∧ mk x ≤ sv

theorem unP_nil {n cap : Nat} {mk : Nat → Int} {sv : Int} {S : List Nat}
    (hP : MarkP n cap mk sv S) : UnP n cap (fun k => decide (k ∈ S)) mk sv [] n := by
  refine ⟨fun x hx => ?_, rfl, hP.2⟩
  rw [unmark_nil]; simp only [decide_eq_true_eq]; exact hP.1 x hx

theorem unP_marked {n cap : Nat} {M0 : Nat → Bool} {mk : Nat → Int} {sv : Int} {B : List Nat}
    {mina : Nat} (hP : UnP n cap M0 mk sv B mina) (h1 : 1 ≤ sv) {k : Nat} (hk : k < n)
    (hm : mk k = sv) : UnP n cap M0 (upd mk k 0) sv (B ++ [k]) mina := by
  have hk' := (hP.1 k hk).1 hm
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
  · rw [unmark_concat]; simp only [unmarkStep, hk', ↓reduceIte, upd]
    by_cases e : x = k
    · simp only [e, ↓reduceIte, Bool.false_eq_true, iff_false]; omega
    · simp only [e, ↓reduceIte]; exact hP.1 x hx
  · rw [unmark_concat]; simp only [unmarkStep, hk', ↓reduceIte]; exact hP.2.1
  · simp only [upd]; split
    · omega
    · exact hP.2.2 x hx

theorem unP_unmarked {n cap : Nat} {M0 : Nat → Bool} {mk : Nat → Int} {sv : Int} {B : List Nat}
    {mina : Nat} (hP : UnP n cap M0 mk sv B mina) {k : Nat} (hk : k < n) (hm : mk k ≠ sv) :
    UnP n cap M0 mk sv (B ++ [k]) (if k < mina then k else mina) := by
  have hk' : (unmark B M0 n).1 k = false := Bool.eq_false_iff.2 fun h => hm ((hP.1 k hk).2 h)
  refine ⟨fun x hx => ?_, ?_, hP.2.2⟩
  · rw [unmark_concat]; simp only [unmarkStep, hk', Bool.false_eq_true, ↓reduceIte]
    exact hP.1 x hx
  · rw [unmark_concat]; simp only [unmarkStep, hk', Bool.false_eq_true, ↓reduceIte, hP.2.1]

private theorem fold_snd_le {n : Nat} (B : List Nat) (s : (Nat → Bool) × Nat) (h : s.2 ≤ n) :
    (B.foldl unmarkStep s).2 ≤ n := by
  induction B generalizing s with
  | nil => exact h
  | cons k B ih =>
    apply ih
    simp only [unmarkStep]
    split
    · exact h
    · simp only; split <;> omega

/-- The least unmarked entry stays below `n` or equals it. -/
theorem unmark_snd_le {M0 : Nat → Bool} {n : Nat} (B : List Nat) :
    (unmark B M0 n).2 ≤ n := fold_snd_le B _ (Nat.le_refl n)

/-! ## A row's outcome from the machine's passes -/

section Row
variable {n : Nat} {g : Graph n} {R : Rows n} {lab : Array Nat} {i : Nat}

/-- Both passes done, `mina = n`: no outcome. -/
theorem row_none {cap : Nat} {mk : Nat → Int} {sv : Int} {mina : Nat}
    (hdeg : R.degree i = g.degree lab[i]!)
    (hU : UnP n cap (fun k => decide (k ∈ stored R i)) mk sv (candidate g lab i) mina)
    (hm : mina = n) : rowCode g R lab i = none :=
  NautyVerified.Proofs.Sparse.rowCode_none hdeg (hU.2.1 ▸ hm)

/-- A stored entry `e` still marked and below `mina`: outcome `-1`. -/
theorem row_lt {cap : Nat} {mk : Nat → Int} {sv : Int} {mina : Nat}
    (hdeg : R.degree i = g.degree lab[i]!)
    (hU : UnP n cap (fun k => decide (k ∈ stored R i)) mk sv (candidate g lab i) mina)
    (hm : mina ≠ n) {e : Nat}
    (he : R.offsets[i]! ≤ e ∧ e < R.offsets[i]! + (R.offsets[i + 1]! - R.offsets[i]!))
    (hsm : R.neighbors[e]! < n) (hmk : mk R.neighbors[e]! = sv) (hlt : R.neighbors[e]! < mina) :
    rowCode g R lab i = some (-1) :=
  NautyVerified.Proofs.Sparse.rowCode_lt hdeg (hU.2.1 ▸ hm) he ((hU.1 _ hsm).1 hmk)
    (hU.2.1 ▸ hlt)

/-- No stored entry marked and below `mina`: outcome `1`. -/
theorem row_gt {cap : Nat} {mk : Nat → Int} {sv : Int} {mina : Nat}
    (hdeg : R.degree i = g.degree lab[i]!)
    (hU : UnP n cap (fun k => decide (k ∈ stored R i)) mk sv (candidate g lab i) mina)
    (hm : mina ≠ n)
    (hsm : ∀ e, R.offsets[i]! ≤ e → e < R.offsets[i]! + (R.offsets[i + 1]! - R.offsets[i]!) →
      R.neighbors[e]! < n)
    (hnone : ∀ e, R.offsets[i]! ≤ e → e < R.offsets[i]! + (R.offsets[i + 1]! - R.offsets[i]!) →
      mk R.neighbors[e]! = sv → mina ≤ R.neighbors[e]!) :
    rowCode g R lab i = some 1 :=
  NautyVerified.Proofs.Sparse.rowCode_gt hdeg (hU.2.1 ▸ hm) fun e h1 h2 hmk => by
    have := hnone e h1 h2 ((hU.1 _ (hsm e h1 h2)).2 hmk)
    rw [← hU.2.1]; exact this

/-- Degrees differ. -/
theorem row_deg (hdeg : R.degree i ≠ g.degree lab[i]!) :
    rowCode g R lab i = some (if R.degree i < g.degree lab[i]! then -1 else 1) := by
  simp only [rowCode, hdeg, ne_eq, not_false_eq_true, ↓reduceIte]

end Row

/-! ## List prefixes of the passes -/

theorem range'_map_succ (f : Nat → Nat) (s j : Nat) :
    (List.range' s (j + 1)).map f = (List.range' s j).map f ++ [f (s + j)] := by
  simp [List.range'_concat]

theorem stored_eq {n : Nat} (R : Rows n) (i : Nat) :
    stored R i = (List.range' R.offsets[i]! (R.degree i)).map (R.neighbors[·]!) := rfl

theorem candidate_eq {n : Nat} (g : Graph n) (lab : Array Nat) (i : Nat) :
    candidate g lab i = (List.range' g.offsets[lab[i]!]! (g.degree lab[i]!)).map
      (fun j => (inverse n lab)[g.neighbor j]!) := rfl

end Track4.Sp.Fn.TestcanlabSg
