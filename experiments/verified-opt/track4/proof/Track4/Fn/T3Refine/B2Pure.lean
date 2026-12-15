import Track4.Fn.T3Refine.NcCountBlocks

/-!
# DN-B2 (`t3_rb2`): the two-count tally and placement, pure part

A split cell whose counts are all `bmin` or `bmin + 1` (`bmax = bmin + 1`) runs `t3_rb2`
instead of the zero/tally loops and the `bucket[count[i]]` placement:

* tally: `bucket[bmax] = nb = sum(count[cell1..cell2]) - bmin * size`, then
  `bucket[bmin] = size - nb`. `tally_two_eq` says that this is the existing tally `ncTB`
  (what `.Ln_zero` and `.Ln_tally` leave).
* place: two positions `pa = bucket[bmin]`, `pb = bucket[bmax]` in registers (`place2`), and
  at the end `bucket[bmin] = pa`, `bucket[bmax] = pb`. **`place_two_eq_model`** says that this
  is the model's `place` (Model.lean, unchanged).
-/

namespace Track3.Refine

set_option linter.deprecated false

/-- `sum(cnt[cell1 .. cell1 + len))`, accumulated upward as `.Lb2_sum` does. -/
def csum (cnt : Nat → Int) (cell1 : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => csum cnt cell1 len + cnt (cell1 + len)

/-- The sum of counts that are all `bmin` or `bmin + 1`: `bmin * len` plus the number of
`bmin + 1`s, and the two histogram entries add up to `len`. -/
theorem csum_two (cnt : Nat → Int) (cell1 bmin : Nat) : ∀ len,
    (∀ x < len, cnt (cell1 + x) = bmin ∨ cnt (cell1 + x) = bmin + 1) →
    csum cnt cell1 len = bmin * len + ncHist cnt cell1 len (bmin + 1) ∧
      ncHist cnt cell1 len bmin + ncHist cnt cell1 len (bmin + 1) = len
  | 0, _ => by simp [csum, ncHist_zero]
  | len + 1, h => by
    obtain ⟨ih1, ih2⟩ := csum_two cnt cell1 bmin len (fun x hx => h x (by omega))
    rw [csum, ncHist_succ', ncHist_succ', ih1]
    have em : (bmin : Int) * ((len + 1 : Nat) : Int) = bmin * len + bmin := by
      rw [Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
    rw [em]
    rcases h len (by omega) with e | e <;> rw [e] <;> push_cast
    · simp only [ite_true, show ¬ ((bmin : Int) = bmin + 1) by omega, ite_false]; omega
    · simp only [ite_true, show ¬ ((bmin : Int) + 1 = bmin) by omega, ite_false]; omega

/-- **The two-count tally is the existing tally** (`ncTB` after `.Ln_zero` and `.Ln_tally`):
`t3_rb2` stores `bucket[bmin+1] = nb` and then `bucket[bmin] = len - nb`, with
`nb = csum - bmin * len`. -/
theorem tally_two_eq (cnt B0 : Nat → Int) (cell1 bmin len : Nat)
    (h : ∀ x < len, cnt (cell1 + x) = bmin ∨ cnt (cell1 + x) = bmin + 1) :
    upd (upd B0 (bmin + 1) (csum cnt cell1 len - bmin * len)) bmin
        (len - (csum cnt cell1 len - bmin * len)) =
      ncTB cnt B0 cell1 bmin (bmin + 1) len := by
  obtain ⟨h1, h2⟩ := csum_two cnt cell1 bmin len h
  funext j
  simp only [upd, ncTB]
  by_cases e0 : j = bmin
  · subst e0; simp only [ite_true]; rw [if_pos ⟨Nat.le_refl _, by omega⟩]; omega
  · rw [if_neg e0]
    by_cases e1 : j = bmin + 1
    · subst e1; simp only [ite_true]; rw [if_pos ⟨by omega, Nat.le_refl _⟩]; omega
    · rw [if_neg e1, if_neg (by omega)]

/-- The placement of `t3_rb2` (`.Lb2_place`): `workperm[pa++] = lab[i]` if `count[i] = bmin`,
else `workperm[pb++] = lab[i]`. Returns `(pa, pb, workperm)`. -/
def place2 (count lab : Nat → Int) (bmin : Nat) :
    Nat → Nat → Int → Int → (Nat → Int) → Int × Int × (Nat → Int)
  | 0, _, pa, pb, wp => (pa, pb, wp)
  | k + 1, i, pa, pb, wp =>
    if count i = (bmin : Int) then place2 count lab bmin k (i + 1) (pa + 1) pb (upd wp pa.toNat (lab i))
    else place2 count lab bmin k (i + 1) pa (pb + 1) (upd wp pb.toNat (lab i))

/-- **The two-position placement is the model's `place`** (MAIN'S REQUIRED LEMMA): on members
whose counts are all `bmin` or `bmin + 1`, `place` (Model.lean) gives the workperm of
`place2` started at `pa = B bmin`, `pb = B (bmin + 1)`, and the bucket `B` with
`B bmin := pa`, `B (bmin + 1) := pb` (`t3_rb2`'s two final stores). -/
theorem upd_upd_same {α : Type} (f : Nat → α) (i : Nat) (a b : α) :
    upd (upd f i a) i b = upd f i b := by
  funext j; simp only [upd]; split <;> rfl

theorem upd_upd_comm {α : Type} (f : Nat → α) (i j : Nat) (a b : α) (h : i ≠ j) :
    upd (upd f i a) j b = upd (upd f j b) i a := by
  funext x; simp only [upd]; by_cases h1 : x = j <;> by_cases h2 : x = i <;> simp_all

theorem upd_self {α : Type} (f : Nat → α) (i : Nat) : upd f i (f i) = f := by
  funext j; simp only [upd]; split <;> simp_all

theorem place_two_eq_model (count lab : Nat → Int) (bmin : Nat) : ∀ (k i : Nat) (B W : Nat → Int),
    (∀ j, i ≤ j → j < i + k → count j = bmin ∨ count j = bmin + 1) →
    place count lab k i B W =
      (upd (upd B bmin (place2 count lab bmin k i (B bmin) (B (bmin + 1)) W).1) (bmin + 1)
          (place2 count lab bmin k i (B bmin) (B (bmin + 1)) W).2.1,
        (place2 count lab bmin k i (B bmin) (B (bmin + 1)) W).2.2)
  | 0, i, B, W, _ => by
    simp only [place, place2]
    rw [upd_self, upd_self]
  | k + 1, i, B, W, h => by
    have ih := place_two_eq_model count lab bmin k (i + 1)
    have hne1 : bmin ≠ bmin + 1 := by omega
    rcases h i (Nat.le_refl _) (by omega) with e | e
    · have hb : (count i).toNat = bmin := by omega
      rw [place, place2, if_pos e]
      simp only [hb]
      rw [ih _ _ (fun j h1 h2 => h j (by omega) (by omega))]
      have e1 : upd B bmin (B bmin + 1) bmin = B bmin + 1 := by simp [upd]
      have e2 : upd B bmin (B bmin + 1) (bmin + 1) = B (bmin + 1) := by simp [upd]
      rw [e1, e2, upd_upd_same]
    · have hb : (count i).toNat = bmin + 1 := by omega
      have hne : ¬ count i = (bmin : Int) := by omega
      rw [place, place2, if_neg hne]
      simp only [hb]
      rw [ih _ _ (fun j h1 h2 => h j (by omega) (by omega))]
      have e1 : upd B (bmin + 1) (B (bmin + 1) + 1) bmin = B bmin := by simp [upd]
      have e2 : upd B (bmin + 1) (B (bmin + 1) + 1) (bmin + 1) = B (bmin + 1) + 1 := by simp [upd]
      rw [e1, e2, upd_upd_comm _ _ _ _ _ hne1.symm, upd_upd_same]

end Track3.Refine
