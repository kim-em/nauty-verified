import Track4.Fn.T3Refine.NcCountLib

/-!
# The iteration-7 count loop: the pure part (K4)

The count loops `.Ln_pelem`/`.Ln_welem` keep `count[i] = cnt`, `bmin = min`, `bmax = max`
(from `0x7fffffff`, `-1`) and leave the bucket alone; `.Ln_zero`/`.Ln_tally` then write the
histogram of the counts into `bucket[bmin..bmax]`. `members` changes the bucket only inside its
final `[bmin, bmax]`, where it is the same histogram (`NcH`), so the results agree.

* `ncHist cnt cell1 len j`: the number of `x < len` with `cnt (cell1 + x) = j`;
* `NcH`: `members`' state after the members `[cell1, i)` (window, counts inside it, the bucket
  the histogram inside, the input bucket `B0` outside);
* `NcCI`: the count loop's pure invariant at member `i` (`members` still to run on `[i, cell2]`);
  `NcCI.step`, `NcCI.last`.
-/

namespace Track3.Refine

set_option linter.deprecated false

/-- The number of members `cell1 + x`, `x < len`, with count `j`. -/
def ncHist (cnt : Nat → Int) (cell1 len j : Nat) : Int :=
  ((List.range len).countP (fun x => decide (cnt (cell1 + x) = (j : Int))) : Nat)

theorem ncHist_zero (cnt : Nat → Int) (cell1 j : Nat) : ncHist cnt cell1 0 j = 0 := by
  simp [ncHist]

theorem ncHist_succ (cnt : Nat → Int) (cell1 len c j : Nat) :
    ncHist (upd cnt (cell1 + len) (c : Int)) cell1 (len + 1) j =
      ncHist cnt cell1 len j + (if c = j then 1 else 0) := by
  simp only [ncHist, List.range_succ, List.countP_append]
  have e : (List.range len).countP (fun x => decide (upd cnt (cell1 + len) (c : Int) (cell1 + x) = (j : Int))) =
      (List.range len).countP (fun x => decide (cnt (cell1 + x) = (j : Int))) := by
    apply List.countP_congr
    intro x hx
    have : x < len := List.mem_range.1 hx
    simp only [upd, if_neg (show cell1 + x ≠ cell1 + len by omega)]
  rw [e]
  by_cases h : c = j
  · subst h; simp [upd]
  · have h' : (c : Int) ≠ j := by omega
    simp [upd, h, h']

theorem ncHist_nonneg (cnt : Nat → Int) (cell1 len j : Nat) : 0 ≤ ncHist cnt cell1 len j := by
  simp [ncHist]

theorem ncHist_le (cnt : Nat → Int) (cell1 len j : Nat) : ncHist cnt cell1 len j ≤ len := by
  have := @List.countP_le_length _ (fun x => decide (cnt (cell1 + x) = (j : Int))) (List.range len)
  simp only [List.length_range] at this
  simp only [ncHist]; omega

theorem ncHist_out (cnt : Nat → Int) (cell1 len j : Nat) (lo hi : Nat)
    (h : ∀ x < len, (lo : Int) ≤ cnt (cell1 + x) ∧ cnt (cell1 + x) ≤ hi) (hj : j < lo ∨ hi < j) :
    ncHist cnt cell1 len j = 0 := by
  simp only [ncHist, Int.natCast_eq_zero]
  rw [List.countP_eq_zero]
  intro x hx
  have := h x (List.mem_range.1 hx)
  simp only [decide_eq_true_eq]
  omega

theorem ncHist_all (cnt : Nat → Int) (cell1 len j : Nat)
    (h : ∀ x < len, cnt (cell1 + x) = j) : ncHist cnt cell1 len j = len := by
  simp only [ncHist]
  have : (List.range len).countP (fun x => decide (cnt (cell1 + x) = (j : Int))) = (List.range len).length := by
    rw [List.countP_eq_length]
    intro x hx
    simp [h x (List.mem_range.1 hx)]
  rw [this, List.length_range]

/-- `members`' state after the members `[cell1, i)`, `i > cell1`: the window `[bmin, bmax]`
holds the counts, the bucket is their histogram inside and `B0` outside. -/
structure NcH (P : TP) (B0 : Nat → Int) (cell1 i : Nat) (cnt bk : Nat → Int) (bmin bmax : Nat) :
    Prop where
  le : bmin ≤ bmax
  hi : bmax ≤ P.n + 1
  rng : ∀ x, cell1 ≤ x → x < i → (bmin : Int) ≤ cnt x ∧ cnt x ≤ bmax
  bk : ∀ j, bk j = if bmin ≤ j ∧ j ≤ bmax then ncHist cnt cell1 (i - cell1) j else B0 j

theorem NcH.first {P : TP} {B0 : Nat → Int} {cell1 : Nat} {cnt : Nat → Int} {c : Nat}
    (hc : c ≤ P.n + 1) :
    NcH P B0 cell1 (cell1 + 1) (upd cnt cell1 (c : Int)) (upd B0 c 1) c c := by
  refine ⟨Nat.le_refl _, hc, fun x h1 h2 => ?_, fun j => ?_⟩
  · have : x = cell1 := by omega
    subst this; simp [upd]
  · rw [show cell1 + 1 - cell1 = 0 + 1 by omega]
    have e := ncHist_succ cnt cell1 0 c j
    rw [Nat.add_zero] at e
    rw [e, ncHist_zero]
    by_cases h : j = c
    · subst h; simp [upd]
    · simp only [upd, if_neg h]
      rw [if_neg (by omega)]

theorem NcH.step {P : TP} {B0 : Nat → Int} {cell1 i : Nat} {cnt bk : Nat → Int} {bmin bmax c : Nat}
    (h : NcH P B0 cell1 i cnt bk bmin bmax) (hci : cell1 < i) (hc : c ≤ P.n + 1) :
    let z := members.zeroUp (members.zeroDown bk bmin c) bmax c
    NcH P B0 cell1 (i + 1) (upd cnt i (c : Int)) (upd z c (z c + 1)) (min bmin c) (max bmax c) := by
  intro z
  have hle := h.le
  have hrng : ∀ x < i - cell1, (bmin : Int) ≤ cnt (cell1 + x) ∧ cnt (cell1 + x) ≤ bmax :=
    fun x hx => h.rng (cell1 + x) (by omega) (by omega)
  have hs : ∀ j, ncHist (upd cnt i (c : Int)) cell1 (i + 1 - cell1) j =
      ncHist cnt cell1 (i - cell1) j + (if c = j then 1 else 0) := by
    intro j
    obtain ⟨L, hL⟩ : ∃ L, i = cell1 + L := ⟨i - cell1, by omega⟩
    subst hL
    rw [show cell1 + L + 1 - cell1 = L + 1 by omega, show cell1 + L - cell1 = L by omega]
    exact ncHist_succ cnt cell1 L c j
  refine ⟨by omega, by have := h.hi; omega, fun x h1 h2 => ?_, fun j => ?_⟩
  · simp only [upd]
    split
    · omega
    · have := h.rng x h1 (by omega); omega
  · rw [hs j]
    have hz : z j = if bmin ≤ j ∧ j ≤ bmax then ncHist cnt cell1 (i - cell1) j else
        if min bmin c ≤ j ∧ j ≤ max bmax c then 0 else B0 j := by
      simp only [z, members.zeroUp, members.zeroDown, h.bk j]
      by_cases h1 : bmin ≤ j ∧ j ≤ bmax
      · rw [if_neg (by omega), if_neg (by omega), if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : bmax < j ∧ j ≤ c
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2]
          by_cases h3 : c ≤ j ∧ j < bmin
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (by have := h.le; omega)]
    simp only [upd]
    by_cases hjc : j = c
    · subst hjc
      rw [if_pos rfl, if_pos ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩, if_pos rfl, hz]
      by_cases h1 : bmin ≤ j ∧ j ≤ bmax
      · rw [if_pos h1]
      · rw [if_neg h1, if_pos ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩,
          ncHist_out cnt cell1 (i - cell1) j bmin bmax hrng (by omega)]
    · rw [if_neg hjc, if_neg (Ne.symm hjc), Int.add_zero, hz]
      by_cases h1 : bmin ≤ j ∧ j ≤ bmax
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : min bmin c ≤ j ∧ j ≤ max bmax c
        · rw [if_pos h2, if_pos h2, ncHist_out cnt cell1 (i - cell1) j bmin bmax hrng (by omega)]
        · rw [if_neg h2, if_neg h2]

/-- The count loop's pure invariant at member `i`: `cnt` the counts so far, `bmin`/`bmax` as
`Int` (`0x7fffffff`, `-1` before the first member), and `members` from `i` gives `r`. -/
structure NcCI (P : TP) (ws : Nat → BitVec 64) (sp : Spl) (lab : Nat → Int) (B0 : Nat → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (i : Nat) (cnt : Nat → Int)
    (bminI bmaxI : Int) : Prop where
  hcnt : ∀ j < P.n, I32 (cnt j)
  st : (i = cell1 ∧ bminI = 2147483647 ∧ bmaxI = -1 ∧
      members P.par ws sp lab cell1 (cell2 + 1 - i) i cnt B0 0 0 = some r) ∨
    (cell1 < i ∧ ∃ bk : Nat → Int, ∃ bmin bmax : Nat, NcH P B0 cell1 i cnt bk bmin bmax ∧
      bminI = bmin ∧ bmaxI = bmax ∧
      members P.par ws sp lab cell1 (cell2 + 1 - i) i cnt bk bmin bmax = some r)

theorem NcCI.ranges {P : TP} {ws : Nat → BitVec 64} {sp : Spl} {lab : Nat → Int} {B0 : Nat → Int}
    {cell1 cell2 : Nat} {r : (Nat → Int) × (Nat → Int) × Nat × Nat} {i : Nat} {cnt : Nat → Int}
    {bminI bmaxI : Int} (h : NcCI P ws sp lab B0 cell1 cell2 r i cnt bminI bmaxI)
    (hn : P.n < 1073741824) :
    0 ≤ bminI ∧ bminI ≤ 2147483647 ∧ -1 ≤ bmaxI ∧ bmaxI ≤ P.n + 1 := by
  rcases h.st with ⟨_, h1, h2, _⟩ | ⟨_, bk, bmin, bmax, hH, h1, h2, _⟩
  · subst h1 h2; omega
  · have := hH.le; have := hH.hi
    have hn : (bmax : Int) ≤ P.n + 1 := by omega
    subst h1 h2; omega

/-- One member: `c = vcount ... lab[i] ≤ n + 1` and the invariant at `i + 1`. -/
theorem NcCI.step {P : TP} {ws : Nat → BitVec 64} {sp : Spl} {lab : Nat → Int} {B0 : Nat → Int}
    {cell1 cell2 : Nat} {r : (Nat → Int) × (Nat → Int) × Nat × Nat} {i : Nat} {cnt : Nat → Int}
    {bminI bmaxI : Int} (h : NcCI P ws sp lab B0 cell1 cell2 r i cnt bminI bmaxI)
    (hi : i ≤ cell2) (hn : P.n < 1073741824) :
    vcount P.par ws sp (lab i).toNat ≤ P.n + 1 ∧
    NcCI P ws sp lab B0 cell1 cell2 r (i + 1) (upd cnt i (vcount P.par ws sp (lab i).toNat : Int))
      (min bminI (vcount P.par ws sp (lab i).toNat : Int))
      (max bmaxI (vcount P.par ws sp (lab i).toNat : Int)) := by
  generalize hcv : vcount P.par ws sp (lab i).toNat = c
  have hk : cell2 + 1 - i = (cell2 + 1 - (i + 1)) + 1 := by omega
  have hcnt' : ∀ j < P.n, I32 (upd cnt i (c : Int) j) → True := fun _ _ _ => trivial
  rcases h.st with ⟨hi1, h1, h2, hr⟩ | ⟨hi1, bk, bmin, bmax, hH, h1, h2, hr⟩
  · rw [hk, members] at hr
    simp only [hcv, TP.par_n] at hr
    by_cases hc : c > P.n + 1
    · simp [hc] at hr
    rw [if_neg hc, if_pos hi1] at hr
    refine ⟨by omega, fun j hj => ?_, Or.inr ⟨by omega, _, c, c, ?_, ?_, ?_, hr⟩⟩
    · simp only [upd]; split
      · constructor <;> omega
      · exact h.hcnt j hj
    · subst hi1; exact NcH.first (by omega)
    · subst h1; omega
    · subst h2; omega
  · rw [hk, members] at hr
    simp only [hcv, TP.par_n] at hr
    by_cases hc : c > P.n + 1
    · simp [hc] at hr
    rw [if_neg hc, if_neg (by omega)] at hr
    refine ⟨by omega, fun j hj => ?_, Or.inr ⟨by omega, _, _, _, hH.step hi1 (by omega), ?_, ?_, hr⟩⟩
    · simp only [upd]; split
      · constructor <;> omega
      · exact h.hcnt j hj
    · subst h1; omega
    · subst h2; omega

/-- After the last member: `r` is `(cnt, bk, bmin, bmax)` with `NcH`. -/
theorem NcCI.last {P : TP} {ws : Nat → BitVec 64} {sp : Spl} {lab : Nat → Int} {B0 : Nat → Int}
    {cell1 cell2 : Nat} {r : (Nat → Int) × (Nat → Int) × Nat × Nat} {cnt : Nat → Int}
    {bminI bmaxI : Int} (h : NcCI P ws sp lab B0 cell1 cell2 r (cell2 + 1) cnt bminI bmaxI)
    (h12 : cell1 < cell2) :
    r.1 = cnt ∧ bminI = r.2.2.1 ∧ bmaxI = r.2.2.2 ∧
      NcH P B0 cell1 (cell2 + 1) cnt r.2.1 r.2.2.1 r.2.2.2 := by
  rcases h.st with ⟨hi1, _, _, _⟩ | ⟨_, bk, bmin, bmax, hH, h1, h2, hr⟩
  · omega
  · rw [Nat.sub_self, members, Option.some.injEq] at hr
    subst hr
    exact ⟨rfl, h1, h2, hH⟩

end Track3.Refine
