import NautyVerified.Proofs.RefineCells.Model

/-!
# Counting facts about the split of one cell

(Copied from `experiments/hybrid/CellsCount.lean`, the native proof's copy.)

The native loops of a splitting cell address `bucket`, `ptn`, `active` and
`workperm` with values computed from the counts. These lemmas bound those values
on the model's own states: the zero and fill loops leave each bucket in
`[bmin, bmax]` holding its multiplicity `N v`; the group scan keeps
`c1 + #{counts ≥ i} = cell2 + 1`, starts each nonempty group inside the cell and
covers `[cell1, c1)` by the groups seen so far; the placement writes every
position of the cell exactly where a group still has room, so after it every
`workperm` entry of the cell is a vertex.
-/

namespace NautyVerified.Proofs.RefineCells

open NautyVerified.RefineCells

/-- `#{j ∈ [i, i+k) : f j = v}`. -/
def occ (f : Nat → Int) (v : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k + 1 => (if (f i).toNat = v then 1 else 0) + occ f v (i + 1) k

/-- `#{j ∈ [i, i+k) : f j ≥ v}`. -/
def occGe (f : Nat → Int) (v : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k + 1 => (if v ≤ (f i).toNat then 1 else 0) + occGe f v (i + 1) k

theorem occGe_split (f : Nat → Int) (v i k : Nat) :
    occGe f v i k = occ f v i k + occGe f (v + 1) i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [occGe, occ, ih]
    by_cases h : (f i).toNat = v
    · simp [h, show ¬ v + 1 ≤ v by omega]; omega
    · by_cases h' : v ≤ (f i).toNat
      · simp [h, h', show v + 1 ≤ (f i).toNat by omega]; omega
      · simp [h, h', show ¬ v + 1 ≤ (f i).toNat by omega]

theorem occGe_all (f : Nat → Int) (v i k : Nat) (h : ∀ j, i ≤ j → j < i + k → v ≤ (f j).toNat) :
    occGe f v i k = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [occGe, h i (Nat.le_refl _) (by omega), ↓reduceIte]
    rw [ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]; omega

theorem occGe_none (f : Nat → Int) (v i k : Nat) (h : ∀ j, i ≤ j → j < i + k → (f j).toNat < v) :
    occGe f v i k = 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [occGe, show ¬ v ≤ (f i).toNat from Nat.not_le.mpr (h i (Nat.le_refl _) (by omega)),
      ↓reduceIte]
    rw [ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

theorem occ_append (f : Nat → Int) (v i a b : Nat) :
    occ f v i (a + b) = occ f v i a + occ f v (i + a) b := by
  induction a generalizing i with
  | zero => simp [occ]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [occ, ih]
    rw [show i + 1 + a = i + (a + 1) by omega]; omega

theorem occ_pos (f : Nat → Int) (i k : Nat) (hk : 0 < k) : 0 < occ f (f i).toNat i k := by
  cases k with
  | zero => omega
  | succ k => simp [occ]; omega

theorem occ_le (f : Nat → Int) (v i k : Nat) : occ f v i k ≤ k := by
  induction k generalizing i with
  | zero => simp [occ]
  | succ k ih => simp only [occ]; have := ih (i + 1); split <;> omega

theorem occ_congr (f g : Nat → Int) (v i k : Nat) (h : ∀ j, i ≤ j → j < i + k → f j = g j) :
    occ f v i k = occ g v i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [occ, h i (Nat.le_refl _) (by omega)]
    rw [ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

theorem fill_eq (cnt b : Nat → Int) (k i v : Nat) :
    fill cnt b k i v = b v + occ cnt v i k := by
  induction k generalizing i b with
  | zero => simp [fill, occ]
  | succ k ih =>
    simp only [fill, occ, ih, upd]
    by_cases h : (cnt i).toNat = v
    · subst h; simp; omega
    · simp [Ne.symm h, h]

theorem zero_eq (b : Nat → Int) (k lo v : Nat) :
    zero b k lo v = if lo ≤ v ∧ v < lo + k then 0 else b v := by
  induction k generalizing lo b with
  | zero => simp [zero]; omega
  | succ k ih =>
    simp only [zero, ih, upd]
    by_cases h1 : v = lo
    · subst h1; simp
    · by_cases h2 : lo + 1 ≤ v ∧ v < lo + 1 + k
      · simp [h2, show lo ≤ v ∧ v < lo + (k + 1) by omega]
      · simp only [h2, ↓reduceIte, h1]
        rw [if_neg (by omega)]

theorem copy_eq (wp lab : Nat → Int) (k i j : Nat) :
    copy wp k i lab j = if i ≤ j ∧ j < i + k then wp j else lab j := by
  induction k generalizing i lab with
  | zero => simp [copy]; omega
  | succ k ih =>
    simp only [copy, ih, upd]
    by_cases h1 : j = i
    · subst h1; simp
    · by_cases h2 : i + 1 ≤ j ∧ j < i + 1 + k
      · simp [h2, show i ≤ j ∧ j < i + (k + 1) by omega]
      · simp only [h2, ↓reduceIte, h1]
        rw [if_neg (by omega)]

/-- `mash` stays below `2^15`. -/
theorem mash_lt (l i : Nat) : mash l i < 32768 := by
  unfold mash
  exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)

theorem rowCount_le (P : Par) (v : Nat) : rowCount P v ≤ 64 * P.wn := by
  unfold rowCount
  generalize P.wn = k
  have key : ∀ (f : Nat → Nat), (∀ i, f i ≤ 64) → ((List.range k).map f).sum ≤ 64 * k := by
    intro f hf
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append]; simp; have := hf k; omega
  exact key _ fun i => BitVec.toNat_cpop_le _

/-! ## The member loop -/

theorem members_spec (P : Par) (lab : Nat → Int) (k i : Nat) (count : Nat → Int) (mn mx : Nat) :
    let r := members P lab k i count mn mx
    (∀ j, (j < i ∨ i + k ≤ j) → r.1 j = count j) ∧
    (∀ j, i ≤ j → j < i + k → r.1 j = (rowCount P (lab j).toNat : Int)) ∧
    (∀ j, i ≤ j → j < i + k → r.2.1 ≤ rowCount P (lab j).toNat ∧ rowCount P (lab j).toNat ≤ r.2.2) ∧
    r.2.1 ≤ mn ∧ mx ≤ r.2.2 := by
  induction k generalizing i count mn mx with
  | zero => simp [members]; exact ⟨fun j h1 h2 => by omega, fun j h1 h2 => by omega⟩
  | succ k ih =>
    simp only [members]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) (upd count i (rowCount P (lab i).toNat))
      (min mn (rowCount P (lab i).toNat)) (max mx (rowCount P (lab i).toNat))
    refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_, by omega, by omega⟩
    · rw [h1 j (by omega), upd, if_neg (by omega)]
    · by_cases e : j = i
      · subst e; rw [h1 j (by omega), upd, if_pos rfl]
      · exact h2 j (by omega) (by omega)
    · by_cases e : j = i
      · subst e; omega
      · exact h3 j (by omega) (by omega)

/-! ## The group scan -/

/-- One step of the scan at a nonempty bucket, field by field. -/
theorem scanStep_eq (level : Int) (cell1 cell2 i : Nat) (st : Scan) (hb : st.bucket i ≠ 0) :
    scanStep level cell1 cell2 i st =
      { c1 := st.c1 + st.bucket i
        maxcell := if st.bucket i > st.maxcell then st.bucket i else st.maxcell
        bucket := upd st.bucket i st.c1
        ptn := if st.c1 + st.bucket i ≤ cell2 then upd st.ptn (st.c1 + st.bucket i - 1).toNat level
          else st.ptn
        active := if st.c1 ≠ cell1 then addElt st.active st.c1.toNat else st.active
        numcells := if st.c1 ≠ cell1 then st.numcells + 1 else st.numcells
        hint := if st.c1 ≠ cell1 ∧ st.bucket i = 1 then st.c1 else st.hint
        maxpos := if st.bucket i > st.maxcell then st.c1 else st.maxpos
        longcode := mash st.longcode (i + st.c1.toNat)
        posp := upd st.posp st.c1.toNat (st.c1 + st.bucket i - 1) } := by
  unfold scanStep
  have hsub : st.c1 + st.bucket i - st.c1 = st.bucket i := by omega
  simp only [hb, ↓reduceIte, hsub]
  by_cases h1 : st.bucket i > st.maxcell <;> by_cases h2 : st.c1 = (cell1 : Int) <;>
    by_cases h3 : st.c1 + st.bucket i ≤ cell2 <;> by_cases h4 : st.bucket i = 1 <;>
    simp only [h1, h3, ↓reduceIte] <;>
    simp only [h2, h4, ↓reduceIte, ne_eq, not_true, not_false_eq_true, and_true, and_false,
      true_and, false_and]

section scan

variable (n : Nat) (level : Int) (cnt : Nat → Int) (cell1 cell2 bmin bmax : Nat)

/-- The multiplicity of the count `v` in the cell. -/
def N (v : Nat) : Nat := occ cnt v cell1 (cell2 + 1 - cell1)
/-- The number of counts at least `v` in the cell. -/
def G (v : Nat) : Nat := occGe cnt v cell1 (cell2 + 1 - cell1)

structure ScanInv (i : Nat) (st : Scan) : Prop where
  c1_lo : (cell1 : Int) ≤ st.c1
  c1_sum : st.c1 + G cnt cell1 cell2 i = cell2 + 1
  todo : ∀ v, i ≤ v → v ≤ bmax → st.bucket v = N cnt cell1 cell2 v
  start : ∀ v, bmin ≤ v → v < i → 0 < N cnt cell1 cell2 v →
    (cell1 : Int) ≤ st.bucket v ∧ st.bucket v + N cnt cell1 cell2 v ≤ cell2 + 1
  cover : ∀ p : Int, cell1 ≤ p → p < st.c1 → ∃ v, bmin ≤ v ∧ v < i ∧ 0 < N cnt cell1 cell2 v ∧
    st.bucket v ≤ p ∧ p < st.bucket v + N cnt cell1 cell2 v
  max : (st.c1 = cell1 ∧ st.maxcell = -1) ∨
    (0 ≤ st.maxcell ∧ st.maxcell ≤ cell2 + 1 - cell1 ∧ (cell1 : Int) ≤ st.maxpos ∧ st.maxpos ≤ cell2)
  last : st.ptn (n - 1) ≤ level
  code : st.longcode < 32768

variable {n level cnt cell1 cell2 bmin bmax}

theorem G_step (i : Nat) : G cnt cell1 cell2 i = N cnt cell1 cell2 i + G cnt cell1 cell2 (i + 1) :=
  occGe_split _ _ _ _

/-- The facts the native step at bucket index `i` uses. -/
theorem ScanInv.visit {i : Nat} {st : Scan} (h : ScanInv n level cnt cell1 cell2 bmin bmax i st)
    (hi : i ≤ bmax) :
    st.bucket i = N cnt cell1 cell2 i ∧ (N cnt cell1 cell2 i ≤ cell2 + 1 - cell1) ∧
    (0 < N cnt cell1 cell2 i → st.c1 ≤ cell2 ∧ st.c1 + N cnt cell1 cell2 i ≤ cell2 + 1) := by
  have hb := h.todo i (Nat.le_refl _) hi
  have hg := G_step (cnt := cnt) (cell1 := cell1) (cell2 := cell2) i
  have hs := h.c1_sum
  exact ⟨hb, occ_le _ _ _ _, fun hp => ⟨by omega, by omega⟩⟩

theorem ScanInv.step {i : Nat} {st : Scan} (h : ScanInv n level cnt cell1 cell2 bmin bmax i st)
    (hlo : bmin ≤ i) (hi : i ≤ bmax) :
    ScanInv n level cnt cell1 cell2 bmin bmax (i + 1) (scanStep level cell1 cell2 i st) := by
  obtain ⟨hb, hNle, hpos⟩ := h.visit hi
  have hg := G_step (cnt := cnt) (cell1 := cell1) (cell2 := cell2) i
  by_cases hz : N cnt cell1 cell2 i = 0
  · have e : scanStep level cell1 cell2 i st = st := by
      simp [scanStep, hb, hz]
    rw [e]
    refine ⟨h.c1_lo, by have := h.c1_sum; omega, fun v hv1 hv2 => h.todo v (by omega) hv2,
      fun v hv1 hv2 hv3 => ?_, fun p hp1 hp2 => ?_, h.max, h.last, h.code⟩
    · by_cases e : v = i
      · subst e; omega
      · exact h.start v hv1 (by omega) hv3
    · obtain ⟨v, a, b, c, d, e⟩ := h.cover p hp1 hp2
      exact ⟨v, a, by omega, c, d, e⟩
  · obtain ⟨hp1, hp2⟩ := hpos (by omega)
    have hb0 : st.bucket i ≠ 0 := by rw [hb]; omega
    rw [scanStep_eq _ _ _ _ _ hb0]
    have hs := h.c1_sum
    have hc1 := h.c1_lo
    refine ⟨by simp only; omega, by simp only; omega, fun v hv1 hv2 => ?_, fun v hv1 hv2 hv3 => ?_,
      fun p hq1 hq2 => ?_, ?_, ?_, mash_lt _ _⟩
    · simp only [upd, if_neg (show v ≠ i by omega)]; exact h.todo v (by omega) hv2
    · simp only [upd]
      by_cases e : v = i
      · subst e; simp only [↓reduceIte]; omega
      · simp only [e, ↓reduceIte]; exact h.start v hv1 (by omega) hv3
    · simp only at hq2
      by_cases hq : p < st.c1
      · obtain ⟨v, a, b, c, d, e⟩ := h.cover p hq1 hq
        have hv : v ≠ i := fun e' => by subst e'; rw [h.todo v (Nat.le_refl _) (by omega)] at d; omega
        refine ⟨v, a, by omega, c, ?_⟩
        simp only [upd, if_neg hv]; exact ⟨d, e⟩
      · refine ⟨i, hlo, by omega, by omega, ?_⟩
        simp only [upd, ↓reduceIte]; rw [hb] at hq2; omega
    · right
      simp only
      rw [hb]
      by_cases hm : (N cnt cell1 cell2 i : Int) > st.maxcell
      · simp only [hm, ↓reduceIte]; omega
      · simp only [hm, ↓reduceIte]
        rcases h.max with ⟨-, hc⟩ | hr
        · omega
        · exact hr
    · simp only
      split
      · simp only [upd]; split
        · exact Int.le_refl _
        · exact h.last
      · exact h.last

theorem ScanInv.init (st : Scan) (hc1 : st.c1 = cell1) (hmc : st.maxcell = -1)
    (hb : ∀ v, bmin ≤ v → v ≤ bmax → st.bucket v = N cnt cell1 cell2 v)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (cnt j).toNat)
    (hlast : st.ptn (n - 1) ≤ level) (hcode : st.longcode < 32768) (hcell : cell1 ≤ cell2) :
    ScanInv n level cnt cell1 cell2 bmin bmax bmin st := by
  have hG : G cnt cell1 cell2 bmin = cell2 + 1 - cell1 :=
    occGe_all _ _ _ _ fun j h1 h2 => hcnt j h1 (by omega)
  refine ⟨by omega, ?_, hb, fun v h1 h2 => by omega, fun p h1 h2 => by omega, .inl ⟨hc1, hmc⟩,
    hlast, hcode⟩
  rw [hG, hc1]
  omega

/-- After the scan: the groups start inside the cell, cover it, and `maxpos` is in it. -/
theorem ScanInv.final {st : Scan} (h : ScanInv n level cnt cell1 cell2 bmin bmax (bmax + 1) st)
    (hcell : cell1 ≤ cell2) (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → (cnt j).toNat ≤ bmax) :
    st.c1 = cell2 + 1 ∧ (cell1 : Int) ≤ st.maxpos ∧ st.maxpos ≤ cell2 := by
  have hG : G cnt cell1 cell2 (bmax + 1) = 0 :=
    occGe_none _ _ _ _ fun j h1 h2 => Nat.lt_succ_of_le (hcnt j h1 (by omega))
  have hs := h.c1_sum
  rw [hG] at hs
  refine ⟨by omega, ?_⟩
  rcases h.max with ⟨hc, -⟩ | ⟨-, -, h1, h2⟩
  · omega
  · exact ⟨h1, h2⟩

/-! ## The placement -/

variable (n cnt cell1 cell2 bmin bmax) in
structure PlaceInv (S : Nat → Int) (i : Nat) (bucket wp : Nat → Int) : Prop where
  at_ : ∀ v, bmin ≤ v → v ≤ bmax → 0 < N cnt cell1 cell2 v →
    bucket v = S v + occ cnt v cell1 (i - cell1)
  written : ∀ p, cell1 ≤ p → p ≤ cell2 →
    (∃ v, bmin ≤ v ∧ v ≤ bmax ∧ 0 < N cnt cell1 cell2 v ∧ S v ≤ p ∧ (p : Int) < bucket v) →
    0 ≤ wp p ∧ wp p < n

theorem PlaceInv.init (S wp : Nat → Int) :
    PlaceInv n cnt cell1 cell2 bmin bmax S cell1 S wp :=
  ⟨fun v _ _ _ => by simp [occ], fun p _ _ ⟨v, _, _, _, h1, h2⟩ => by omega⟩

theorem PlaceInv.step {S : Nat → Int} {i : Nat} {bucket wp : Nat → Int} (lab : Nat → Int)
    (h : PlaceInv n cnt cell1 cell2 bmin bmax S i bucket wp) (hi1 : cell1 ≤ i) (hi2 : i ≤ cell2)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (cnt j).toNat ∧ (cnt j).toNat ≤ bmax)
    (hS : ∀ v, bmin ≤ v → v ≤ bmax → 0 < N cnt cell1 cell2 v →
      (cell1 : Int) ≤ S v ∧ S v + N cnt cell1 cell2 v ≤ cell2 + 1)
    (hlab : 0 ≤ lab i ∧ lab i < n) :
    (cell1 : Int) ≤ bucket (cnt i).toNat ∧ bucket (cnt i).toNat ≤ cell2 ∧
      PlaceInv n cnt cell1 cell2 bmin bmax S (i + 1)
        (upd bucket (cnt i).toNat (bucket (cnt i).toNat + 1))
        (upd wp (bucket (cnt i).toNat).toNat (lab i)) := by
  have hsplit := occ_append cnt (cnt i).toNat cell1 (i - cell1) (cell2 + 1 - i)
  rw [show i - cell1 + (cell2 + 1 - i) = cell2 + 1 - cell1 by omega,
    show cell1 + (i - cell1) = i by omega] at hsplit
  have hrest := occ_pos cnt i (cell2 + 1 - i) (by omega)
  have hnext : ∀ v, occ cnt v cell1 (i + 1 - cell1) =
      occ cnt v cell1 (i - cell1) + (if (cnt i).toNat = v then 1 else 0) := by
    intro v
    rw [show i + 1 - cell1 = (i - cell1) + 1 by omega, occ_append, show cell1 + (i - cell1) = i by omega]
    simp [occ]
  obtain ⟨hb1, hb2⟩ := hcnt i hi1 hi2
  generalize (cnt i).toNat = b at *
  have hNb : 0 < N cnt cell1 cell2 b := by unfold N; omega
  have hp := h.at_ b hb1 hb2 hNb
  obtain ⟨hS1, hS2⟩ := hS b hb1 hb2 hNb
  have hNdef : N cnt cell1 cell2 b = occ cnt b cell1 (cell2 + 1 - cell1) := rfl
  refine ⟨by omega, by omega, ⟨fun v hv1 hv2 hv3 => ?_, fun q hq1 hq2 hq => ?_⟩⟩
  · rw [hnext v]
    simp only [upd]
    by_cases e : v = b
    · subst e; simp only [↓reduceIte]; rw [hp]; simp; omega
    · simp only [e, ↓reduceIte, show ¬ b = v from fun e' => e e'.symm]
      rw [h.at_ v hv1 hv2 hv3]; simp
  · obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := hq
    simp only [upd]
    by_cases e : q = (bucket b).toNat
    · simp only [e, ↓reduceIte]; exact hlab
    · simp only [e, ↓reduceIte]
      apply h.written q hq1 hq2
      refine ⟨v, hv1, hv2, hv3, hv4, ?_⟩
      simp only [upd] at hv5
      by_cases e' : v = b
      · subst e'; simp only [↓reduceIte] at hv5
        have : (q : Int) ≠ bucket v := fun e'' => e (by omega)
        omega
      · simpa [e'] using hv5

theorem PlaceInv.final {S : Nat → Int} {bucket wp : Nat → Int}
    (h : PlaceInv n cnt cell1 cell2 bmin bmax S (cell2 + 1) bucket wp)
    (hcover : ∀ p : Int, cell1 ≤ p → p < cell2 + 1 → ∃ v, bmin ≤ v ∧ v < bmax + 1 ∧
      0 < N cnt cell1 cell2 v ∧ S v ≤ p ∧ p < S v + N cnt cell1 cell2 v) :
    ∀ p, cell1 ≤ p → p ≤ cell2 → 0 ≤ wp p ∧ wp p < n := by
  intro p h1 h2
  apply h.written p h1 h2
  obtain ⟨v, a, b, c, d, e⟩ := hcover p (by omega) (by omega)
  refine ⟨v, a, by omega, c, d, ?_⟩
  rw [h.at_ v a (by omega) c]
  exact e

end scan

end NautyVerified.Proofs.RefineCells
