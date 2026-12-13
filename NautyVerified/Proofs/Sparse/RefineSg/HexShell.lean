import NautyVerified.Proofs.Sparse.RefineSg.Model

/-!
# Knuth's shellsort sorts

`shellsort_spec`: on `[0, len)`, `shellsort x len` is a sorted permutation of `x`, and it
leaves `x` alone from `len` on. Each insertion of a pass is a sequence of swaps at the
pass's gap (`ins_swaps`), so every pass permutes `[0, len)`; the gaps `shellStart`
produces are `(3^k - 1) / 2`, so the last pass has gap 1, an insertion sort
(`pass1_sorted`).
-/

namespace NautyVerified.Sparse.RefineSg.Shell

open NautyVerified.Sparse.RefineSg

/-- The values on `[0, len)`. -/
def vals (x : Nat → Int) (len : Nat) : List Int := (List.range len).map x

theorem upd_eq {α : Type} (f : Nat → α) (i : Nat) (x : α) (j : Nat) :
    upd f i x j = if j = i then x else f j := rfl

theorem upd_ne' {α : Type} {f : Nat → α} {i j : Nat} {x : α} (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]

theorem swap_apply (x : Nat → Int) (p q k : Nat) :
    swap x p q k = if k = q then x p else if k = p then x q else x k := rfl

/-- The insertion of `v` (held at `j`) by swaps at gap `h`. -/
def swapsDown (h : Nat) (v : Int) : Nat → Nat → (Nat → Int) → Nat → Int
  | 0, _, x => x
  | f + 1, j, x => if j ≥ h ∧ x (j - h) > v then swapsDown h v f (j - h) (swap x j (j - h)) else x

theorem ins_swaps (h : Nat) (hh : 0 < h) (v : Int) :
    ∀ (f j : Nat) (y : Nat → Int),
      upd (shellShift h v f j y).2 (shellShift h v f j y).1 v = swapsDown h v f j (upd y j v)
  | 0, j, y => rfl
  | f + 1, j, y => by
    by_cases hj : j ≥ h
    · have hz : upd y j v (j - h) = y (j - h) := upd_ne' (by omega)
      simp only [shellShift, swapsDown, hz]
      by_cases hc : y (j - h) > v
      · simp only [hj, hc, and_self, ite_true]
        rw [ins_swaps h hh v f (j - h) (upd y j (y (j - h)))]
        congr 1
        funext k
        simp only [swap, upd_eq]
        by_cases h1 : k = j - h
        · subst h1; simp
        · by_cases h2 : k = j
          · subst h2; simp only [h1, ite_false, ite_true]; rw [if_neg fun e => h1 e.symm]
          · simp [h1, h2]
      · simp only [hc, and_false, ite_false]
    · simp only [shellShift, swapsDown, hj, false_and, ite_false]

/-! ## Permutations -/

/-- The transposition of `p` and `q`. -/
def tr (p q k : Nat) : Nat := if k = p then q else if k = q then p else k

theorem swap_eq (x : Nat → Int) (p q : Nat) : swap x p q = fun k => x (tr p q k) := by
  funext k
  simp only [swap, upd_eq, tr]
  by_cases h1 : k = q
  · subst h1; by_cases h2 : k = p
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : k = p
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem range_tr_perm {p q len : Nat} (hp : p < len) (hq : q < len) :
    ((List.range len).map (tr p q)).Perm (List.range len) := by
  have hinj : ∀ a b, tr p q a = tr p q b → a = b := by
    intro a b h; unfold tr at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
  refine (List.perm_ext_iff_of_nodup (List.Pairwise.map (tr p q) (fun a b hab e => hab (hinj a b e))
    List.nodup_range) List.nodup_range).2 fun a => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩; unfold tr; split <;> (try split) <;> omega
  · intro ha
    refine ⟨tr p q a, ?_, ?_⟩
    · unfold tr; split <;> (try split) <;> omega
    · unfold tr; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem vals_swap {x : Nat → Int} {p q len : Nat} (hp : p < len) (hq : q < len) :
    (vals (swap x p q) len).Perm (vals x len) := by
  unfold vals
  rw [swap_eq, show (List.range len).map (fun k => x (tr p q k)) =
    ((List.range len).map (tr p q)).map x by simp [List.map_map, Function.comp_def]]
  exact (range_tr_perm hp hq).map x

/-- `x` and `y` agree from `len` on, and permute each other on `[0, len)`. -/
structure PermOn (len : Nat) (x y : Nat → Int) : Prop where
  perm : (vals x len).Perm (vals y len)
  out : ∀ i, len ≤ i → x i = y i

theorem PermOn.refl (len : Nat) (x : Nat → Int) : PermOn len x x := ⟨List.Perm.refl _, fun _ _ => rfl⟩

theorem PermOn.trans {len : Nat} {x y z : Nat → Int} (a : PermOn len x y) (b : PermOn len y z) :
    PermOn len x z := ⟨a.perm.trans b.perm, fun i hi => (a.out i hi).trans (b.out i hi)⟩

theorem PermOn.swap {len : Nat} {x : Nat → Int} {p q : Nat} (hp : p < len) (hq : q < len) :
    PermOn len (swap x p q) x := by
  refine ⟨vals_swap hp hq, fun i hi => ?_⟩
  rw [swap_apply, if_neg (by omega), if_neg (by omega)]

theorem swapsDown_perm (h len : Nat) (v : Int) :
    ∀ (f j : Nat) (x : Nat → Int), j < len → PermOn len (swapsDown h v f j x) x
  | 0, _, x, _ => PermOn.refl _ _
  | f + 1, j, x, hj => by
    simp only [swapsDown]
    split
    · rename_i hc
      exact (swapsDown_perm h len v f (j - h) _ (by omega)).trans (PermOn.swap hj (by omega))
    · exact PermOn.refl _ _

theorem pass_perm (h len : Nat) (hh : 0 < h) :
    ∀ (f i : Nat) (x : Nat → Int), PermOn len (shellPass h len f i x) x
  | 0, _, x => PermOn.refl _ _
  | f + 1, i, x => by
    simp only [shellPass]
    split
    · rename_i hi
      have e : upd (shellShift h (x i) (i / h + 1) i x).2 (shellShift h (x i) (i / h + 1) i x).1 (x i) =
          swapsDown h (x i) (i / h + 1) i x := by
        rw [ins_swaps h hh]; congr 1; funext k; simp only [upd_eq]; split <;> simp_all
      rw [e]
      exact (pass_perm h len hh f (i + 1) _).trans (swapsDown_perm h len (x i) _ i x hi)
    · exact PermOn.refl _ _

/-! ## The last pass sorts -/

/-- `x` is sorted on `[0, hi)`. -/
def SortedTo (x : Nat → Int) (hi : Nat) : Prop := ∀ a b, a < b → b < hi → x a ≤ x b

/-- The insertion of `v` into the sorted `[0, i)`, with the hole at `j`. -/
theorem swaps1_sorted (v : Int) (i : Nat) :
    ∀ (f j : Nat) (x : Nat → Int), j ≤ i → j ≤ f → x j = v →
      (∀ a b, a < b → b ≤ i → a ≠ j → b ≠ j → x a ≤ x b) → (∀ b, j < b → b ≤ i → v < x b) →
      SortedTo (swapsDown 1 v f j x) (i + 1)
  | f, j, x, hji, hf, hxj, hs, hgt => by
    cases f with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      intro a b hab hb
      simp only [swapsDown]
      by_cases ha : a = 0
      · subst ha; rw [hxj]; exact Int.le_of_lt (hgt b hab (by omega))
      · exact hs a b hab (by omega) ha (by omega)
    | succ f =>
      simp only [swapsDown]
      split
      · rename_i hc
        refine swaps1_sorted v i f (j - 1) _ (by omega) (by omega) ?_ ?_ ?_
        · rw [swap_apply, if_pos rfl]; exact hxj
        · intro a b hab hb ha hbj
          rw [swap_apply, swap_apply, if_neg ha, if_neg hbj]
          by_cases ha' : a = j
          · rw [if_pos ha', if_neg (by omega : b ≠ j)]
            exact hs (j - 1) b (by omega) hb (by omega) (by omega)
          · by_cases hb' : b = j
            · rw [if_neg ha', if_pos hb']
              exact hs a (j - 1) (by omega) (by omega) ha' (by omega)
            · rw [if_neg ha', if_neg hb']; exact hs a b hab hb ha' hb'
        · intro b hb hbi
          rw [swap_apply, if_neg (by omega)]
          by_cases hbj : b = j
          · rw [if_pos hbj]; exact hc.2
          · rw [if_neg hbj]; exact hgt b (by omega) hbi
      · rename_i hc
        intro a b hab hb
        by_cases ha : a = j
        · subst ha; rw [hxj]; exact Int.le_of_lt (hgt b hab (by omega))
        · by_cases hbj : b = j
          · subst hbj
            rw [hxj]
            have hj1 : 1 ≤ b := by omega
            have hle : x (b - 1) ≤ v := by
              have : ¬ x (b - 1) > v := fun h => hc ⟨hj1, h⟩
              omega
            by_cases ha1 : a = b - 1
            · subst ha1; exact hle
            · exact Int.le_trans (hs a (b - 1) (by omega) (by omega) ha (by omega)) hle
          · exact hs a b hab (by omega) ha hbj

theorem pass1_sorted (len : Nat) :
    ∀ (f i : Nat) (x : Nat → Int), 1 ≤ i → len ≤ i + f → SortedTo x i →
      SortedTo (shellPass 1 len f i x) len
  | 0, i, x, _, hf, hs => by
    simp only [shellPass]; intro a b hab hb; exact hs a b hab (by omega)
  | f + 1, i, x, hi1, hf, hs => by
    simp only [shellPass]
    split
    · rename_i hi
      have e : upd (shellShift 1 (x i) (i / 1 + 1) i x).2 (shellShift 1 (x i) (i / 1 + 1) i x).1 (x i) =
          swapsDown 1 (x i) (i / 1 + 1) i x := by
        rw [ins_swaps 1 (by decide)]; congr 1; funext k; simp only [upd_eq]; split <;> simp_all
      rw [e]
      refine pass1_sorted len f (i + 1) _ (by omega) (by omega) ?_
      exact swaps1_sorted (x i) i (i / 1 + 1) i x (Nat.le_refl _) (by simp) rfl
        (fun a b hab hb _ hbi => hs a b hab (by omega)) (fun b hb hbi => by omega)
    · intro a b hab hb; exact hs a b hab (by omega)

/-! ## The gaps -/

/-- The gaps `(3^k - 1) / 2`, `k ≥ 1`: `1, 4, 13, ...`. -/
def Gap : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * Gap k + 1

theorem gap_div (k : Nat) : Gap (k + 1) / 3 = Gap k := by simp only [Gap]; omega

theorem gap_ge (k : Nat) : k + 1 ≤ Gap k := by
  induction k with
  | zero => simp [Gap]
  | succ k ih => simp only [Gap]; omega

theorem start_gap (len : Nat) : ∀ (f k : Nat), ∃ k', shellStart len f (Gap k) = Gap k' ∧ k' ≤ k + f
  | 0, k => ⟨k, rfl, by omega⟩
  | f + 1, k => by
    simp only [shellStart]
    split
    · obtain ⟨k', e, h1⟩ := start_gap len f (k + 1)
      exact ⟨k', by rw [show 3 * Gap k + 1 = Gap (k + 1) from rfl, e], by omega⟩
    · exact ⟨k, rfl, by omega⟩

/-- The passes from the gap `Gap k` with fuel above `k`: a permutation followed by the
gap-1 pass. -/
theorem passes_gap (len : Nat) :
    ∀ (k f : Nat) (x : Nat → Int), k < f → ∃ y, PermOn len y x ∧
      shellPasses len f (Gap k) x = shellPass 1 len len 1 y
  | 0, f + 1, x, _ => by
    refine ⟨x, PermOn.refl _ _, ?_⟩
    rw [show Gap 0 = 1 from rfl]
    cases f <;> simp [shellPasses]
  | k + 1, f + 1, x, hk => by
    have hg : Gap (k + 1) > 0 := by simp only [Gap]; omega
    simp only [shellPasses, hg, ite_true, gap_div]
    obtain ⟨y, hy, e⟩ := passes_gap len k f _ (by omega)
    exact ⟨y, hy.trans (pass_perm _ len hg _ _ _), e⟩

theorem pairwise_vals {x : Nat → Int} (len : Nat) (h : SortedTo x len) :
    (vals x len).Pairwise (· ≤ ·) := by
  induction len with
  | zero => simp [vals]
  | succ len ih =>
    unfold vals
    rw [List.range_succ, List.map_append, List.pairwise_append]
    refine ⟨ih fun a b hab hb => h a b hab (by omega), by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_range, List.mem_singleton] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact h a' b' (by omega) (by omega)

theorem shellsort_spec (x : Nat → Int) (len : Nat) :
    (vals (shellsort x len) len).Perm (vals x len) ∧
    (vals (shellsort x len) len).Pairwise (· ≤ ·) ∧
    ∀ i, len ≤ i → shellsort x len i = x i := by
  obtain ⟨k, e, hk⟩ := start_gap len len 0
  obtain ⟨y, hy, ey⟩ := passes_gap len k (len + 1) x (by omega)
  have hs : shellsort x len = shellPass 1 len len 1 y := by
    have e' : shellStart len len 1 = Gap k := e
    unfold shellsort; rw [e', ey]
  have hp := (pass_perm 1 len (by decide) len 1 y).trans hy
  rw [hs]
  refine ⟨hp.perm, ?_, hp.out⟩
  by_cases hl : len = 0
  · subst hl; simp [vals]
  · exact pairwise_vals len (pass1_sorted len len 1 y (Nat.le_refl _) (by omega)
      (fun a b hab hb => by omega))

end NautyVerified.Sparse.RefineSg.Shell
