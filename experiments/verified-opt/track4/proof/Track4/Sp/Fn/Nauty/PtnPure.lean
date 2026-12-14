import Track4.Sp.Lib.NautyTop

/-!
# `nauty()`: the pure facts of the `ptn` normalisation

With `defaultptn = FALSE`, `nauty()` sets `ptn[n-1] = 0` and then runs
`for (i = 0; i < n; ++i) if (ptn[i] != 0) ptn[i] = NAUTY_INFINITY; else ++numcells;`.
On the harness's `ptn` this gives HexGraphIso's `initPtn n nautyInfinity ends` and
`numcells = ends.length` (verbatim copies of the Clight `Proofs/Top/Ptn.lean` facts `normP`,
`zeros`, `ptn1` and `Proofs/Top/Nauty.lean`'s `part_facts`, a CompCert-dependent module).
-/

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Hex.GraphIso.Nauty hiding Search
open NautyVerified.Spec.SearchInf (nautyInfinity)
open Track4.Sp (arrInt)

/-- The initial partition's cell ends (Clight `part_facts`). -/
theorem nb_part_facts {n k : Nat} (G : Hex.GraphIso.Colored n k) (hn0 : 0 < n) :
    (initialPartition G).2.Pairwise (· < ·) ∧ (∀ e ∈ (initialPartition G).2, e < n) ∧
      n - 1 ∈ (initialPartition G).2 ∧ (initialPartition G).2.length ≤ n := by
  have hEnds := initialPartition_snd_eq G
  refine ⟨by rw [hEnds]; exact endsOf_pairwise _ 0, fun e he => ?_, ?_, ?_⟩
  · have h1 := endsOf_lt _ 0 e (hEnds ▸ he)
    have h2 := totalOf_classes G
    omega
  · have htotal := totalOf_classes G
    rw [hEnds]
    have hm := endsOf_last_mem ((List.range k).map (colorClass G)) 0 (by omega)
    rw [htotal] at hm
    simpa using hm
  · rw [← bcount_initPtn G]; exact bcount_le _ _ _

/-- `ptn` after the first `k` steps of the normalisation (Clight `normP`). -/
def nb_normP (h : Array Nat) (k : Nat) : Array Nat :=
  (List.range k).foldl (fun a j => if h[j]! ≠ 0 then a.set! j nautyInfinity else a) h

/-- The zeros among the first `k` entries (Clight `zeros`). -/
def nb_zeros (h : Array Nat) (k : Nat) : Nat := (List.range k).countP fun j => h[j]! = 0

theorem nb_normP_succ (h : Array Nat) (k : Nat) :
    nb_normP h (k + 1) = if h[k]! ≠ 0 then (nb_normP h k).set! k nautyInfinity else nb_normP h k := by
  simp [nb_normP, List.range_succ, List.foldl_append]

theorem nb_zeros_succ (h : Array Nat) (k : Nat) :
    nb_zeros h (k + 1) = nb_zeros h k + if h[k]! = 0 then 1 else 0 := by
  simp [nb_zeros, List.range_succ, List.countP_append]

theorem nb_normP_size (h : Array Nat) : ∀ k, (nb_normP h k).size = h.size
  | 0 => rfl
  | k + 1 => by
    rw [nb_normP_succ]; split
    · simp [nb_normP_size h k]
    · exact nb_normP_size h k

theorem nb_normP_get (h : Array Nat) : ∀ k j, j < h.size →
    (nb_normP h k)[j]! = if j < k ∧ h[j]! ≠ 0 then nautyInfinity else h[j]!
  | 0, j, _ => by simp [nb_normP]
  | k + 1, j, hj => by
    rw [nb_normP_succ]
    have ih := nb_normP_get h k j hj
    by_cases hk : h[k]! ≠ 0
    · rw [if_pos hk]
      by_cases hjk : j = k
      · subst hjk
        rw [Array.getElem!_set!_self _ _ _ (by rw [nb_normP_size]; exact hj)]
        simp [hk]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hjk), ih]
        by_cases hjk' : j < k
        · simp [hjk', show j < k + 1 by omega]
        · simp [hjk', show ¬ j < k + 1 by omega]
    · rw [if_neg hk, ih]
      by_cases hjk : j = k
      · subst hjk; simp at hk; simp [hk]
      · by_cases hjk' : j < k
        · simp [hjk', show j < k + 1 by omega]
        · simp [hjk', show ¬ j < k + 1 by omega]

theorem nb_zeros_le (h : Array Nat) : ∀ k, nb_zeros h k ≤ k
  | 0 => by simp [nb_zeros]
  | k + 1 => by rw [nb_zeros_succ]; have := nb_zeros_le h k; split <;> omega

/-- The harness's `ptn` with `ptn[n-1] = 0` written (Clight `ptn1`). -/
abbrev nb_ptn1 (n : Nat) (ends : List Nat) : Array Nat :=
  (Track4.Sp.NautyTop.harnessPtn n ends).set! (n - 1) 0

theorem nb_ptn1_size (n : Nat) (ends : List Nat) : (nb_ptn1 n ends).size = n := by
  simp [nb_ptn1, Track4.Sp.NautyTop.harnessPtn]

theorem nb_ptn1_get {n : Nat} {ends : List Nat} (hlast : n - 1 ∈ ends) {q : Nat} (hq : q < n) :
    (nb_ptn1 n ends)[q]! = if q ∈ ends then 0 else 1 := by
  by_cases hqe : q = n - 1
  · subst hqe
    rw [Array.getElem!_set!_self _ _ _ (by simp [Track4.Sp.NautyTop.harnessPtn]; omega), if_pos hlast]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hqe),
      getElem!_pos (Track4.Sp.NautyTop.harnessPtn n ends) q (by simp [Track4.Sp.NautyTop.harnessPtn]; omega)]
    simp [Track4.Sp.NautyTop.harnessPtn]

theorem nb_normP_ptn1 {n : Nat} {ends : List Nat} (hlast : n - 1 ∈ ends) :
    nb_normP (nb_ptn1 n ends) n = initPtn n nautyInfinity ends := by
  have hs1 : (nb_normP (nb_ptn1 n ends) n).size = n := by rw [nb_normP_size, nb_ptn1_size]
  have hs2 := size_initPtn n nautyInfinity ends
  apply Array.ext (by rw [hs1, hs2])
  intro i h1 h2
  rw [← getElem!_pos (nb_normP (nb_ptn1 n ends) n) i h1,
    ← getElem!_pos (initPtn n nautyInfinity ends) i h2,
    nb_normP_get _ n i (by rw [nb_ptn1_size]; omega), nb_ptn1_get hlast (by omega), getElem!_initPtn]
  rw [hs1] at h1
  by_cases hm : i ∈ ends
  · simp [hm, h1]
  · simp [hm, h1]

theorem nb_countP_mem_range {n : Nat} {ends : List Nat} (hsort : ends.Pairwise (· < ·))
    (hlt : ∀ e ∈ ends, e < n) :
    (List.range n).countP (fun j => decide (j ∈ ends)) = ends.length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.sublist (List.filter_sublist))
    (hsort.imp (fun h => Nat.ne_of_lt h))]
  intro a
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hlt a h, h⟩⟩

theorem nb_zeros_ptn1 {n : Nat} {ends : List Nat} (hsort : ends.Pairwise (· < ·))
    (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends) :
    nb_zeros (nb_ptn1 n ends) n = ends.length := by
  rw [nb_zeros, ← nb_countP_mem_range hsort hlt]
  apply List.countP_congr
  intro j hj
  rw [List.mem_range] at hj
  rw [nb_ptn1_get hlast hj]
  by_cases hm : j ∈ ends <;> simp [hm]

/-- The cell values after one more step of the normalisation, at a nonzero entry. -/
theorem nb_arrInt_normP_ne (h : Array Nat) {k : Nat} (hk : k < h.size) (hne : h[k]! ≠ 0) :
    Track4.upd (arrInt (nb_normP h k)) k (nautyInfinity : Int) = arrInt (nb_normP h (k + 1)) := by
  funext j
  rw [nb_normP_succ, if_pos hne]
  by_cases hj : j = k
  · subst hj
    simp only [Track4.upd, if_true, arrInt]
    rw [Array.getElem!_set!_self _ _ _ (by rw [nb_normP_size]; exact hk)]
  · simp only [Track4.upd, hj, if_false, arrInt]
    rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj)]

/-- At a zero entry the step changes nothing. -/
theorem nb_normP_eq (h : Array Nat) {k : Nat} (hz : h[k]! = 0) :
    nb_normP h (k + 1) = nb_normP h k := by
  rw [nb_normP_succ, if_neg (by simpa using hz)]

/-- The entry the loop reads at step `k` is the original one. -/
theorem nb_normP_at (h : Array Nat) {k : Nat} (hk : k < h.size) :
    (nb_normP h k)[k]! = h[k]! := by
  rw [nb_normP_get _ _ _ hk]; simp

end Track4.Sp.Fn.NautyBody
