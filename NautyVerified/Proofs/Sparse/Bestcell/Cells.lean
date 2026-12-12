import NautyVerified.Proofs.Sparse.Bestcell.Model
import NautyVerified.Spec.Fmptn

/-!
# Facts about `cells` and the joins

`cellRun_fuel`: the scan needs only `n - first` more steps (`cellStep`
moves past the cell it reads). `Good`: what the scan keeps true of its state
when `lab` is injective: the indices are `n` or a cell's index, positions not
yet scanned still hold `n`, and at most `first / 2` cells are found (each
nontrivial cell has two positions), so `START` and `SIZE` (`work1` and
`work1 + n/2`) do not overlap. `joins_zero`: from all-zero hits, `joins`
leaves all-zero hits (its second pass clears every entry the first pass
raised).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open Hex.GraphIso.Nauty (cellEnd)
open Hex.GraphIso.Nauty.Sparse

theorem get_set (a : Array Nat) (i x j : Nat) :
    (a.set! i x)[j]! = if i = j ∧ i < a.size then x else a[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · rw [getElem!_pos _ j (by simpa using hj), Array.getElem_setIfInBounds hj, getElem!_pos a j hj]
    by_cases h : i = j
    · subst h; simp [hj]
    · simp [h]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg a j hj]
    split
    · omega
    · rfl

theorem size_set (a : Array Nat) (i x : Nat) : (a.set! i x).size = a.size := by
  simp [Array.set!_eq_setIfInBounds]

/-! ## The cell scan -/

theorem mark_size (lab : Array Nat) (idx : Nat) : ∀ (l : List Nat) (a : Array Nat),
    (mark lab idx a l).size = a.size
  | [], _ => rfl
  | j :: l, a => by
    simp only [mark, List.foldl_cons] at *
    rw [show List.foldl (fun a j => a.set! lab[j]! idx) (a.set! lab[j]! idx) l =
      mark lab idx (a.set! lab[j]! idx) l from rfl, mark_size lab idx l, size_set]

theorem mark_get (lab : Array Nat) (idx : Nat) : ∀ (l : List Nat) (a : Array Nat) (v : Nat),
    v < a.size → (mark lab idx a l)[v]! = if ∃ j ∈ l, lab[j]! = v then idx else a[v]!
  | [], a, v, _ => by simp [mark]
  | j :: l, a, v, hv => by
    rw [show mark lab idx a (j :: l) = mark lab idx (a.set! lab[j]! idx) l from rfl,
      mark_get lab idx l _ v (by rw [size_set]; exact hv), get_set]
    by_cases h1 : ∃ j' ∈ l, lab[j']! = v
    · rw [ite_eq_left h1, ite_eq_left (by obtain ⟨j', hj', he⟩ := h1; exact ⟨j', .tail _ hj', he⟩)]
    · rw [ite_eq_right h1]
      by_cases h2 : lab[j]! = v
      · rw [ite_eq_left ⟨h2, by omega⟩, ite_eq_left ⟨j, .head _, h2⟩]
      · rw [ite_eq_right (fun h => h2 h.1), ite_eq_right]
        rintro ⟨j', hj', he⟩
        cases hj' with
        | head => exact h2 he
        | tail _ h => exact h1 ⟨j', h, he⟩

theorem cellEnd_eq {ptn : Array Nat} {level n i : Nat} (hs : ptn.size = n) (hi : i < n)
    (hlast : ptn[n - 1]! ≤ level) (hp : ptn[i]! ≤ level) : cellEnd ptn level i = i := by
  have sp := Spec.cellEnd_spec hs hi hlast
  rcases Nat.lt_or_ge i (cellEnd ptn level i) with h | h
  · have := sp.2.2.2 i (Nat.le_refl _) h; omega
  · omega

theorem cellEnd_gt {ptn : Array Nat} {level n i : Nat} (hs : ptn.size = n) (hi : i < n)
    (hlast : ptn[n - 1]! ≤ level) (hp : level < ptn[i]!) : i < cellEnd ptn level i := by
  have sp := Spec.cellEnd_spec hs hi hlast
  rcases Nat.lt_or_ge i (cellEnd ptn level i) with h | h
  · exact h
  · have : cellEnd ptn level i = i := by omega
    have h3 := sp.2.2.1
    rw [this] at h3
    omega

theorem cellStep_first {ptn : Array Nat} {level n : Nat} (lab : Array Nat) (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) {s : Cells} (hf : s.first < n) :
    s.first < (cellStep lab ptn level s).first := by
  have sp := Spec.cellEnd_spec hs hf hlast
  unfold cellStep
  split <;> (simp only; omega)

theorem cellRun_succ {n : Nat} {lab ptn : Array Nat} {level : Nat} {s : Cells} (k : Nat)
    (h : s.first < n) : cellRun n lab ptn level (k + 1) s = cellRun n lab ptn level k (cellStep lab ptn level s) := by
  simp [cellRun, show ¬ n ≤ s.first by omega]

/-- With fuel at least `n - first`, the scan's result does not depend on the fuel. -/
theorem cellRun_fuel {n : Nat} {lab ptn : Array Nat} {level : Nat} (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) :
    ∀ (k k' : Nat) (s : Cells), n - s.first ≤ k → n - s.first ≤ k' →
      cellRun n lab ptn level k s = cellRun n lab ptn level k' s
  | k, k', s, hk, hk' => by
    by_cases hf : n ≤ s.first
    · rw [cellRun_stop hf, cellRun_stop hf]
    · obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, k' = b + 1 := ⟨k' - 1, by omega⟩
      have h1 := cellStep_first lab hs hlast (s := s) (by omega)
      rw [cellRun_succ a (by omega), cellRun_succ b (by omega)]
      exact cellRun_fuel hs hlast a b _ (by omega) (by omega)
termination_by k => k

/-- The scan's state, as `bestcell_sg` keeps it. -/
structure Good (n : Nat) (lab : Array Nat) (s : Cells) : Prop where
  nsize : s.nntcell.size = n
  sizes : s.sizes.size = s.starts.size
  half : 2 * s.starts.size ≤ s.first
  fle : s.first ≤ n
  startLt : ∀ k < s.starts.size, s.starts[k]! < n
  sizeLe : ∀ k < s.starts.size, s.sizes[k]! ≤ n
  idx : ∀ v < n, s.nntcell[v]! = n ∨ s.nntcell[v]! < s.starts.size
  rest : ∀ p, s.first ≤ p → p < n → s.nntcell[lab[p]!]! = n

theorem good_start {n : Nat} {lab : Array Nat} (hls : ∀ j < n, lab[j]! < n) :
    Good n lab ⟨#[], #[], Array.replicate n n, 0⟩ where
  nsize := by simp
  sizes := rfl
  half := by simp
  fle := Nat.zero_le _
  startLt := fun k hk => by simp at hk
  sizeLe := fun k hk => by simp at hk
  idx := fun v hv => .inl (by simp [hv])
  rest := fun p _ hp => by simp [hls p hp]

theorem push_get (a : Array Nat) (x k : Nat) :
    (a.push x)[k]! = if k < a.size then a[k]! else if k = a.size then x else 0 := by
  by_cases h1 : k < a.size
  · rw [ite_eq_left h1, getElem!_pos _ k (by simp; omega), getElem!_pos a k h1, Array.getElem_push_lt h1]
  · rw [ite_eq_right h1]
    by_cases h2 : k = a.size
    · subst h2; rw [ite_eq_left rfl, getElem!_pos _ _ (by simp), Array.getElem_push_eq]
    · rw [ite_eq_right h2, getElem!_neg _ k (by simp; omega)]; rfl

section
variable {n : Nat} {lab ptn : Array Nat} {level : Nat}

theorem cellStep_single {s : Cells} (hs : ptn.size = n) (hf : s.first < n)
    (hlast : ptn[n - 1]! ≤ level) (hp : ptn[s.first]! ≤ level) :
    cellStep lab ptn level s = ⟨s.starts, s.sizes, s.nntcell, s.first + 1⟩ := by
  unfold cellStep
  rw [cellEnd_eq hs hf hlast hp, ite_eq_right (Nat.lt_irrefl _)]

theorem cellStep_nontriv {s : Cells} (hs : ptn.size = n) (hf : s.first < n)
    (hlast : ptn[n - 1]! ≤ level) (hp : level < ptn[s.first]!) :
    cellStep lab ptn level s = ⟨s.starts.push s.first,
      s.sizes.push (cellEnd ptn level s.first - s.first + 1),
      mark lab s.starts.size s.nntcell
        (List.range' s.first (cellEnd ptn level s.first + 1 - s.first)),
      cellEnd ptn level s.first + 1⟩ := by
  unfold cellStep
  rw [ite_eq_left (cellEnd_gt hs hf hlast hp)]

theorem good_single {s : Cells} (h : Good n lab s) (hs : ptn.size = n) (hf : s.first < n)
    (hlast : ptn[n - 1]! ≤ level) (hp : ptn[s.first]! ≤ level) :
    Good n lab (cellStep lab ptn level s) := by
  rw [cellStep_single hs hf hlast hp]
  exact { h with
    half := by have := h.half; simp only; omega
    fle := by simp only; omega
    rest := fun p hp1 hp2 => h.rest p (by simp only at hp1; omega) hp2 }

theorem good_nontriv {s : Cells} (h : Good n lab s) (hs : ptn.size = n) (hf : s.first < n)
    (hlast : ptn[n - 1]! ≤ level) (hp : level < ptn[s.first]!)
    (hls : ∀ j < n, lab[j]! < n) (hinj : ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b) :
    Good n lab (cellStep lab ptn level s) := by
  have sp := Spec.cellEnd_spec hs hf hlast
  have hgt := cellEnd_gt hs hf hlast hp
  rw [cellStep_nontriv hs hf hlast hp]
  have hsz := h.sizes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; rw [mark_size]; exact h.nsize
  · simp [hsz]
  · simp only [Array.size_push]; have := h.half; omega
  · simp only; omega
  · intro k hk
    simp only [Array.size_push] at hk ⊢
    rw [push_get]
    split
    · exact h.startLt k ‹_›
    · rw [ite_eq_left (by omega)]; exact hf
  · intro k hk
    simp only [Array.size_push] at hk ⊢
    rw [push_get, hsz]
    split
    · exact h.sizeLe k ‹_›
    · rw [ite_eq_left (by omega)]; omega
  · intro v hv
    simp only [Array.size_push]
    rw [mark_get _ _ _ _ _ (by rw [h.nsize]; exact hv)]
    split
    · exact .inr (by omega)
    · rcases h.idx v hv with h1 | h1
      · exact .inl h1
      · exact .inr (by omega)
  · intro p hp1 hp2
    simp only at hp1 ⊢
    have hl := h.nsize
    rw [mark_get _ _ _ _ _ ?_, ite_eq_right]
    · exact h.rest p (by omega) hp2
    · rintro ⟨j, hj, he⟩
      rw [List.mem_range'_1] at hj
      have := hinj j p (by omega) hp2 he
      omega
    · rw [hl]; exact hls p hp2

end

/-! ## The joins -/

section
variable {n : Nat} (g : Graph n) (nntcell sizes : Array Nat)

theorem hit_fold : ∀ (L : List Nat) (h : Array Nat),
    (L.foldl (hitStep g nntcell) h).size = h.size ∧
    (∀ k : Nat, (L.foldl (hitStep g nntcell) h)[k]! ≤ h[k]! + L.length) ∧
    (∀ k : Nat, (L.foldl (hitStep g nntcell) h)[k]! ≠ h[k]! →
      ∃ j ∈ L, nntcell[g.neighbor j]! = k ∧ k ≠ n)
  | [], h => ⟨rfl, fun _ => by simp, fun _ h' => absurd rfl h'⟩
  | j :: L, h => by
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3⟩ := hit_fold L (hitStep g nntcell h j)
    have e1 : (hitStep g nntcell h j).size = h.size := by
      unfold hitStep; split <;> simp [size_set]
    have e2 : ∀ k, (hitStep g nntcell h j)[k]! ≤ h[k]! + 1 := fun k => by
      unfold hitStep; split
      · rw [get_set]; split
        · rename_i hk; rw [hk.1]; omega
        · omega
      · omega
    have e3 : ∀ k, (hitStep g nntcell h j)[k]! ≠ h[k]! → nntcell[g.neighbor j]! = k ∧ k ≠ n :=
      fun k hk => by
        unfold hitStep at hk; split at hk
        · rw [get_set] at hk; split at hk
          · rename_i hne hk'
            exact ⟨hk'.1, by rw [← hk'.1]; simpa using hne⟩
          · exact absurd rfl hk
        · exact absurd rfl hk
    refine ⟨by rw [h1, e1], fun k => ?_, fun k hk => ?_⟩
    · have := h2 k; have := e2 k; omega
    · by_cases hk' : (L.foldl (hitStep g nntcell) (hitStep g nntcell h j))[k]! =
          (hitStep g nntcell h j)[k]!
      · rw [hk'] at hk
        obtain ⟨a, b⟩ := e3 k hk
        exact ⟨j, .head _, a, b⟩
      · obtain ⟨j', hj', a, b⟩ := h3 k hk'
        exact ⟨j', .tail _ hj', a, b⟩

theorem count_fold : ∀ (L : List Nat) (h : Array Nat) (c : Nat),
    (∀ k : Nat, h[k]! ≠ 0 → ∃ j ∈ L, nntcell[g.neighbor j]! = k ∧ k ≠ n) →
    (L.foldl (countStep g nntcell sizes) (h, c)).1.size = h.size ∧
    (∀ k : Nat, (L.foldl (countStep g nntcell sizes) (h, c)).1[k]! = 0) ∧
    (L.foldl (countStep g nntcell sizes) (h, c)).2 ≤ c + L.length
  | [], h, c, hyp => by
    refine ⟨rfl, fun k => Classical.byContradiction fun hk => ?_, by simp⟩
    obtain ⟨j, hj, -⟩ := hyp k hk
    cases hj
  | j :: L, h, c, hyp => by
    rw [List.foldl_cons, List.length_cons]
    by_cases hv : (nntcell[g.neighbor j]! != n) = true
    · obtain ⟨c', e, hc'⟩ : ∃ c', countStep g nntcell sizes (h, c) j =
          (h.set! nntcell[g.neighbor j]! 0, c') ∧ c' ≤ c + 1 := by
        refine ⟨if h[nntcell[g.neighbor j]!]! > 0 && h[nntcell[g.neighbor j]!]! <
            sizes[nntcell[g.neighbor j]!]! then c + 1 else c, by simp only [countStep, hv, ite_true], ?_⟩
        split <;> omega
      rw [e]
      obtain ⟨h1, h2, h3⟩ := count_fold L (h.set! nntcell[g.neighbor j]! 0) c' (fun k hk => by
        rw [get_set] at hk
        split at hk
        · exact absurd rfl hk
        · rename_i hn
          obtain ⟨j', hj', a, b⟩ := hyp k hk
          cases hj' with
          | head =>
            exfalso
            apply hk
            rw [getElem!_neg h k (by intro hlt; exact hn ⟨a, a ▸ hlt⟩)]
            rfl
          | tail _ hm => exact ⟨j', hm, a, b⟩)
      exact ⟨by rw [h1, size_set], h2, by omega⟩
    · have e : countStep g nntcell sizes (h, c) j = (h, c) := by
        simp only [countStep, hv, Bool.false_eq_true, ite_false]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := count_fold L h c (fun k hk => by
        obtain ⟨j', hj', a, b⟩ := hyp k hk
        cases hj' with
        | head => exact absurd (by rw [a]; simpa using b) hv
        | tail _ hm => exact ⟨j', hm, a, b⟩)
      exact ⟨h1, h2, by omega⟩

theorem count_bound : ∀ (L : List Nat) (h : Array Nat) (c : Nat),
    (L.foldl (countStep g nntcell sizes) (h, c)).1.size = h.size ∧
    (∀ k : Nat, (L.foldl (countStep g nntcell sizes) (h, c)).1[k]! ≤ h[k]!) ∧
    (L.foldl (countStep g nntcell sizes) (h, c)).2 ≤ c + L.length
  | [], h, c => ⟨rfl, fun _ => Nat.le_refl _, by simp⟩
  | j :: L, h, c => by
    rw [List.foldl_cons, List.length_cons]
    by_cases hv : (nntcell[g.neighbor j]! != n) = true
    · obtain ⟨c', e, hc'⟩ : ∃ c', countStep g nntcell sizes (h, c) j =
          (h.set! nntcell[g.neighbor j]! 0, c') ∧ c' ≤ c + 1 := by
        refine ⟨if h[nntcell[g.neighbor j]!]! > 0 && h[nntcell[g.neighbor j]!]! <
            sizes[nntcell[g.neighbor j]!]! then c + 1 else c, by simp only [countStep, hv, ite_true], ?_⟩
        split <;> omega
      rw [e]
      obtain ⟨h1, h2, h3⟩ := count_bound L (h.set! nntcell[g.neighbor j]! 0) c'
      refine ⟨by rw [h1, size_set], fun k => ?_, by omega⟩
      have := h2 k
      rw [get_set] at this
      split at this <;> omega
    · have e : countStep g nntcell sizes (h, c) j = (h, c) := by
        simp only [countStep, hv, Bool.false_eq_true, ite_false]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := count_bound L h c
      exact ⟨h1, h2, by omega⟩

/-- `joins` from all-zero hits leaves them all zero, with at most a row's count. -/
theorem joins_zero {h : Array Nat} (hz : ∀ k : Nat, h[k]! = 0) (v : Nat) :
    (joins g nntcell sizes h v).1.size = h.size ∧ (∀ k : Nat, (joins g nntcell sizes h v).1[k]! = 0) ∧
      (joins g nntcell sizes h v).2 ≤ (row g v).length := by
  obtain ⟨h1, -, h3⟩ := hit_fold g nntcell (row g v) h
  obtain ⟨c1, c2, c3⟩ := count_fold g nntcell sizes (row g v) _ 0 fun k hk =>
    h3 k (by rw [hz k]; exact hk)
  exact ⟨by unfold joins; rw [c1, h1], c2, by unfold joins; omega⟩

end

/-- All-zero hits of size `S`. -/
def Zero (S : Nat) (h : Array Nat) : Prop := h.size = S ∧ ∀ k : Nat, h[k]! = 0

theorem zero_pick {n : Nat} (g : Graph n) (lab : Array Nat) (c : Cells) :
    ∀ (L : List Nat) (s : Array Nat × Nat × Nat), Zero c.starts.size s.1 →
      Zero c.starts.size (L.foldl (pick g lab c) s).1
  | [], _, h => h
  | i :: L, s, h => by
    simp only [List.foldl_cons]
    apply zero_pick g lab c L
    obtain ⟨a, b, -⟩ := joins_zero g c.nntcell c.sizes h.2 lab[c.starts[i]!]!
    exact ⟨by simp only [pick]; rw [a, h.1], b⟩

theorem zero_init (S : Nat) : Zero S (Array.replicate S 0) :=
  ⟨by simp, fun k => by
    by_cases hk : k < S
    · simp [hk]
    · rw [getElem!_neg _ k (by simpa using hk)]; rfl⟩


/-! ## The joins with a list of the cells hit

`bestcell_sg` lists the cells a row hits as it counts them (`hitL`: a cell
joins the list on its first hit) and then visits only the listed cells
(`listStep`). `list_joins`: from all-zero hits this is `joins`. The list is
`dd` of the row's cells (first occurrences, in order), and the second pass
of `joins` reads a cell only at its first occurrence, its hits being cleared
then (`cstep_dd`). -/

/-- `bestcell_sg`'s first pass: count a hit, and list the cell on its first hit. -/
def hitL {n : Nat} (g : Graph n) (nntcell : Array Nat) (s : Array Nat × List Nat) (j : Nat) :
    Array Nat × List Nat :=
  if nntcell[g.neighbor j]! != n then
    (s.1.set! nntcell[g.neighbor j]! (s.1[nntcell[g.neighbor j]!]! + 1),
      if s.1[nntcell[g.neighbor j]!]! = 0 then s.2 ++ [nntcell[g.neighbor j]!] else s.2)
  else s

/-- `bestcell_sg`'s second pass over a listed cell `k`. -/
def listStep (sizes : Array Nat) (s : Array Nat × Nat) (k : Nat) : Array Nat × Nat :=
  (s.1.set! k 0, if s.1[k]! < sizes[k]! then s.2 + 1 else s.2)

/-- `countStep` on a cell. -/
def cstep (sizes : Array Nat) (s : Array Nat × Nat) (k : Nat) : Array Nat × Nat :=
  (s.1.set! k 0, if s.1[k]! > 0 && s.1[k]! < sizes[k]! then s.2 + 1 else s.2)

/-- The first occurrences, in order. -/
def dd : List Nat → List Nat
  | [] => []
  | k :: r => k :: (dd r).filter (fun x => x != k)

/-- The cells (other than `n`) of the edges `R`. -/
def rowCells {n : Nat} (g : Graph n) (nntcell : Array Nat) (R : List Nat) : List Nat :=
  (R.map fun j => nntcell[g.neighbor j]!).filter fun k => k != n

theorem mem_dd : ∀ (l : List Nat) (x : Nat), x ∈ dd l ↔ x ∈ l
  | [], _ => by simp [dd]
  | k :: r, x => by
    simp only [dd, List.mem_cons, List.mem_filter, mem_dd r x, bne_iff_ne, ne_eq]
    by_cases h : x = k <;> simp [h]

theorem nodup_dd : ∀ l : List Nat, (dd l).Nodup
  | [] => List.nodup_nil
  | k :: r => by
    rw [dd, List.nodup_cons]
    refine ⟨by simp [List.mem_filter], ?_⟩
    exact (nodup_dd r).sublist List.filter_sublist

theorem set_self (a : Array Nat) (k v : Nat) (h : a[k]! = v) : a.set! k v = a := by
  apply Array.ext (by rw [size_set])
  intro i h1 h2
  have := get_set a k v i
  rw [getElem!_pos _ i h1, getElem!_pos a i h2] at this
  rw [this]
  split
  · rename_i hk; obtain ⟨rfl, hk⟩ := hk; rw [← h, getElem!_pos a _ hk]
  · rfl

section
variable {n : Nat} (g : Graph n) (nntcell sizes : Array Nat)

theorem hitL_fst : ∀ (R : List Nat) (s : Array Nat × List Nat),
    (R.foldl (hitL g nntcell) s).1 = R.foldl (hitStep g nntcell) s.1
  | [], _ => rfl
  | j :: R, s => by
    simp only [List.foldl_cons]
    rw [hitL_fst R]
    congr 1
    unfold hitL hitStep
    split <;> rfl

theorem hitL_snd : ∀ (R : List Nat) (H : Array Nat) (L : List Nat),
    (∀ k ∈ rowCells g nntcell R, k < H.size) → (∀ k < H.size, (H[k]! = 0 ↔ k ∉ L)) →
    (R.foldl (hitL g nntcell) (H, L)).2 = L ++ (dd (rowCells g nntcell R)).filter (fun x => decide (x ∉ L)) ∧
    (∀ k < H.size, ((R.foldl (hitL g nntcell) (H, L)).1[k]! = 0 ↔ k ∉ (R.foldl (hitL g nntcell) (H, L)).2))
  | [], H, L, _, hi => by simp [rowCells, dd]; exact hi
  | j :: R, H, L, hb, hi => by
    simp only [List.foldl_cons]
    by_cases hv : (nntcell[g.neighbor j]! != n) = true
    · have e1 : rowCells g nntcell (j :: R) = nntcell[g.neighbor j]! :: rowCells g nntcell R := by
        simp [rowCells, List.filter_cons, hv]
      obtain ⟨k, hk⟩ : ∃ k, k = nntcell[g.neighbor j]! := ⟨_, rfl⟩
      rw [← hk] at e1 hv
      have hkb : k < H.size := hb k (by rw [e1]; exact .head _)
      have hb' : ∀ k' ∈ rowCells g nntcell R, k' < H.size := fun k' h => hb k' (by rw [e1]; exact .tail _ h)
      have es : hitL g nntcell (H, L) j =
          (H.set! k (H[k]! + 1), if H[k]! = 0 then L ++ [k] else L) := by
        simp only [hitL, ← hk, hv, ite_true]
      rw [es, e1, dd]
      by_cases h0 : H[k]! = 0
      · rw [ite_eq_left h0]
        have hkL : k ∉ L := (hi k hkb).1 h0
        obtain ⟨a, b⟩ := hitL_snd R (H.set! k (H[k]! + 1)) (L ++ [k]) (by rw [size_set]; exact hb') (fun k' hk' => by
          rw [size_set] at hk'
          rw [get_set]
          by_cases hkk : k = k'
          · subst hkk; simp [hk']
          · rw [ite_eq_right (fun h => hkk h.1), hi k' hk']; simp [Ne.symm hkk])
        refine ⟨?_, by rw [size_set] at b; exact b⟩
        rw [a, List.filter_cons, ite_eq_left (by simpa using hkL), List.append_assoc, List.singleton_append,
          List.filter_filter]
        congr 2
        apply List.filter_congr
        intro x _
        by_cases hx : x = k <;> simp [hx]
      · rw [ite_eq_right h0]
        have hkL : k ∈ L := Classical.byContradiction fun h => h0 ((hi k hkb).2 h)
        obtain ⟨a, b⟩ := hitL_snd R (H.set! k (H[k]! + 1)) L (by rw [size_set]; exact hb') (fun k' hk' => by
          rw [size_set] at hk'
          rw [get_set]
          by_cases hkk : k = k'
          · subst hkk; rw [ite_eq_left ⟨rfl, hk'⟩]; simp [hkL]
          · rw [ite_eq_right (fun h => hkk h.1), hi k' hk'])
        refine ⟨?_, by rw [size_set] at b; exact b⟩
        rw [a, List.filter_cons, ite_eq_right (by simpa using hkL), List.filter_filter]
        congr 1
        apply List.filter_congr
        intro x _
        by_cases hx : x = k
        · subst hx; simp [hkL]
        · simp [hx]
    · have e1 : rowCells g nntcell (j :: R) = rowCells g nntcell R := by
        simp only [rowCells, List.map_cons, List.filter_cons]
        rw [ite_eq_right hv]
      have es : hitL g nntcell (H, L) j = (H, L) := by
        simp only [hitL, hv, Bool.false_eq_true, ite_false]
      rw [es, e1]
      exact hitL_snd R H L (fun k h => hb k (by rw [e1]; exact h)) hi

theorem count_cells : ∀ (R : List Nat) (s : Array Nat × Nat),
    R.foldl (countStep g nntcell sizes) s = (rowCells g nntcell R).foldl (cstep sizes) s
  | [], _ => rfl
  | j :: R, s => by
    simp only [List.foldl_cons, rowCells, List.map_cons, List.filter_cons]
    by_cases hv : (nntcell[g.neighbor j]! != n) = true
    · rw [ite_eq_left hv, List.foldl_cons, count_cells R]
      simp only [countStep, hv, ite_true, cstep]
      rfl
    · rw [ite_eq_right hv, count_cells R]
      simp only [countStep, hv, Bool.false_eq_true, ite_false]
      rfl

theorem cstep_dd : ∀ (ks : List Nat) (A : Array Nat) (c : Nat) (Z : List Nat),
    (∀ k ∈ ks, k ∈ Z ∨ 0 < A[k]!) → (∀ z ∈ Z, A[z]! = 0) →
    ks.foldl (cstep sizes) (A, c) = ((dd ks).filter (fun x => decide (x ∉ Z))).foldl (listStep sizes) (A, c)
  | [], _, _, _, _, _ => rfl
  | k :: r, A, c, Z, hp, hz => by
    rw [List.foldl_cons, dd, List.filter_cons]
    by_cases hkZ : k ∈ Z
    · have h0 := hz k hkZ
      have e : cstep sizes (A, c) k = (A, c) := by
        simp only [cstep, h0, gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_and,
          Bool.false_eq_true, ite_false, set_self A k 0 h0]
      rw [e, ite_eq_right (by simpa using hkZ), List.filter_filter]
      rw [cstep_dd r A c Z (fun k' h => hp k' (.tail _ h)) hz]
      congr 2
      funext x
      by_cases hx : x = k
      · subst hx; simp [hkZ]
      · simp [hx]
    · have hpos : 0 < A[k]! := (hp k (.head _)).resolve_left hkZ
      have hkb : k < A.size := by
        refine Classical.byContradiction fun hn => ?_
        rw [getElem!_neg A k hn] at hpos; exact Nat.lt_irrefl _ hpos
      have e : cstep sizes (A, c) k = listStep sizes (A, c) k := by
        simp only [cstep, listStep, hpos, gt_iff_lt, decide_true, Bool.true_and]
        by_cases hs : A[k]! < sizes[k]! <;> simp [hs]
      rw [e, ite_eq_left (by simpa using hkZ), List.foldl_cons, List.filter_filter]
      rw [cstep_dd r _ _ (k :: Z) (fun k' h => ?_) (fun z hzm => ?_)]
      · congr 2
        funext x
        by_cases hx : x = k
        · subst hx; simp
        · simp [hx]
      · by_cases hk' : k' = k
        · exact .inl (hk' ▸ .head _)
        · rcases hp k' (.tail _ h) with h1 | h1
          · exact .inl (.tail _ h1)
          · right; simp only [listStep]; rw [get_set, ite_eq_right (fun e => hk' e.1.symm)]; exact h1
      · simp only [listStep]
        rw [get_set]
        split
        · rfl
        · rename_i hne
          rcases List.mem_cons.1 hzm with rfl | h1
          · exact absurd ⟨rfl, hkb⟩ hne
          · exact hz z h1

/-- The hit pass with a list, then the list pass, from all-zero hits: the
list is the row's cells' first occurrences, the hits are `joins`'s first pass
and the list pass ends where `joins` does. -/
theorem list_joins {H : Array Nat} (hz : ∀ k : Nat, H[k]! = 0) (R : List Nat)
    (hb : ∀ k ∈ rowCells g nntcell R, k < H.size) :
    (R.foldl (hitL g nntcell) (H, [])).1 = R.foldl (hitStep g nntcell) H ∧
    (R.foldl (hitL g nntcell) (H, [])).2 = dd (rowCells g nntcell R) ∧
    (R.foldl (hitL g nntcell) (H, [])).2.foldl (listStep sizes) ((R.foldl (hitL g nntcell) (H, [])).1, 0) =
      R.foldl (countStep g nntcell sizes) (R.foldl (hitStep g nntcell) H, 0) := by
  have h1 := hitL_fst g nntcell R (H, [])
  obtain ⟨a, b⟩ := hitL_snd g nntcell R H [] hb (fun k _ => by simp [hz k])
  have a' : (R.foldl (hitL g nntcell) (H, [])).2 = dd (rowCells g nntcell R) := by
    rw [a, List.nil_append]
    exact List.filter_eq_self.2 (fun x _ => by simp)
  refine ⟨h1, a', ?_⟩
  rw [count_cells, cstep_dd sizes _ _ 0 [] (fun k hk => .inr ?_) (fun z h => absurd h (by simp)),
    a', List.filter_eq_self.2 (fun x _ => by simp), h1]
  have hkb := hb k hk
  have hm : k ∈ (R.foldl (hitL g nntcell) (H, [])).2 := by rw [a', mem_dd]; exact hk
  have hb' := b k hkb
  simp only at h1
  rw [h1] at hb'
  exact Nat.pos_of_ne_zero fun h0 => hb'.1 h0 hm

/-- The listed cells are distinct and in range, so at most `H.size` of them. -/
theorem list_bound {H : Array Nat} (hz : ∀ k : Nat, H[k]! = 0) (R : List Nat)
    (hb : ∀ k ∈ rowCells g nntcell R, k < H.size) :
    (∀ x ∈ (R.foldl (hitL g nntcell) (H, [])).2, x < H.size) ∧
    (R.foldl (hitL g nntcell) (H, [])).2.Nodup ∧
    (R.foldl (hitL g nntcell) (H, [])).2.length ≤ H.size := by
  obtain ⟨-, a, -⟩ := list_joins g nntcell #[] hz R hb
  have hm : ∀ x ∈ (R.foldl (hitL g nntcell) (H, [])).2, x < H.size := fun x hx => by
    rw [a, mem_dd] at hx; exact hb x hx
  have hn : (R.foldl (hitL g nntcell) (H, [])).2.Nodup := by rw [a]; exact nodup_dd _
  refine ⟨hm, hn, ?_⟩
  have := hn.length_le_of_subset (l₂ := List.range H.size) (fun x hx => List.mem_range.2 (hm x hx))
  simpa using this

end

end NautyVerified.Proofs.Sparse.Bestcell
