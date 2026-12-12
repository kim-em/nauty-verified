import Track4.Fn.Harness.MainDefs
import NautyVerified.Spec.SearchInfRun
import HexGraphIso.Nauty.Policy.Generated.Root
import HexGraphIso.Nauty.Policy.Result

/-!
# `main`'s pure lemmas

The facts about HexGraphIso's model that `main`'s contract (`Fn/Harness/Main*.lean`) needs,
over the definitions of `Fn/Harness/MainDefs.lean`. The proofs are copied from the Clight
development (`NautyVerified/Proofs/Harness/{Part,PartC,PartMain,Words,Tail}.lean` and
`NautyVerified/Proofs/Top/Nauty.lean`), which is CompCert-dependent and cannot be imported.

## The initial partition (`main`'s `lab`/`ptn` loops, `0x4011d0`..`0x40124a`)

The `lab` loop runs `c` from 0 to `maxc G` and `j` from 0 to `n`, appending `j` when
`keyOf G j = c`; the state after `(c, j)` is `labAfter`/`ptnAfter (keyOf G) n c j`, stepped by
* `listed_succ`: `listed key n c (j + 1) = listed key n c j ++ (if key j = c then [j] else [])`,
* `listed_next`: `listed key n c n = listed key n (c + 1) 0`,
* `labAfter_zero`/`ptnAfter_zero` (the zeroed arrays), `labAfter_succ`/`ptnAfter_succ` (the
  stores), and `listed_lt` (listed vertices are below `n`).
After the loop (`c = maxc G + 1`), `listed_full_length` and `mainLab_eq`: `lab` is
`arrInt (initialPartition G).1`. The end-marking loop runs `i` from 0 to `n` on
`endPtn (keyOf G) L n i` (`endPtn_zero`, `endPtn_mark`, `endPtn_keep`), and `mainPtn_eq`: at
`i = n` it is `arrInt (harnessPtn n (initialPartition G).2)` (on positions below `n`).
For the colour loop: `keyOf_le_maxc`, `maxc_lt` (`maxc G < k` when `0 < n`), `maxc_take_succ`.

## The output (`dnOut_expected`)

`mainOut G (setwordsNeeded n) cw = expected G` when `cw` represents the root's final canonical
graph `updatecan ⟨rowsOf G⟩ r.canong r.canonlab r.samerows` on all `n` rows (`CanongAt … n`,
as `DnOut` has it).
-/

namespace Track4.Fn.Harness.MainPure

open Track4 Track4.NautyState Track4.NautyTop Track4.Search Track4.Fn.Harness.DN
open Track4.Fn.Harness.MainDefs
open NautyVerified.Spec (SetRep SetwordsMem bitAt setRep_insert)
open NautyVerified.Statement (maxN expected setwordsNeeded rowWords finalState asInt asLong)
open Hex.GraphIso
open Hex.GraphIso.Nauty (VSet initialPartition colorClass rowsOf updatecan runColoredTraced runState
  finish TraceRun RunResult canonlab_size canonlab_cellsReach cellsReach_lt runState_orbits OrbitsOk
  OrbSound canongInv_size canong_inv emitted_admitted rowOf mem_rowOf)

/-! ## Cell ends (Clight `Part.lean`) -/

/-- The ends of the nonempty classes of `cls`, placed from `off`. -/
def endsOf : List (List Nat) → Nat → List Nat
  | [], _ => []
  | cl :: rest, off => (if cl.isEmpty then [] else [off + cl.length - 1]) ++ endsOf rest (off + cl.length)

theorem foldl_ends (cls : List (List Nat)) :
    ∀ (acc : List Nat) (off : Nat),
      (cls.foldl (fun (a : List Nat × Nat) cl =>
        if cl.isEmpty then a else ((a.2 + cl.length - 1) :: a.1, a.2 + cl.length)) (acc, off)) =
      ((endsOf cls off).reverse ++ acc, off + (cls.map List.length).sum) := by
  induction cls with
  | nil => intro acc off; simp [endsOf]
  | cons cl rest ih =>
    intro acc off
    rw [List.foldl_cons]
    by_cases h : cl.isEmpty
    · rw [if_pos h, ih]
      have : cl = [] := by simpa using h
      subst this
      simp [endsOf]
    · rw [if_neg h, ih]
      simp only [endsOf, if_neg h, List.reverse_append, List.reverse_singleton, List.append_assoc,
        List.singleton_append, List.map_cons, List.sum_cons, List.reverse_nil, List.nil_append]
      refine Prod.ext (by simp) ?_
      show off + cl.length + _ = off + (cl.length + _)
      omega

theorem endsOf_bounds : ∀ (cls : List (List Nat)) (off x : Nat), x ∈ endsOf cls off →
    off ≤ x ∧ x < off + cls.flatten.length
  | [], _, _, h => by simp [endsOf] at h
  | cl :: rest, off, x, h => by
    simp only [endsOf, List.mem_append] at h
    simp only [List.flatten_cons, List.length_append]
    rcases h with h | h
    · by_cases he : cl.isEmpty
      · simp [he] at h
      · rw [if_neg he, List.mem_singleton] at h
        have : 0 < cl.length := by
          rcases cl with _ | _
          · simp at he
          · simp
        omega
    · have := endsOf_bounds rest _ x h
      omega

theorem getElem!_append (a b : List Nat) (i : Nat) :
    (a ++ b)[i]! = if i < a.length then a[i]! else b[i - a.length]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem!_eq_getElem?_getD]
  split
  · rename_i h
    rw [List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_append_right (by omega)]

/-- In the concatenation of classes whose keys increase strictly along the
list, a position ends its class exactly when it is the last one or the key
changes after it. -/
theorem endsOf_iff (key : Nat → Nat) :
    ∀ (cls : List (List Nat)) (c0 : Nat),
      (∀ j (hj : j < cls.length), ∀ x ∈ cls[j], key x = c0 + j) →
      ∀ (off i : Nat), i < cls.flatten.length →
        (off + i ∈ endsOf cls off ↔
          (i + 1 = cls.flatten.length ∨ key cls.flatten[i]! ≠ key cls.flatten[i + 1]!))
  | [], _, _, _, i, hi => by simp at hi
  | cl :: rest, c0, hkey, off, i, hi => by
    have hcl : ∀ x ∈ cl, key x = c0 := fun x hx => by simpa using hkey 0 (by simp) x hx
    have hrest : ∀ j (hj : j < rest.length), ∀ x ∈ rest[j], key x = (c0 + 1) + j :=
      fun j hj x hx => by have := hkey (j + 1) (by simp; omega) x (by simpa using hx); omega
    have hrk : ∀ x ∈ rest.flatten, c0 + 1 ≤ key x := fun x hx => by
      obtain ⟨cl', hcl', hx⟩ := List.mem_flatten.1 hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl'
      have := hrest j hj _ hx
      omega
    have ih := endsOf_iff key rest (c0 + 1) hrest
    simp only [List.flatten_cons, List.length_append] at hi ⊢
    simp only [endsOf, List.mem_append, getElem!_append]
    by_cases hi1 : i < cl.length
    · have hne : ¬ cl.isEmpty := by
        rcases cl with _ | _
        · simp at hi1
        · simp
      have hne' : cl.isEmpty = false := by simpa using hne
      simp only [hne', Bool.false_eq_true, ite_false, List.mem_singleton, hi1, ite_true]
      have hk1 : key cl[i]! = c0 := hcl _ (by rw [getElem!_pos cl i hi1]; exact List.getElem_mem _)
      have hnot : off + i ∉ endsOf rest (off + cl.length) := fun h => by
        have := endsOf_bounds rest _ _ h; omega
      by_cases hlast : i + 1 = cl.length
      · simp only [show off + i = off + cl.length - 1 by omega, true_or, true_iff]
        by_cases hr : rest.flatten.length = 0
        · left; omega
        · right
          rw [hk1, if_neg (by omega), show i + 1 - cl.length = 0 by omega]
          have := hrk rest.flatten[0]! (by rw [getElem!_pos _ 0 (by omega)]; exact List.getElem_mem _)
          omega
      · have hi2 : i + 1 < cl.length := by omega
        have hk2 : key cl[i + 1]! = c0 :=
          hcl _ (by rw [getElem!_pos cl _ hi2]; exact List.getElem_mem _)
        simp only [hi2, ite_true, hk1, hk2, ne_eq, not_true_eq_false, or_false]
        constructor
        · rintro (h | h)
          · omega
          · exact absurd h hnot
        · intro h; omega
    · simp only [hi1, if_false]
      obtain ⟨i', rfl⟩ : ∃ i', i = cl.length + i' := ⟨i - cl.length, by omega⟩
      have hi' : i' < rest.flatten.length := by omega
      have h := ih (off + cl.length) i' hi'
      rw [show off + (cl.length + i') = off + cl.length + i' by omega, h,
        show cl.length + i' - cl.length = i' by omega,
        if_neg (show ¬ cl.length + i' + 1 < cl.length by omega),
        show cl.length + i' + 1 - cl.length = i' + 1 by omega]
      constructor
      · rintro (h | h)
        · · by_cases he : cl.isEmpty
            · simp [he] at h
            · rw [if_neg he, List.mem_singleton] at h
              have : 0 < cl.length := by
                rcases cl with _ | _
                · simp at he
                · simp
              omega
        · rcases h with h | h
          · left; omega
          · right; exact h
      · rintro (h | h)
        · right; left; omega
        · right; right; exact h

/-! ## The classes the harness lists -/

theorem countP_lt_succ (key : Nat → Nat) (c : Nat) :
    ∀ l : List Nat, l.countP (fun v => key v < c + 1) =
      l.countP (fun v => key v < c) + l.countP (fun v => key v = c)
  | [] => rfl
  | x :: l => by
    simp only [List.countP_cons, countP_lt_succ key c l]
    by_cases h1 : key x < c
    · simp [h1, show key x < c + 1 by omega, show key x ≠ c by omega]; omega
    · by_cases h2 : key x = c
      · simp [h1, h2]; omega
      · simp [h1, h2, show ¬ key x < c + 1 by omega]

theorem length_flatMap_clsOf (key : Nat → Nat) (n : Nat) :
    ∀ c, ((List.range c).flatMap (clsOf key n)).length = (List.range n).countP (fun v => key v < c)
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_clsOf key n c,
      countP_lt_succ]
    simp [clsOf, List.countP_eq_length_filter]

theorem length_listed (key : Nat → Nat) (n c j : Nat) :
    (listed key n c j).length =
      (List.range n).countP (fun v => key v < c) + (List.range j).countP (fun v => key v = c) := by
  simp only [listed, List.length_append, length_flatMap_clsOf]
  simp [List.countP_eq_length_filter]

theorem listed_full (key : Nat → Nat) {n k : Nat} (hk : ∀ v < n, key v < k) :
    (listed key n k 0).length = n := by
  rw [length_listed]
  simp only [List.range_zero, List.countP_nil, Nat.add_zero]
  have h := (List.countP_eq_length (p := fun v => decide (key v < k)) (l := List.range n)).2
    (fun v hv => by simpa using hk v (List.mem_range.1 hv))
  rw [h, List.length_range]

/-- One step of the inner `lab` loop (Clight `PartC.listed_succ`). -/
theorem listed_succ (key : Nat → Nat) (n c j : Nat) :
    listed key n c (j + 1) = listed key n c j ++ (if key j = c then [j] else []) := by
  simp only [listed, List.range_succ, List.filter_append, List.append_assoc]
  congr 2
  by_cases h : key j = c <;> simp [h]

/-- The end of the inner `lab` loop (Clight `PartC.listed_next`). -/
theorem listed_next (key : Nat → Nat) (n c : Nat) :
    listed key n c n = listed key n (c + 1) 0 := by
  simp [listed, List.range_succ, List.flatMap_append, clsOf]

/-- Listed vertices are below `n` (for `j ≤ n`). -/
theorem listed_lt (key : Nat → Nat) {n c j : Nat} (hj : j ≤ n) :
    ∀ x ∈ listed key n c j, x < n := by
  intro x hx
  simp only [listed, List.mem_append, List.mem_flatMap, clsOf, List.mem_filter, List.mem_range] at hx
  rcases hx with ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> omega

theorem countP_le_range (p : Nat → Bool) {j n : Nat} (hj : j ≤ n) :
    (List.range j).countP p ≤ (List.range n).countP p := by
  obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by omega⟩
  rw [List.range_add, List.countP_append]
  omega

theorem countP_lt_add_eq (key : Nat → Nat) (c n : Nat) :
    (List.range n).countP (fun v => key v < c) + (List.range n).countP (fun v => key v = c) ≤ n := by
  rw [← countP_lt_succ]
  exact Nat.le_trans List.countP_le_length (by simp)

/-- At most `n` vertices are listed (for `j ≤ n`), so the loop's stores stay in the arrays. -/
theorem length_listed_le (key : Nat → Nat) {n c j : Nat} (hj : j ≤ n) :
    (listed key n c j).length ≤ n := by
  rw [length_listed]
  have := countP_le_range (fun v => decide (key v = c)) hj
  have := countP_lt_add_eq key c n
  omega

/-- Colours above every key list nothing. -/
theorem listed_stable (key : Nat → Nat) {n K : Nat} (hK : ∀ v < n, key v < K) :
    ∀ d, listed key n (K + d) 0 = listed key n K 0
  | 0 => rfl
  | d + 1 => by
    rw [← listed_stable key hK d]
    simp only [listed, List.range_zero, List.filter_nil, List.append_nil,
      show K + (d + 1) = (K + d) + 1 by omega, List.range_succ, List.flatMap_append]
    have : clsOf key n (K + d) = [] := by
      simp only [clsOf, List.filter_eq_nil_iff, List.mem_range]
      intro v hv; have := hK v hv; simp; omega
    simp [this]

/-- Any two bounds on the keys list the same vertices. -/
theorem listed_bound_eq (key : Nat → Nat) {n K K' : Nat} (hK : ∀ v < n, key v < K)
    (hK' : ∀ v < n, key v < K') : listed key n K 0 = listed key n K' 0 := by
  rcases Nat.le_total K K' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (listed_stable key hK d).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact listed_stable key hK' d

/-! ## The `lab`/`ptn` arrays during the loop -/

theorem labAfter_zero (key : Nat → Nat) (n : Nat) : labAfter key n 0 0 = fun _ => 0 := by
  funext x; simp [labAfter, listed]

theorem ptnAfter_zero (key : Nat → Nat) (n : Nat) : ptnAfter key n 0 0 = fun _ => 0 := by
  funext x; simp [ptnAfter, listed]

/-- The store `lab[pos] = j` when `key j = c` (`pos` the listed length). -/
theorem labAfter_succ (key : Nat → Nat) {n c j : Nat} (h : key j = c) :
    upd (labAfter key n c j) (listed key n c j).length (j : Int) = labAfter key n c (j + 1) := by
  funext x
  simp only [upd, labAfter, listed_succ, h, ite_true, List.length_append, List.length_singleton]
  by_cases hx : x = (listed key n c j).length
  · subst hx; simp [getElem!_append]
  · rw [if_neg hx]
    by_cases hx' : x < (listed key n c j).length
    · rw [if_pos hx', if_pos (by omega), getElem!_append, if_pos hx']
    · rw [if_neg hx', if_neg (by omega)]

/-- The store `ptn[pos] = 1` when `key j = c`. -/
theorem ptnAfter_succ (key : Nat → Nat) {n c j : Nat} (h : key j = c) :
    upd (ptnAfter key n c j) (listed key n c j).length 1 = ptnAfter key n c (j + 1) := by
  funext x
  simp only [upd, ptnAfter, listed_succ, h, ite_true, List.length_append, List.length_singleton]
  by_cases hx : x = (listed key n c j).length
  · subst hx; simp
  · rw [if_neg hx]
    by_cases hx' : x < (listed key n c j).length
    · rw [if_pos hx', if_pos (by omega)]
    · rw [if_neg hx', if_neg (by omega)]

/-- No store when `key j ≠ c`. -/
theorem listed_skip (key : Nat → Nat) {n c j : Nat} (h : key j ≠ c) :
    listed key n c (j + 1) = listed key n c j := by
  rw [listed_succ, if_neg h, List.append_nil]

theorem labAfter_skip (key : Nat → Nat) {n c j : Nat} (h : key j ≠ c) :
    labAfter key n c (j + 1) = labAfter key n c j := by
  funext x; simp only [labAfter, listed_skip key h]

theorem ptnAfter_skip (key : Nat → Nat) {n c j : Nat} (h : key j ≠ c) :
    ptnAfter key n c (j + 1) = ptnAfter key n c j := by
  funext x; simp only [ptnAfter, listed_skip key h]

theorem labAfter_next (key : Nat → Nat) (n c : Nat) :
    labAfter key n c n = labAfter key n (c + 1) 0 := by
  funext x; simp only [labAfter, listed_next]

theorem ptnAfter_next (key : Nat → Nat) (n c : Nat) :
    ptnAfter key n c n = ptnAfter key n (c + 1) 0 := by
  funext x; simp only [ptnAfter, listed_next]

/-! ## `G`'s colours -/

theorem colours_length {n k : Nat} (G : Colored n k) : (colours G).length = n := by
  simp [colours]

theorem keyOf_lt {n k : Nat} (G : Colored n k) {v : Nat} (hv : v < n) :
    keyOf G v = (G.coloring.cells.get ⟨v, hv⟩).val := by
  unfold keyOf colours
  rw [getElem!_pos _ v (by simp [hv])]
  simp [List.getElem_map, List.getElem_finRange]

theorem keyOf_bound {n k : Nat} (G : Colored n k) {v : Nat} (hv : v < n) : keyOf G v < k := by
  rw [keyOf_lt G hv]; exact Fin.isLt _

theorem keyOf_ge {n k : Nat} (G : Colored n k) {v : Nat} (hv : n ≤ v) : keyOf G v = 0 := by
  unfold keyOf
  rw [getElem!_neg _ v (by rw [colours_length]; omega)]
  rfl

theorem foldl_max_ge : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a
  | [], _ => Nat.le_refl _
  | x :: l, a => Nat.le_trans (Nat.le_max_left a x) (foldl_max_ge l (max a x))

theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), x ∈ l → x ≤ l.foldl max a
  | [], _, _, h => absurd h (by simp)
  | y :: l, a, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a x) (foldl_max_ge l _)
    · exact le_foldl_max l _ x h

theorem foldl_max_le : ∀ (l : List Nat) (a b : Nat), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b
  | [], _, _, h, _ => h
  | y :: l, a, b, h, hl => foldl_max_le l _ b (Nat.max_le.2 ⟨h, hl y (by simp)⟩)
      fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- Every colour is at most `maxc G`. -/
theorem keyOf_le_maxc {n k : Nat} (G : Colored n k) (v : Nat) : keyOf G v ≤ maxc G := by
  by_cases hv : v < n
  · unfold keyOf maxc
    rw [getElem!_pos _ v (by rw [colours_length]; exact hv)]
    exact le_foldl_max _ 0 _ (List.getElem_mem _)
  · rw [keyOf_ge G (by omega)]; exact Nat.zero_le _

/-- On a nonempty graph, `maxc G` is a colour, so it is below `k` (and fits an `int` when
`k ≤ maxN`). -/
theorem maxc_lt {n k : Nat} (G : Colored n k) (hn : 0 < n) : maxc G < k := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (keyOf_bound G hn)
  have : maxc G ≤ k - 1 := foldl_max_le _ 0 _ (Nat.zero_le _) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < n := by rw [colours_length] at hi; exact hi
    have := keyOf_bound G hi'
    unfold keyOf at this
    rw [getElem!_pos _ i hi] at this
    omega
  omega

/-- The colour loop's running maximum: after reading `i` colours, `maxc` is
`((colours G).take i).foldl max 0`. -/
theorem maxc_take_succ {n k : Nat} (G : Colored n k) {i : Nat} (hi : i < n) :
    ((colours G).take (i + 1)).foldl max 0 = max (((colours G).take i).foldl max 0) (keyOf G i) := by
  rw [List.take_succ, List.foldl_append]
  unfold keyOf
  rw [List.getElem?_eq_getElem (by rw [colours_length]; exact hi),
    getElem!_pos _ i (by rw [colours_length]; exact hi)]
  rfl

theorem maxc_take_full {n k : Nat} (G : Colored n k) :
    ((colours G).take n).foldl max 0 = maxc G := by
  rw [List.take_of_length_le (by rw [colours_length]; exact Nat.le_refl _)]; rfl

theorem colorClass_eq {n k : Nat} (G : Colored n k) {c : Nat} (hc : c < k) :
    colorClass G c = clsOf (keyOf G) n c := by
  simp only [colorClass, clsOf]
  apply List.filter_congr
  intro v hv
  have hv' := List.mem_range.1 hv
  rw [dite_eq_left ⟨hv', hc⟩, keyOf_lt G hv', Bool.eq_iff_iff]
  simp [Fin.ext_iff, Vector.get]

theorem initialPartition_eq {n k : Nat} (G : Colored n k) :
    initialPartition G = ((listed (keyOf G) n k 0).toArray,
      endsOf ((List.range k).map (clsOf (keyOf G) n)) 0) := by
  have hcls : (List.range k).map (colorClass G) = (List.range k).map (clsOf (keyOf G) n) :=
    List.map_congr_left fun c hc => colorClass_eq G (List.mem_range.1 hc)
  simp only [initialPartition, hcls]
  rw [foldl_ends]
  simp [listed, List.flatMap]

theorem listed_flatten (key : Nat → Nat) (n k : Nat) :
    listed key n k 0 = ((List.range k).map (clsOf key n)).flatten := by
  simp [listed, List.flatMap]

/-- The harness's cell ends are `initialPartition`'s. -/
theorem harnessPtn_get {n k : Nat} (G : Colored n k) {i : Nat} (hi : i < n) :
    (harnessPtn n (initialPartition G).2)[i]! =
      if i + 1 = n ∨ keyOf G (listed (keyOf G) n k 0)[i]! ≠ keyOf G (listed (keyOf G) n k 0)[i + 1]!
      then 0 else 1 := by
  have hlen : (listed (keyOf G) n k 0).length = n := listed_full _ fun v hv => keyOf_bound G hv
  have hkey : ∀ j (hj : j < ((List.range k).map (clsOf (keyOf G) n)).length),
      ∀ x ∈ ((List.range k).map (clsOf (keyOf G) n))[j], keyOf G x = 0 + j := by
    intro j hj x hx
    simp only [List.getElem_map, List.getElem_range, clsOf, List.mem_filter, decide_eq_true_eq] at hx
    omega
  have h := endsOf_iff (keyOf G) _ 0 hkey 0 i (by rw [← listed_flatten, hlen]; exact hi)
  rw [← listed_flatten, hlen, Nat.zero_add] at h
  simp only [harnessPtn, initialPartition_eq]
  rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]
  simp only
  by_cases hm : i ∈ endsOf ((List.range k).map (clsOf (keyOf G) n)) 0
  · rw [if_pos hm, if_pos (h.1 hm)]
  · rw [if_neg hm, if_neg (fun h' => hm (h.2 h'))]

/-! ## The loops' final states -/

/-- The colours below `maxc G + 1` list the same vertices as those below `k`. -/
theorem listed_maxc {n k : Nat} (G : Colored n k) :
    listed (keyOf G) n (maxc G + 1) 0 = listed (keyOf G) n k 0 :=
  listed_bound_eq _ (fun v _ => Nat.lt_succ_of_le (keyOf_le_maxc G v)) (fun v hv => keyOf_bound G hv)

/-- After the `lab` loop every vertex is listed. -/
theorem listed_full_length {n k : Nat} (G : Colored n k) :
    (listed (keyOf G) n (maxc G + 1) 0).length = n := by
  rw [listed_maxc]; exact listed_full _ fun v hv => keyOf_bound G hv

/-- After the `lab` loop, `lab` holds the initial partition's labelling. -/
theorem mainLab_eq {n k : Nat} (G : Colored n k) :
    ∀ x < n, labAfter (keyOf G) n (maxc G + 1) 0 x = arrInt (initialPartition G).1 x := by
  intro x hx
  have hx' : x < (listed (keyOf G) n (maxc G + 1) 0).length := by
    rw [listed_full_length G]; exact hx
  unfold labAfter arrInt
  rw [if_pos hx', initialPartition_eq, ← listed_maxc G]
  simp only
  rw [getElem!_pos _ x hx', getElem!_pos (listed (keyOf G) n (maxc G + 1) 0).toArray x
    (by simpa using hx')]
  simp

/-- After the `lab` loop, `ptn` is 1 on every position below `n`. -/
theorem mainPtnOnes {n k : Nat} (G : Colored n k) :
    ∀ x < n, ptnAfter (keyOf G) n (maxc G + 1) 0 x = 1 := by
  intro x hx; simp [ptnAfter, listed_full_length G, hx]

/-- The end-marking loop starts from all ones. -/
theorem endPtn_zero (key : Nat → Nat) (L : List Nat) (n : Nat) :
    endPtn key L n 0 = fun _ => 1 := by
  funext x; simp [endPtn]

/-- The store `ptn[i] = 0` at a cell end. -/
theorem endPtn_mark {key : Nat → Nat} {L : List Nat} {n i : Nat}
    (h : i + 1 = n ∨ key L[i]! ≠ key L[i + 1]!) :
    upd (endPtn key L n i) i 0 = endPtn key L n (i + 1) := by
  funext x
  simp only [upd, endPtn]
  by_cases hxi : x = i
  · subst hxi; rw [if_pos rfl, if_pos ⟨by omega, h⟩]
  · rw [if_neg hxi]
    by_cases hxi' : x < i
    · simp [hxi', show x < i + 1 by omega]
    · simp [hxi', show ¬ x < i + 1 by omega]

/-- No store inside a cell. -/
theorem endPtn_keep {key : Nat → Nat} {L : List Nat} {n i : Nat}
    (h : ¬ (i + 1 = n ∨ key L[i]! ≠ key L[i + 1]!)) :
    endPtn key L n i = endPtn key L n (i + 1) := by
  funext x
  simp only [endPtn]
  by_cases hxi : x = i
  · subst hxi; simp only [h, and_false, ite_false, show ¬ x < x by omega, false_and]
  · by_cases hxi' : x < i
    · simp [hxi', show x < i + 1 by omega]
    · simp [hxi', show ¬ x < i + 1 by omega]

/-- After the end-marking loop, `ptn` is the harness's encoding of the initial cell ends. -/
theorem mainPtn_eq {n k : Nat} (G : Colored n k) :
    ∀ x < n, endPtn (keyOf G) (listed (keyOf G) n (maxc G + 1) 0) n n x =
      arrInt (harnessPtn n (initialPartition G).2) x := by
  intro x hx
  simp only [endPtn, arrInt, harnessPtn_get G hx, listed_maxc G, hx, true_and]
  split <;> rfl

/-- The initial labelling's entries are vertices. -/
theorem initialLab_lt {n k : Nat} (G : Colored n k) :
    ∀ x < n, (initialPartition G).1[x]! < n := by
  intro x hx
  have hl : (listed (keyOf G) n k 0).length = n := listed_full _ fun v hv => keyOf_bound G hv
  rw [initialPartition_eq]
  simp only
  rw [getElem!_pos _ x (by simp [hl, hx])]
  simp only [List.getElem_toArray]
  exact listed_lt _ (Nat.zero_le n) _ (List.getElem_mem _)

/-! ## The output -/

/-- Summing the set bits of the first `k` positions (from the most
significant end) of a word gives its top `k` bits. -/
theorem foldl_bits (x : BitVec 64) (p : Nat → Prop) [DecidablePred p]
    (hp : ∀ b < 64, p b ↔ x.getMsbD b = true) :
    ∀ k ≤ 64, (List.range k).foldl (fun acc b => if p b then acc + 2 ^ (63 - b) else acc) 0 =
      x.toNat / 2 ^ (64 - k) * 2 ^ (64 - k)
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by have := x.isLt; simpa using this)]
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, foldl_bits x p hp k (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show 64 - (k + 1) = 63 - k by omega, show 64 - k = (63 - k) + 1 by omega]
    have hbit : p k ↔ x.toNat / 2 ^ (63 - k) % 2 = 1 := by
      rw [hp k (by omega), BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD, Nat.testBit,
        Nat.shiftRight_eq_div_pow]
      simp only [show k < 64 by omega, decide_true, Bool.true_and,
        show 64 - 1 - k = 63 - k by omega]
      simp [Nat.one_and_eq_mod_two]
    generalize 63 - k = j at *
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.mul_assoc]
    generalize x.toNat / 2 ^ j = y at *
    generalize 2 ^ j = P
    have hy := Nat.div_add_mod y 2
    split
    · rename_i h
      have h1 := hbit.1 h
      rw [h1] at hy
      conv => rhs; rw [← hy]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_right_comm]
    · rename_i h
      have h0 : y % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one y with h' | h'
        · exact h'
        · exact absurd (hbit.2 h') h
      rw [h0] at hy
      conv => rhs; rw [← hy]
      rw [Nat.add_zero, Nat.mul_comm 2, Nat.mul_right_comm]

/-- A word is the sum of its set bits. -/
theorem ofNat_foldl_bits (x : BitVec 64) (p : Nat → Prop) [DecidablePred p]
    (hp : ∀ b < 64, p b ↔ x.getMsbD b = true) :
    BitVec.ofNat 64 ((List.range 64).foldl
      (fun acc b => if p b then acc + 2 ^ (63 - b) else acc) 0) = x := by
  rw [foldl_bits x p hp 64 (by omega)]
  simp

theorem rowWords_of_setRep {n M : Nat} {ws : Nat → BitVec 64} {s : VSet n} (h : SetRep ws M s) :
    rowWords M s = (List.range M).map fun w => (ws w).toInt := by
  unfold rowWords
  refine List.map_congr_left fun w hw => ?_
  rw [List.mem_range] at hw
  congr 1
  refine ofNat_foldl_bits (ws w) _ fun b hb => ?_
  have hv : 64 * w + b < 64 * M := by omega
  have hm := h.2 _ hv
  simp only [SetwordsMem, show (64 * w + b) / 64 = w by omega,
    show (64 * w + b) % 64 = b by omega] at hm
  rw [hm]
  constructor
  · exact fun h => h.2
  · exact fun h' => ⟨VSet.mem_lt h', h'⟩

/-- The words of `canong`, row by row, are `expected`'s rows. -/
theorem words_eq_rowWords {n M : Nat} (cw : Nat → BitVec 64) (c : Array (VSet n))
    (hc : c.size = n) (h : ∀ v < n, SetRep (fun w => cw (M * v + w)) M c[v]!) :
    (List.range (M * n)).map (words cw) = c.toList.flatMap (rowWords M) := by
  have key : ∀ N ≤ n, ((List.range N).map fun v => c[v]!).flatMap (rowWords M) =
      (List.range (M * N)).map (words cw) := by
    intro N
    induction N with
    | zero => intro; simp
    | succ N ih =>
      intro hN
      rw [List.range_succ, List.map_append, List.flatMap_append, ih (by omega),
        Nat.mul_succ, List.range_add, List.map_append]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_map]
      rw [rowWords_of_setRep (h N (by omega))]
      rfl
  rw [← key n (Nat.le_refl _)]
  congr 1
  apply List.ext_getElem (by simp [hc])
  intro i h1 h2
  simp [getElem!_pos c i (by simp at h1; omega)]

/-- `List.range n` read off an array of size `n`, through `i32`, when its entries fit. -/
theorem range_map_i32 {a : Array Nat} {n : Nat} (h : a.size = n) (hs : ∀ j < n, a[j]! < 2 ^ 31) :
    (List.range n).map (fun j => i32 (arrInt a j)) = a.toList.map (fun (i : Nat) => (i : Int)) := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, arrInt, i32]
  have := hs i hi
  rw [getElem!_pos a i (by omega)] at this ⊢
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem i32_nat (v : Nat) : i32 (v : Int) = asInt v := by
  simp only [i32, asInt, BitVec.ofInt_natCast]

theorem i64_nat (v : Nat) : i64 (v : Int) = asLong v := by
  simp only [i64, asLong, BitVec.ofInt_natCast]

/-- HexGraphIso's traced run is the root node's run, finished. -/
theorem finish_rootRes {n k : Nat} (G : Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN) :
    finish (ctxOf G) (rootRes G).2 = runColoredTraced G := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    show n + 2 < 2000000002; omega
  have hf : nodeFuel n 1 = n + 2 := by simp only [nodeFuel]; omega
  have h := NautyVerified.Spec.SearchInf.runTraced_inf G hn0 hn
  simp only [rootRes, hexNode, hf]
  exact h

theorem orbits_rootRes {n k : Nat} (G : Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN) :
    (rootRes G).2.orbits = (finalState G).orbits := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    show n + 2 < 2000000002; omega
  have hf : nodeFuel n 1 = n + 2 := by simp only [nodeFuel]; omega
  simp only [rootRes, hexNode, hf]
  exact NautyVerified.Spec.SearchInf.orbits_inf G hn0 hn

/-- At the root, `emWords` is the words of HexGraphIso's emitted generators. -/
theorem emWords_root {n k : Nat} (G : Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN) :
    emWords (ctxOf G) true 1 (rootCells G) (rootSt G) =
      gensWords (runColoredTraced G).emitted.toList n := by
  have h := congrArg TraceRun.emitted (finish_rootRes G hn0 hmax)
  rw [emWords]
  simp only [added]
  rw [show (rootSt G).emitted = #[] from rfl, Array.size_empty, List.drop_zero]
  exact congrArg (gensWords · n) (congrArg Array.toList h)

theorem size_of_autom {n k : Nat} {G : Colored n k} {γ : Array Nat} {p : Hex.Perm n}
    (h : autom? G γ = some p) : γ.size = n := by
  rw [autom?] at h
  split at h
  · rename_i q hq
    rw [Hex.Perm.ofNatArray?] at hq
    split at hq
    · rename_i hc; exact hc.1
    · simp at hq
  · simp at h

theorem genWords_eq {n : Nat} {γ : Array Nat} (hs : γ.size = n) :
    genWords γ n = 1 :: γ.toList.map (fun (i : Nat) => (i : Int)) := by
  simp only [genWords, List.cons.injEq, true_and]
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    have hi : i < γ.size := by simpa [hs] using h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos γ i hi]

/-- The words of arrays of size `n` are their entries, tagged 1. -/
theorem gensWords_sized {n : Nat} (l : List (Array Nat)) (hl : ∀ γ ∈ l, γ.size = n) :
    gensWords l n = l.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [gensWords, List.flatMap_cons] at ih ⊢
    rw [ih (fun γ h => hl γ (List.mem_cons_of_mem _ h)), genWords_eq (hl g List.mem_cons_self)]

/-- The words of the emitted generators are `expected`'s first block. -/
theorem gensWords_emitted {n k : Nat} (G : Colored n k) :
    gensWords (runColoredTraced G).emitted.toList n =
      (runColoredTraced G).emitted.toList.flatMap
        (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) :=
  gensWords_sized _ fun γ hγ => (emitted_admitted G hγ).elim fun _ hp => size_of_autom hp

/-- **Everything `main` writes is `expected G`**: the generators `nauty()` emitted (`DnOut`'s
output), then `mainTail` as read off `DnOut`'s cells, with `cw` the setwords of the canonical
graph on all `n` rows (`CanongAt pc M (updatecan …) n` with `M = setwordsNeeded n`). -/
theorem dnOut_expected {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (cw : Nat → BitVec 64)
    (hcw : ∀ v < n, SetRep (fun w => cw (setwordsNeeded n * v + w)) (setwordsNeeded n)
      (updatecan ⟨rowsOf G⟩ (rootRes G).2.canong (rootRes G).2.canonlab (rootRes G).2.samerows)[v]!) :
    mainOut G (setwordsNeeded n) cw = expected G := by
  have hfin := finish_rootRes G hn hmax
  have hn' : n < 2 ^ 31 := by have : maxN = 65536 := rfl; omega
  -- the canonical labelling
  have hcl : (rootRes G).2.canonlab = (runColoredTraced G).result.canonlab :=
    congrArg (fun T => T.result.canonlab) hfin
  have hsz : (runColoredTraced G).result.canonlab.size = n := canonlab_size G
  have hlab : (List.range n).map (fun i => i32 (arrInt (rootRes G).2.canonlab i)) =
      (runColoredTraced G).result.canonlab.toList.map (fun (i : Nat) => (i : Int)) := by
    rw [hcl]
    refine range_map_i32 hsz fun j hj => ?_
    have := cellsReach_lt (canonlab_cellsReach G) j hj
    exact Nat.lt_trans (by exact this) hn'
  -- the orbits
  have horb := runState_orbits G
  unfold OrbitsOk OrbSound at horb
  have hfs : finalState G = (runState n (rowsOf G) (initialPartition G).1 (initialPartition G).2).2 :=
    rfl
  have hob : (List.range n).map (fun i => i32 (arrInt (rootRes G).2.orbits i)) =
      (finalState G).orbits.toList.map (fun (i : Nat) => (i : Int)) := by
    rw [orbits_rootRes G hn hmax]
    refine range_map_i32 (by rw [hfs]; exact horb.1) fun j hj => ?_
    have := (horb.2 j hj).1
    rw [hfs]; omega
  -- the canonical graph
  have hcg : updatecan ⟨rowsOf G⟩ (rootRes G).2.canong (rootRes G).2.canonlab
      (rootRes G).2.samerows = (runColoredTraced G).result.canong :=
    congrArg (fun T => T.result.canong) hfin
  have hcs : (runColoredTraced G).result.canong.size = n := canongInv_size (canong_inv G)
  have hwords : (List.range (setwordsNeeded n * n)).map (words cw) =
      (runColoredTraced G).result.canong.toList.flatMap (rowWords (setwordsNeeded n)) := by
    rw [← hcg]
    exact words_eq_rowWords cw _ (by rw [hcg]; exact hcs) hcw
  -- the statistics
  have hR : ∀ {α : Type} (f : RunResult n → α), f (finish (ctxOf G) (rootRes G).2).result =
      f (runColoredTraced G).result := fun f => by rw [hfin]
  have s1 := hR (·.numorbits)
  have s2 := hR (·.numgenerators)
  have s3 := hR (·.numnodes)
  have s4 := hR (·.numbadleaves)
  have s5 := hR (·.maxlevel)
  have s6 := hR (·.tctotal)
  have s7 := hR (·.canupdates)
  simp only [finish] at s1 s2 s3 s4 s5 s6 s7
  rw [mainOut, mainTail, emWords_root G hn hmax, gensWords_emitted, expected]
  simp only [hlab, hob, hwords, i32_nat, i64_nat, s1, s2, s3, s4, s5, s6, s7,
    List.append_assoc]
  rfl

/-! ## The edge loop (Clight `Harness/Graph.lean`) -/

theorem edgeWords_zero {n : Nat} (M : Nat) (es : List (Fin n × Fin n)) :
    edgeWords M es 0 = fun _ => 0 := by
  simp [edgeWords]

theorem edgeWords_succ {n : Nat} (M : Nat) (es : List (Fin n × Fin n)) {k : Nat}
    (hk : k < es.length) :
    edgeWords M es (k + 1) =
      setEdge M (setEdge M (edgeWords M es k) es[k].1.val es[k].2.val) es[k].2.val es[k].1.val := by
  simp only [edgeWords, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Row `v` after one edge: `ADDONEEDGE(g, a, b)` sets `b` in row `a`, then `a` in row `b`. -/
def edgeStep {n : Nat} (v : Nat) (s : VSet n) (e : Fin n × Fin n) : VSet n :=
  let s := if e.1.val = v then s.insert e.2.val else s
  if e.2.val = v then s.insert e.1.val else s

/-- Row `v` after the first `k` edges. -/
def edgeRow {n : Nat} (es : List (Fin n × Fin n)) (k v : Nat) : VSet n :=
  (es.take k).foldl (edgeStep v) .empty

theorem row_eq {Mw v a w c : Nat} (hw : w < Mw) (hc : c < Mw) (h : Mw * v + w = Mw * a + c) :
    v = a ∧ w = c := by
  have hMw : 0 < Mw := by omega
  have h1 : (Mw * v + w) / Mw = v := by rw [Nat.mul_add_div hMw, Nat.div_eq_of_lt hw]; omega
  have h2 : (Mw * a + c) / Mw = a := by rw [Nat.mul_add_div hMw, Nat.div_eq_of_lt hc]; omega
  rw [h] at h1
  have hva : v = a := by omega
  subst hva
  omega

theorem setRep_congr {n M : Nat} {ws wt : Nat → BitVec 64} {s : VSet n} (h : SetRep ws M s)
    (he : ∀ w < M, ws w = wt w) : SetRep wt M s :=
  ⟨h.1, fun u hu => by
    rw [← h.2 u hu]; simp only [SetwordsMem]; rw [he _ (by omega)]⟩

theorem setRep_setEdge {n M : Nat} {W : Nat → BitVec 64} {s : VSet n} {a b v : Nat}
    (h : SetRep (fun w => W (M * v + w)) M s) (hb : b < n) :
    SetRep (fun w => setEdge M W a b (M * v + w)) M (if a = v then s.insert b else s) := by
  have hbM : b / 64 < M := by have := h.1; omega
  by_cases hav : a = v
  · subst hav
    rw [if_pos rfl]
    refine setRep_congr (setRep_insert h hb) fun w hw => ?_
    simp only [setEdge]
    by_cases hwb : w = b / 64
    · subst hwb; simp
    · rw [ite_eq_right hwb, ite_eq_right (by omega)]
  · rw [if_neg hav]
    refine setRep_congr h fun w hw => ?_
    simp only [setEdge]
    rw [ite_eq_right fun he => hav (row_eq hw hbM he).1.symm]

theorem setRep_edgeWords {n M : Nat} (es : List (Fin n × Fin n)) (hn : n ≤ 64 * M) :
    ∀ k v, SetRep (fun w => edgeWords M es k (M * v + w)) M (edgeRow es k v) := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [edgeWords, edgeRow, List.take_zero, List.foldl_nil]
    exact ⟨hn, fun u _ => by simp [SetwordsMem]⟩
  | succ k ih =>
    intro v
    rcases Nat.lt_or_ge k es.length with hk | hk
    · simp only [edgeWords, edgeRow, List.take_add_one, List.getElem?_eq_getElem hk,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := setRep_setEdge (a := es[k].1.val) (b := es[k].2.val) (ih v) es[k].2.isLt
      have h2 := setRep_setEdge (a := es[k].2.val) (b := es[k].1.val) h1 es[k].1.isLt
      exact h2
    · rw [show edgeWords M es (k + 1) = edgeWords M es k by
          simp only [edgeWords]; rw [List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)],
        show edgeRow es (k + 1) v = edgeRow es k v by
          simp only [edgeRow]; rw [List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)]]
      exact ih v

theorem mem_edgeStep {n : Nat} (v u : Nat) (s : VSet n) (e : Fin n × Fin n) :
    (edgeStep v s e).mem u =
      (s.mem u || decide ((e.1.val = v ∧ e.2.val = u) ∨ (e.2.val = v ∧ e.1.val = u))) := by
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  unfold edgeStep
  by_cases ha : e.1.val = v <;> by_cases hb : e.2.val = v
  · simp only [ha, hb, ite_true, VSet.mem_insert_of_lt _ (show v < n by omega)]
    cases s.mem u <;> by_cases hu : v = u <;> simp [hu]
  · simp only [ha, hb, ite_true, ite_false, VSet.mem_insert_of_lt _ h2]
    cases s.mem u <;> by_cases hu : e.2.val = u <;> simp [hu, hb, ha]
  · simp only [ha, hb, ite_true, ite_false, VSet.mem_insert_of_lt _ h1]
    cases s.mem u <;> by_cases hu : e.1.val = u <;> simp [hu, hb, ha]
  · simp only [ha, hb, ite_false]
    cases s.mem u <;> simp [ha, hb]

theorem mem_foldl_edgeStep {n : Nat} (v u : Nat) :
    ∀ (l : List (Fin n × Fin n)) (s : VSet n), (l.foldl (edgeStep v) s).mem u =
      (s.mem u || decide (∃ e ∈ l, (e.1.val = v ∧ e.2.val = u) ∨ (e.2.val = v ∧ e.1.val = u)))
  | [], s => by simp
  | e :: l, s => by
    rw [List.foldl_cons, mem_foldl_edgeStep v u l, mem_edgeStep, Bool.or_assoc, ← Bool.decide_or]
    congr 1
    apply decide_eq_decide.2
    constructor
    · rintro (h | ⟨e', he', h⟩)
      · exact ⟨e, List.mem_cons_self, h⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', h⟩
    · rintro ⟨e', he', h⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact .inl h
      · exact .inr ⟨e', he', h⟩

/-- After all edges, the rows are `G`'s. -/
theorem edgeRow_rowsOf {n k : Nat} {G : Colored n k} {es : List (Fin n × Fin n)}
    (hadj : ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es)) {v : Nat}
    (hv : v < n) : edgeRow es es.length v = (rowsOf G)[v]! := by
  apply VSet.ext
  intro u
  simp only [edgeRow, List.take_length]
  rw [mem_foldl_edgeStep, VSet.mem_empty, Bool.false_or]
  have hrow : (rowsOf G)[v]! = rowOf G v := by
    simp [rowsOf, hv]
  rw [hrow, mem_rowOf]
  by_cases hu : u < n
  · rw [dite_eq_left ⟨hv, hu⟩]
    rcases hA : G.graph.adj ⟨v, hv⟩ ⟨u, hu⟩ with _ | _
    · simp only [decide_eq_false_iff_not]
      rintro ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · have : (⟨v, hv⟩, ⟨u, hu⟩) = e := by ext <;> simp [h1, h2]
        have := (hadj ⟨v, hv⟩ ⟨u, hu⟩).2 (.inl (this ▸ he))
        rw [hA] at this; cases this
      · have : (⟨u, hu⟩, ⟨v, hv⟩) = e := by ext <;> simp [h1, h2]
        have := (hadj ⟨v, hv⟩ ⟨u, hu⟩).2 (.inr (this ▸ he))
        rw [hA] at this; cases this
    · simp only [decide_eq_true_eq]
      rcases (hadj ⟨v, hv⟩ ⟨u, hu⟩).1 hA with h | h
      · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  · rw [dite_eq_right (fun h => hu h.2)]
    simp only [decide_eq_false_iff_not]
    rintro ⟨e, -, (⟨-, h2⟩ | ⟨-, h2⟩)⟩
    · exact hu (h2 ▸ e.2.isLt)
    · exact hu (h2 ▸ e.1.isLt)

/-- **The edge loop builds `G`'s rows**: after all `es.length` edges, row `v` of the words
represents `(rowsOf G)[v]!`. -/
theorem edgeWords_rows {n k : Nat} (G : Colored n k) (M : Nat) (es : List (Fin n × Fin n))
    (hn : n ≤ 64 * M)
    (hadj : ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es)) :
    ∀ v < n, SetRep (fun w => edgeWords M es es.length (M * v + w)) M (rowsOf G)[v]! := by
  intro v hv
  rw [← edgeRow_rowsOf hadj hv]
  exact setRep_edgeWords es hn _ v

end Track4.Fn.Harness.MainPure
