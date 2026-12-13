import NautyVerified.Proofs.Sparse.Bestcell.Cells
import HexGraphIso.Nauty.Sparse.Rows

/-!
# `targetcell_sg`: the joins and the argmax, model side

Pointwise forms of `hitStep`/`countStep` (what one pass of the code's loops at `L4098d8` and
`L4098f8` does to `HITS` and to `COUNT[i]`), the hits every cell starts from (all zero,
`hitsZ`), the step from cell `i` to `i + 1` (`hits_succ`), and `bestcell` as the start of the
cell the code's final loop (indices 236–259) picks (`best_arg`, `arg_succ`). Facts about
`Graph.ofGraph G` copied from `NautyVerified/Proofs/Sparse/Graph.lean` (CompCert-free).
-/

namespace Track4.Sp.Fn.TargetcellSg.JP

open NautyVerified.Proofs.Sparse.Bestcell
open Hex.GraphIso.Nauty.Sparse

theorem lenPw : ∀ (l : List Nat) (lo hi : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, lo ≤ x ∧ x < hi) → l.length ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, lo, hi, hp, hb => by
    rw [List.pairwise_cons] at hp
    have ha := hb a (List.mem_cons_self ..)
    have := lenPw t (a + 1) hi hp.2 fun x hx =>
      ⟨hp.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [List.length_cons]
    omega

theorem degLe {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    (Graph.ofGraph G).degree i ≤ n := by
  have hd : (Graph.ofGraph G).degree i = (G.nbrs ⟨i, hi⟩).size := G.degree_eq_size ⟨i, hi⟩
  rw [hd]
  have hs := G.sorted ⟨i, hi⟩
  have hl := lenPw ((G.nbrs ⟨i, hi⟩).toList.map Fin.val) 0 n
    (List.pairwise_map.2 hs) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨Nat.zero_le _, y.isLt⟩)
  simpa using hl

theorem offLe {n : Nat} (G : Hex.SparseGraph n) {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) :
    (Graph.ofGraph G).offsets[i]! ≤ (Graph.ofGraph G).offsets[j]! :=
  G.offset_mono hij hj

theorem offLast {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i ≤ n) :
    (Graph.ofGraph G).offsets[i]! ≤ G.neighbors.size :=
  G.offset_le hi

theorem nbLt {n : Nat} (G : Hex.SparseGraph n) {j : Nat} (hj : j < G.neighbors.size) :
    (Graph.ofGraph G).neighbor j < n := by
  rw [Graph.neighbor_ofGraph G j hj]; exact (G.neighbors[j]).isLt

section
variable {n : Nat} (g : Graph n) (nnt sizes : Array Nat)

theorem hit_size (h : Array Nat) (j : Nat) : (hitStep g nnt h j).size = h.size := by
  unfold hitStep; split <;> simp

/-- One edge of the first pass, pointwise. -/
theorem hit_get (h : Array Nat) (j x : Nat)
    (hs : nnt[g.neighbor j]! ≠ n → nnt[g.neighbor j]! < h.size) :
    (hitStep g nnt h j)[x]! =
      if nnt[g.neighbor j]! ≠ n ∧ nnt[g.neighbor j]! = x then h[x]! + 1 else h[x]! := by
  unfold hitStep
  by_cases hc : nnt[g.neighbor j]! = n
  · simp [hc]
  · have hlt := hs hc
    simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, ite_true, get_set, true_and]
    by_cases hx : nnt[g.neighbor j]! = x
    · subst hx; simp [hlt]
    · simp [hx]

theorem count_size (s : Array Nat × Nat) (j : Nat) :
    (countStep g nnt sizes s j).1.size = s.1.size := by
  unfold countStep; split <;> simp

/-- One edge of the second pass, pointwise: the hits. -/
theorem count_get1 (s : Array Nat × Nat) (j x : Nat)
    (hs : nnt[g.neighbor j]! ≠ n → nnt[g.neighbor j]! < s.1.size) :
    (countStep g nnt sizes s j).1[x]! =
      if nnt[g.neighbor j]! ≠ n ∧ nnt[g.neighbor j]! = x then 0 else s.1[x]! := by
  unfold countStep
  by_cases hc : nnt[g.neighbor j]! = n
  · simp [hc]
  · have hlt := hs hc
    simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, ite_true, get_set, true_and]
    by_cases hx : nnt[g.neighbor j]! = x
    · subst hx; simp [hlt]
    · simp [hx]

/-- One edge of the second pass: the count. -/
theorem count_get2 (s : Array Nat × Nat) (j : Nat) :
    (countStep g nnt sizes s j).2 =
      if nnt[g.neighbor j]! ≠ n ∧ 0 < s.1[nnt[g.neighbor j]!]! ∧
        s.1[nnt[g.neighbor j]!]! < sizes[nnt[g.neighbor j]!]! then s.2 + 1 else s.2 := by
  unfold countStep
  by_cases hc : nnt[g.neighbor j]! = n
  · simp [hc]
  · simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, ite_true, true_and, gt_iff_lt,
      Bool.and_eq_true, decide_eq_true_eq]

end

section
variable {n : Nat} (g : Graph n) (lab : Array Nat) (c : Cells)

/-- The hits cell `i` starts from. -/
def hitsAt (i : Nat) : Array Nat :=
  ((List.range i).foldl (pick g lab c) (Array.replicate c.starts.size 0, 0, 0)).1

theorem hitsZ (i : Nat) : Zero c.starts.size (hitsAt g lab c i) :=
  zero_pick g lab c _ _ (zero_init _)

theorem countAt_eq (i : Nat) :
    countAt g lab c i = (joins g c.nntcell c.sizes (hitsAt g lab c i) lab[c.starts[i]!]!).2 := rfl

theorem hits_succ (i : Nat) :
    hitsAt g lab c (i + 1) = (joins g c.nntcell c.sizes (hitsAt g lab c i) lab[c.starts[i]!]!).1 := by
  unfold hitsAt
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- The final loop's state after cells `1 .. i - 1`, one more cell. -/
theorem arg_succ (cnt : Nat → Nat) (s : Nat × Nat) (i : Nat) (hi : 1 ≤ i) :
    (List.range' 1 i).foldl (argStep cnt) s =
      argStep cnt ((List.range' 1 (i - 1)).foldl (argStep cnt) s) i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    show j + 1 - 1 = j by omega, show 1 + j = j + 1 by omega]

end

/-- `bestcell` with `k > 0` nontrivial cells: the start of the cell the final loop picks. -/
theorem best_arg {n : Nat} (G : Hex.SparseGraph n) (labv ptnv : Array Nat) (level : Nat)
    (hk : 0 < (cells n labv ptnv level).starts.size) :
    bestcell (.ofGraph G) labv ptnv level = (cells n labv ptnv level).starts[
      ((List.range' 1 ((cells n labv ptnv level).starts.size - 1)).foldl
        (argStep (countAt (.ofGraph G) labv (cells n labv ptnv level)))
        (0, countAt (.ofGraph G) labv (cells n labv ptnv level) 0)).1]! := by
  rw [bestcell_eq]
  have hne : (cells n labv ptnv level).starts.isEmpty = false := by
    rcases hc : (cells n labv ptnv level).starts with ⟨_ | ⟨x, l⟩⟩
    · rw [hc] at hk; simp at hk
    · simp [Array.isEmpty]
  simp only [hne, Bool.false_eq_true, ite_false]
  unfold choose
  rw [choose_arg _ _ _ _ hk]

end Track4.Sp.Fn.TargetcellSg.JP
