import Track4.Sp.Fn.RefineSg.NtMid

/-!
# `refine_sg`'s nontrivial pass: the count phase's ghost invariant (pure)

`CInv G s split q r`: the count state `edgesTo (countTo q) q r` keeps HexGraphIso's `CountScan`
over `seenTo q r`, and its hit counts are below `2^31`. `cinv_init`, `cinv_step` (one neighbour),
`cinv_next` (the next position). `split_cell`: the splitter's cell, from its start property.
-/

namespace Track4.Sp.Fn.RefineSg
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CountScan)
open Hex.GraphIso.Nauty (IsCell)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

variable {n : Nat}

theorem foldl_clear_le (lab : Array Nat) (v : Nat) :
    ∀ (l : List Nat) (H : Array Nat), (l.foldl (fun h l => h.set! lab[l]! 0) H)[v]! ≤ H[v]!
  | [], _ => Nat.le_refl _
  | x :: l, H => by
    rw [List.foldl_cons]
    refine Nat.le_trans (foldl_clear_le lab v l _) ?_
    by_cases hiv : lab[x]! = v
    · rw [hiv]
      by_cases hs : v < H.size
      · rw [Array.getElem!_set!_self _ _ _ hs]; exact Nat.zero_le _
      · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hs]
        try exact Nat.le_refl _
    · rw [Array.getElem!_set!_ne _ _ _ _ hiv]; exact Nat.le_refl _

/-- A neighbour `j` changes no count but `j`'s upwards. -/
theorem countEdge_le (s : RefineSt n) (c : CS) {j v : Nat} (h : j ≠ v) :
    (countEdge s c j).2.1[v]! ≤ c.2.1[v]! := by
  unfold countEdge
  split
  · split
    · dsimp only; rw [Array.getElem!_set!_ne _ _ _ _ h]; exact foldl_clear_le _ _ _ _
    · dsimp only; rw [Array.getElem!_set!_ne _ _ _ _ h]; exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The count phase's ghost invariant after `r` neighbours of position `q`. -/
def CInv (G : Hex.SparseGraph n) (s : RefineSt n) (split q r : Nat) : Prop :=
  CountScan n s.stamp s.marks (edgesTo (.ofGraph G) s (countTo (.ofGraph G) s split q) q r).1
      (edgesTo (.ofGraph G) s (countTo (.ofGraph G) s split q) q r).2.2 s.cellstart
      (edgesTo (.ofGraph G) s (countTo (.ofGraph G) s split q) q r).2.1
      (seenTo (.ofGraph G) s split q r) ∧
    ∀ v < n, (edgesTo (.ofGraph G) s (countTo (.ofGraph G) s split q) q r).2.1[v]! < 2 ^ 31

theorem cinv_init (G : Hex.SparseGraph n) {level : Nat} {s : RefineSt n} (hv : s.Valid level)
    (split : Nat) (hW : ∀ v < n, s.hits[v]! < 2 ^ 31) : CInv G s split split 0 := by
  have h0 : CountScan n s.stamp s.marks s.marks #[] s.cellstart s.hits [] :=
    CountScan.initial ⟨hv.scratch.marks_size, hv.scratch.marks_le⟩ hv.scratch.hits_size
  have e : edgesTo (.ofGraph G) s (countTo (.ofGraph G) s split split) split 0 =
      (s.marks, s.hits, #[]) := by simp [edgesTo, countTo]
  refine ⟨?_, ?_⟩
  · rw [e]; simpa [seenTo] using h0
  · rw [e]; exact hW

theorem cinv_step (G : Hex.SparseGraph n) {level : Nat} {s : RefineSt n} (hv : s.Valid level)
    (hn : n < 2 ^ 31) {split q r : Nat} (hq : q < n)
    (hr : r < deg (.ofGraph G) s q) (h : CInv G s split q r) : CInv G s split q (r + 1) := by
  obtain ⟨hsc, hsm⟩ := h
  have hlq := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hq
  have hj : (Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[s.lab[q]!]! + r) < n := by
    have hlo := G.offset_mono (i := s.lab[q]!) (j := s.lab[q]! + 1) (by omega) (by omega)
    exact Graph.neighbor_lt G ⟨s.lab[q]!, hlq⟩
      (by simp only [deg] at hr; simp only [Graph.ofGraph] at hr ⊢; omega)
  have hsc' := edge_scan hv hj hsc
  rw [← edgesTo_succ, ← seenTo_succ _ _ _ _ _ hr] at hsc'
  refine ⟨hsc', fun v hvn => ?_⟩
  rw [edgesTo_succ]
  generalize hjj : (Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[s.lab[q]!]! + r) = j at hj ⊢
  by_cases hjv : j = v
  · subst hjv
    by_cases hk : s.cellstart[j]! = n
    · rw [countEdge_sent _ _ hk]; exact hsm j hvn
    · have hle := hv.index.vertex_le hv.size hv.closed hv.lab hj
      have hjseen : j ∈ seenTo (.ofGraph G) s split q (r + 1) := by
        rw [seenTo_succ _ _ _ _ _ hr, hjj]; simp
      have := count_le G hv hq hsc' hj (by omega) (List.mem_map.mpr ⟨j, hjseen, rfl⟩)
      rw [edgesTo_succ, hjj] at this
      omega
  · exact Nat.lt_of_le_of_lt (countEdge_le s _ hjv) (hsm v hvn)

theorem cinv_next (G : Hex.SparseGraph n) {s : RefineSt n} {split q : Nat} (hq : split ≤ q)
    (h : CInv G s split q (deg (.ofGraph G) s q)) : CInv G s split (q + 1) 0 := by
  have e : edgesTo (.ofGraph G) s (countTo (.ofGraph G) s split (q + 1)) (q + 1) 0 =
      edgesTo (.ofGraph G) s (countTo (.ofGraph G) s split q) q (deg (.ofGraph G) s q) := by
    rw [edgesTo_zero, countTo_succ _ _ hq, edgesTo_deg]
  unfold CInv
  rw [e, ← seenTo_next _ _ hq]
  exact h

/-- The splitter's cell `[split, cellend[split]]`. -/
theorem split_cell {level : Nat} {s : RefineSt n} (hv : s.Valid level) {split : Nat}
    (hs : split < n) (hst : split = 0 ∨ s.ptn[split - 1]! ≤ level) :
    IsCell s.ptn level split (s.cellend[split]! + 1 - split) ∧ split ≤ s.cellend[split]! ∧
      s.cellend[split]! < n := by
  obtain ⟨a, len, hc, hb, hlo, hhi⟩ := Hex.GraphIso.Nauty.Sparse.Index.cover hv.size hv.closed hs
  have ha : a = split := by
    rcases Nat.lt_or_ge a split with hlt | hge
    · exfalso
      have := hc.2.2.1 (split - 1) (by omega) (by omega)
      rcases hst with h0 | h1 <;> omega
    · omega
  subst ha
  have he := hv.index.ends_eq a len hc hb (by have := hc.1; omega)
  have hl := hc.1
  rw [he, show a + len - 1 + 1 - a = len by omega]
  exact ⟨hc, by omega, by omega⟩

end Track4.Sp.Fn.RefineSg
