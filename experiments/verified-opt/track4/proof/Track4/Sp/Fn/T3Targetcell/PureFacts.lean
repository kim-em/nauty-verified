import Track4.Sp.Fn.T3Targetcell.PureMain

/-!
# `t3s_targetcell`'s model: facts for the Kraken side

Bounds and frame facts about the model's states at the loop heads, stated on the model's own
values (no `Cells`):

* `scan_facts`: after the scan, `2·nnt ≤ n`, `HITS` untouched, `NNTCELL[v] ∈ {n} ∪ [0, nnt)` for
  `v < n`, `START[k], FIRST[k] ∈ [0, n)` and `SIZE[k] ∈ [0, n]` for `k < nnt`;
* `cellLoop_w124`: the cell loop writes only `w3`;
* `hitPhase_facts`: at a counted cell, `hc ≤ nnt`, and the stack entries `STACK[0 .. hc)` are cell
  indices in `[0, nnt)`;
* `run_targetcell` (PureMain) gives the final `work3` frame (`HitsAt` kept).
-/

namespace Track3.SpTargetcell

open Hex.GraphIso.Nauty (cellEnd)
open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Proofs.Sparse.Bestcell

theorem cellLoop_w124 (P : Par) (nnt : Nat) : ∀ r i (bm : Nat × Int) (s : St),
    (cellLoop P nnt r i bm s).2.w1 = s.w1 ∧ (cellLoop P nnt r i bm s).2.w2 = s.w2 ∧
      (cellLoop P nnt r i bm s).2.w4 = s.w4
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | r + 1, i, bm, s => by
    rw [cellLoop]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · have e : ∀ q : (Nat × Int) × St, q = cellStep P i bm s →
          q.2.w1 = s.w1 ∧ q.2.w2 = s.w2 ∧ q.2.w4 = s.w4 := by
        intro q hq; subst hq; unfold cellStep; dsimp only
        split
        · split <;> exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
      obtain ⟨a, b, c⟩ := e _ rfl
      obtain ⟨a', b', c'⟩ := cellLoop_w124 P nnt r (i + 1) (cellStep P i bm s).1
        (cellStep P i bm s).2
      exact ⟨a'.trans a, b'.trans b, c'.trans c⟩

section
variable {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par}

/-- The scan's results, as the C loop and its inner loops read them. -/
theorem scan_facts (h : Inputs G lab ptn level P) (s : St) :
    ∃ nnt s1, scan P P.n 0 0 s = some (nnt, s1) ∧ 2 * nnt ≤ n ∧ s1.w3 = s.w3 ∧
      (∀ v < n, s1.w2 v = n ∨ (0 ≤ s1.w2 v ∧ s1.w2 v < nnt)) ∧
      (∀ k < nnt, (0 ≤ s1.w1 k ∧ s1.w1 k < n) ∧ (0 ≤ s1.w1 (n / 2 + k) ∧ s1.w1 (n / 2 + k) ≤ n) ∧
        (0 ≤ s1.w4 k ∧ s1.w4 k < n)) := by
  rw [h.n_eq]
  let c0 : Cells := ⟨#[], #[], Array.replicate n n, 0⟩
  obtain ⟨s1, e1, r1, g1, f1, w31⟩ := scan_sim h n c0 s (good_start h.lab_lt)
    ⟨fun k hk => absurd hk (by simp [c0]), fun p hp => absurd hp (by simp [c0])⟩ (by simp [c0])
  refine ⟨_, s1, e1, by have := g1.half; have := g1.fle; omega, w31, fun v hv => ?_,
    fun k hk => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := h.lab_onto v hv
    rw [r1.2 p (by omega)]
    rcases g1.idx _ (h.lab_lt p hp) with e | e
    · left; rw [e]
    · right; omega
  · obtain ⟨a, b, d⟩ := r1.1 k hk
    have := g1.startLt k hk
    have := g1.sizeLe k hk
    have := h.lab_lt _ (g1.startLt k hk)
    rw [a, b, d]
    omega

/-- At a counted cell (`Inv`, the vertex `u`), the hit pass pushes at most `nnt` cells, each an
index in `[0, nnt)`. -/
theorem hitPhase_facts (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {s : St} (hI : Inv n lab c s) {u : Nat} (hu : u < n) :
    (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2 ≤ c.starts.size ∧
      ∀ i < (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2,
        0 ≤ (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1 (n / 2 + i) ∧
        (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1 (n / 2 + i) < c.starts.size := by
  have hrow := h.row_le hu
  rw [h.vEq u hu, h.dEq u hu, Int.toNat_natCast]
  have hdeg : (Graph.ofGraph G).degree u < 2 ^ 30 := by
    have := Track4.Sp.Fn.TargetcellSg.JP.degLe G hu; have := h.n_lt; omega
  have hZ : Zero c.starts.size (Array.replicate c.starts.size 0) := zero_init _
  obtain ⟨a1, -, a3, a4, -⟩ := hitPhase_sim h hg hK hI.w2 hI.w3 hZ hrow hdeg
  have hb : ∀ k ∈ rowCells (Graph.ofGraph G) c.nntcell (row (Graph.ofGraph G) u),
      k < (Array.replicate c.starts.size 0).size := by
    rw [hZ.1]; exact rowCells_lt hg hrow
  obtain ⟨-, -, lb3⟩ := list_bound (Graph.ofGraph G) c.nntcell hZ.2 _ hb
  rw [hZ.1] at lb3
  have hR : row (Graph.ofGraph G) u =
      List.range' (Graph.ofGraph G).offsets[u]! ((Graph.ofGraph G).degree u) := rfl
  rw [hR] at lb3
  generalize List.foldl (hitL (Graph.ofGraph G) c.nntcell) (Array.replicate c.starts.size 0, [])
    (List.range' (Graph.ofGraph G).offsets[u]! ((Graph.ofGraph G).degree u)) = F at a1 a3 a4 lb3
  refine ⟨by rw [a1]; exact lb3, fun i hi => ?_⟩
  rw [a1] at hi
  rw [a3 i hi]
  have hm : F.2[i]! ∈ F.2 := by rw [getElem!_pos F.2 i hi]; exact List.getElem_mem _
  have := a4 _ hm
  omega

end

end Track3.SpTargetcell
