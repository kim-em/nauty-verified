import NautyVerified.Proofs.Sparse.BestcellSgCore.Hex

/-!
# What the model of `bestcell_sg_core` leaves in place

The model (`Sparse.BestcellSgCore`) changes its state only where the C does, which the Clight
walk meets entry by entry: the scan writes `START` and `SIZE` only at the cells it finds
(`scan_w1`), `zero` clears `COUNT` only below `nnt` (`zero_w4`), and a count changes `HITS`
only on the cells and the stack only in its listed cells (`count_frame`, from `hitPass_keep`
and `stackPass_keep`), leaving `w1`, `w2` and `w4` alone.
-/

namespace NautyVerified.Sparse.BestcellSgCore

open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Sparse.RefineSg (upd i32)
open NautyVerified.Proofs.Sparse (offsets_le offsets_last neighbor_lt degree_lt)
open NautyVerified.Proofs.Sparse.Bestcell

/-! ## The scan -/

theorem fill_w1 (P : Par) (nnt : Nat) :
    ∀ k j (s : St) j' (s' : St), fill P nnt k j s = some (j', s') → s'.w1 = s.w1
  | 0, _, _, _, _, h => by simp [fill] at h
  | k + 1, j, s, j', s', h => by
    rw [fill] at h
    split at h
    · have := fill_w1 P nnt k _ _ _ _ h; exact this
    · cases h; rfl

/-- The scan writes `w1` only at the cells it finds, `nnt` on: their starts at `nnt ..` and
their sizes at `n/2 + nnt ..`. -/
theorem scan_w1 (P : Par) :
    ∀ k i nnt (s : St) K (s' : St), scan P k i nnt s = some (K, s') →
      nnt ≤ K ∧ ∀ x, (∀ j, nnt ≤ j → j < K → x ≠ j ∧ x ≠ P.n / 2 + j) → s'.w1 x = s.w1 x
  | 0, i, nnt, s, K, s', h => by
    simp only [scan] at h
    split at h
    · cases h
    · cases h; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | k + 1, i, nnt, s, K, s', h => by
    rw [scan] at h
    split at h
    · split at h
      · split at h
        · rename_i j s1 hfill
          have e1 := fill_w1 P nnt P.n i _ j s1 hfill
          obtain ⟨hK, hx⟩ := scan_w1 P k _ _ _ _ _ h
          refine ⟨by omega, fun x hx' => ?_⟩
          rw [hx x fun j' h1 h2 => hx' j' (by omega) h2]
          obtain ⟨a1, a2⟩ := hx' nnt (Nat.le_refl _) (by omega)
          show upd s1.w1 (P.n / 2 + nnt) _ x = s.w1 x
          rw [e1]
          simp only [upd]
          rw [ite_eq_right a2, ite_eq_right a1]
        · cases h
      · obtain ⟨hK, hx⟩ := scan_w1 P k _ _ _ _ _ h
        exact ⟨hK, fun x hx' => hx x hx'⟩
    · cases h; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-! ## `COUNT[i] = 0` -/

theorem zero_w4 : ∀ k i (s : St) j, (zero k i s).w4 j = if i ≤ j ∧ j < i + k then 0 else s.w4 j
  | 0, i, s, j => by rw [ite_eq_right (by omega)]; rfl
  | k + 1, i, s, j => by
    rw [zero, zero_w4 k (i + 1)]
    simp only [upd]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = i
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-! ## A count -/

/-- The hit pass changes `HITS` only below `K` (the cells) and the stack only at its new
entries. -/
theorem hitPass_keep (P : Par) (w2 : Nat → Int) (K : Nat) (hK : K ≤ P.n / 2)
    (hw2 : ∀ v < P.n, w2 v = P.n ∨ (0 ≤ w2 v ∧ w2 v < K)) :
    ∀ t p (w3 : Nat → Int) hc, (∀ q < t, (P.e (p + q)).toNat < P.n) →
      hc ≤ (hitPass P w2 t p (w3, hc)).2 ∧
      ∀ x, K ≤ x → (x < P.n / 2 + hc ∨ P.n / 2 + (hitPass P w2 t p (w3, hc)).2 ≤ x) →
        (hitPass P w2 t p (w3, hc)).1 x = w3 x
  | 0, _, _, _, _ => ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | t + 1, p, w3, hc, he => by
    have hp : (P.e p).toNat < P.n := by simpa using he 0 (by omega)
    have he' : ∀ q < t, (P.e (p + 1 + q)).toNat < P.n := fun q hq => by
      have := he (q + 1) (by omega); rwa [show p + (q + 1) = p + 1 + q by omega] at this
    simp only [hitPass]
    by_cases hcn : w2 (P.e p).toNat = (P.n : Int)
    · rw [ite_eq_right (by simpa using hcn)]
      exact hitPass_keep P w2 K hK hw2 t (p + 1) w3 hc he'
    · rw [ite_eq_left (by simpa using hcn)]
      obtain ⟨c0, c1⟩ := (hw2 _ hp).resolve_left hcn
      by_cases hz : w3 (w2 (P.e p).toNat).toNat = 0
      · rw [ite_eq_left hz]
        dsimp only
        obtain ⟨a, b⟩ := hitPass_keep P w2 K hK hw2 t (p + 1)
          (upd (upd w3 (P.n / 2 + hc) (w2 (P.e p).toNat)) (w2 (P.e p).toNat).toNat
            (i32 (upd w3 (P.n / 2 + hc) (w2 (P.e p).toNat) (w2 (P.e p).toNat).toNat + 1))) (hc + 1) he'
        refine ⟨by omega, fun x hx h => ?_⟩
        rw [b x hx (by omega)]
        simp only [upd]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hz]
        dsimp only
        obtain ⟨a, b⟩ := hitPass_keep P w2 K hK hw2 t (p + 1)
          (upd w3 (w2 (P.e p).toNat).toNat (i32 (w3 (w2 (P.e p).toNat).toNat + 1))) hc he'
        refine ⟨a, fun x hx h => ?_⟩
        rw [b x hx h]
        simp only [upd]
        rw [ite_eq_right (by omega)]

/-- The stack pass changes only `HITS` below `K`, if the stack lists cells below `K`. -/
theorem stackPass_keep (P : Par) (w1 : Nat → Int) (K : Nat) (hK : K ≤ P.n / 2) :
    ∀ k h (w3 : Nat → Int) cnt, (∀ j < k, (w3 (P.n / 2 + h + j)).toNat < K) →
      ∀ x, K ≤ x → (stackPass P w1 k h (w3, cnt)).1 x = w3 x
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, h, w3, cnt, hs, x, hx => by
    have h0 : (w3 (P.n / 2 + h)).toNat < K := by simpa using hs 0 (by omega)
    simp only [stackPass]
    rw [stackPass_keep P w1 K hK k (h + 1) _ _ (fun j hj => ?_) x hx]
    · simp only [upd]; rw [ite_eq_right (by omega)]
    · simp only [upd]
      rw [ite_eq_right (by omega), show P.n / 2 + (h + 1) + j = P.n / 2 + h + (j + 1) by omega]
      exact hs (j + 1) (by omega)

section
variable {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par}

/-- The hits and the listed cells of `u`'s row from the hits `H`. -/
abbrev rowL (G : Hex.SparseGraph n) (c : Cells) (H : Array Nat) (u : Nat) : Array Nat × List Nat :=
  (List.range' (Graph.ofGraph G).offsets[u]! ((Graph.ofGraph G).degree u)).foldl
    (hitL (Graph.ofGraph G) c.nntcell) (H, [])

/-- A count from all-zero hits leaves its listed cells on the stack and changes nothing else
outside `HITS`' cells. -/
theorem count_frame (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {s : St}
    (W2 : ∀ v < n, s.w2 v = (c.nntcell[v]! : Int)) (W3 : ∀ x < c.starts.size, s.w3 x = 0)
    {H : Array Nat} (hH : Zero c.starts.size H) {u : Nat} (hu : u < n) :
    (∀ t < (rowL G c H u).2.length,
      (count P s (P.v u) (P.d u).toNat).1.w3 (n / 2 + t) = ((rowL G c H u).2[t]! : Int)) ∧
    (∀ x, c.starts.size ≤ x → (x < n / 2 ∨ n / 2 + (rowL G c H u).2.length ≤ x) →
      (count P s (P.v u) (P.d u).toNat).1.w3 x = s.w3 x) ∧
    (count P s (P.v u) (P.d u).toNat).1.w1 = s.w1 ∧
    (count P s (P.v u) (P.d u).toNat).1.w2 = s.w2 ∧
    (count P s (P.v u) (P.d u).toNat).1.w4 = s.w4 := by
  have hrow := h.row_le hu
  have hKn : c.starts.size ≤ P.n / 2 := by rw [h.n_eq]; omega
  rw [h.vEq u hu, h.dEq u hu, Int.toNat_natCast]
  obtain ⟨a1, a2, a3, a4, a5⟩ := hitPass_sim h hg hK W2 ((Graph.ofGraph G).degree u) ((Graph.ofGraph G).offsets[u]!) s.w3 H []
    hrow hH.1 (fun x hx => by rw [W3 x hx, hH.2 x]; rfl) (fun i hi => absurd hi (by simp))
    (fun x => by rw [hH.2 x]; have : (Graph.ofGraph G).degree u ≤ n := degree_lt G hu; have := h.n_lt; omega)
    (fun x hx => absurd hx (by simp))
  have hw2 : ∀ v < P.n, s.w2 v = P.n ∨ (0 ≤ s.w2 v ∧ s.w2 v < c.starts.size) := fun v hv => by
    rw [h.n_eq] at hv ⊢
    rw [W2 v hv]
    rcases hg.idx v hv with e | e
    · exact .inl (by rw [e])
    · exact .inr ⟨by omega, by exact_mod_cast e⟩
  have he : ∀ q < (Graph.ofGraph G).degree u, (P.e ((Graph.ofGraph G).offsets[u]! + q)).toNat < P.n := fun q hq => by
    rw [h.eEq _ (by omega), Int.toNat_natCast, h.n_eq]
    exact neighbor_lt G (by omega)
  obtain ⟨k1, k2⟩ := hitPass_keep P s.w2 c.starts.size hKn hw2 ((Graph.ofGraph G).degree u) ((Graph.ofGraph G).offsets[u]!) s.w3 0 he
  have hF : rowL G c H u = (List.range' ((Graph.ofGraph G).offsets[u]!) ((Graph.ofGraph G).degree u)).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, []) :=
    rfl
  rw [hF]
  generalize (List.range' ((Graph.ofGraph G).offsets[u]!) ((Graph.ofGraph G).degree u)).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, []) = F
    at a1 a2 a3 a4 a5 ⊢
  unfold count
  generalize hr : hitPass P s.w2 ((Graph.ofGraph G).degree u) ((Graph.ofGraph G).offsets[u]!) (s.w3, 0) = r at a1 a2 a3 k1 k2
  obtain ⟨w3a, hc⟩ := r
  simp only at a1 a2 a3 k1 k2 ⊢
  subst a1
  have hst : ∀ j < F.2.length, (w3a (P.n / 2 + 0 + j)).toNat < c.starts.size := fun j hj => by
    rw [h.n_eq, Nat.add_zero, a3 j hj, Int.toNat_natCast]
    exact a4 _ (by rw [getElem!_pos F.2 j hj]; exact List.getElem_mem hj)
  have keep := stackPass_keep P s.w1 c.starts.size hKn F.2.length 0 w3a 0 hst
  generalize hq : stackPass P s.w1 F.2.length 0 (w3a, 0) = q at keep
  obtain ⟨w3b, cnt⟩ := q
  simp only at keep ⊢
  have hn2 : P.n / 2 = n / 2 := by rw [h.n_eq]
  refine ⟨fun t ht => ?_, fun x hx h' => ?_, by first | rfl | trivial, by first | rfl | trivial,
    by first | rfl | trivial⟩
  · rw [keep _ (by omega), a3 t ht]
  · rw [keep _ hx]
    exact k2 x hx (by rw [hn2]; omega)

end

end NautyVerified.Sparse.BestcellSgCore
