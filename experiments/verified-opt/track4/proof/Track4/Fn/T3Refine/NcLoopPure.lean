import Track4.Fn.T3Refine.NcSplitMem
import Track4.Fn.T3Refine.NcSplitGrp
import Track4.Fn.T3Refine.NcRelinkAct
import Track4.Fn.T3Refine.ModelCE

/-!
# Pure facts for the nontrivial cell loop (K8)

`NcInv`: what the loop needs of the model state at `.Ln_cell`. The scan, placement, copy and
relink keep it (`int` ranges, `lab` in `[0, n)`, `ptn` ending at the last entry, `longcode`
below `2^15`); `*numcells` only grows along `ntCells` (`ntCells_nc`).
-/

namespace Track3.Refine.Nc

/-- The loop invariant at `.Ln_cell` (on the model state). -/
structure NcInv (P : TP) (s : St) : Prop where
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  ptn : ∀ i < P.n, I32 (s.ptn i)
  last : s.ptn (P.n - 1) ≤ P.level
  nc : 0 ≤ s.numcells
  scr : Scr P s
  lc : s.longcode < 32768

/-! ## The scan -/

section scan
variable {n : Nat} {level : Int} {cnt : Nat → Int} {cell1 cell2 bmin bmax : Nat}

theorem scan_inv : ∀ (k i : Nat) (st : Scan), ScanInv n level cnt cell1 cell2 bmin bmax i st →
    bmin ≤ i → i + k = bmax + 1 →
    ScanInv n level cnt cell1 cell2 bmin bmax (bmax + 1) (scan level cell1 cell2 k i st)
  | 0, i, st, h, _, hk => by
    have : i = bmax + 1 := by omega
    subst this; exact h
  | k + 1, i, st, h, hlo, hk => scan_inv k (i + 1) _ (h.step hlo (by omega)) (by omega) (by omega)

/-- The scan writes `int`s into `bucket` (starts in the cell) and `ptn` (`level`). -/
theorem scan_bnd (NB : Nat) (hc2 : cell2 < 2147483647) (hlv : I32 level) :
    ∀ (k i : Nat) (st : Scan), ScanInv n level cnt cell1 cell2 bmin bmax i st →
    bmin ≤ i → i + k = bmax + 1 → (∀ j < NB, I32 (st.bucket j)) → (∀ j < n, I32 (st.ptn j)) →
    (∀ j < NB, I32 ((scan level cell1 cell2 k i st).bucket j)) ∧
    (∀ j < n, I32 ((scan level cell1 cell2 k i st).ptn j))
  | 0, _, _, _, _, _, hb, hp => ⟨hb, hp⟩
  | k + 1, i, st, h, hlo, hk, hb, hp => by
    refine scan_bnd NB hc2 hlv k (i + 1) _ (h.step hlo (by omega)) (by omega) (by omega) ?_ ?_
    · intro j hj
      by_cases hz : st.bucket i = 0
      · simp only [scanStep, hz, ↓reduceIte]; exact hb j hj
      rw [scanStep_eq _ _ _ _ _ hz]
      obtain ⟨hv1, _, hv3⟩ := h.visit (by omega)
      have hc := h.c1_lo
      have hpos : 0 < N cnt cell1 cell2 i := by omega
      have := (hv3 hpos).1
      simp only [upd]
      split
      · exact ⟨by omega, by omega⟩
      · exact hb j hj
    · intro j hj
      by_cases hz : st.bucket i = 0
      · simp only [scanStep, hz, ↓reduceIte]; exact hp j hj
      rw [scanStep_eq _ _ _ _ _ hz]
      simp only
      split
      · simp only [upd]; split
        · exact hlv
        · exact hp j hj
      · exact hp j hj

end scan

/-! ## The placement -/

theorem place_ok (n : Nat) (cnt lab : Nat → Int) (cell1 cell2 bmin bmax : Nat) (S0 : Nat → Int)
    (N : Nat) (hn : n < 2147483647) (hc2 : cell2 < n)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (cnt j).toNat ∧ (cnt j).toNat ≤ bmax)
    (hS : ∀ v, bmin ≤ v → v ≤ bmax → 0 < Nc.N cnt cell1 cell2 v →
      (cell1 : Int) ≤ S0 v ∧ S0 v + Nc.N cnt cell1 cell2 v ≤ cell2 + 1)
    (hlab : ∀ j < n, 0 ≤ lab j ∧ lab j < n) :
    ∀ (k i : Nat) (B W : Nat → Int), cell2 + 1 - i = k → cell1 ≤ i → i ≤ cell2 + 1 →
      PlaceInv n cnt cell1 cell2 bmin bmax S0 i B W →
      (∀ j < N, I32 (B j)) → (∀ j < n, I32 (W j)) →
      PlaceInv n cnt cell1 cell2 bmin bmax S0 (cell2 + 1) (place cnt lab k i B W).1
        (place cnt lab k i B W).2 ∧
      (∀ j < N, I32 ((place cnt lab k i B W).1 j)) ∧ (∀ j < n, I32 ((place cnt lab k i B W).2 j))
  | 0, i, B, W, hk, _, hi, hI, hB, hW => by
    have : i = cell2 + 1 := by omega
    subst this; exact ⟨hI, hB, hW⟩
  | k + 1, i, B, W, hk, hlo, hi, hI, hB, hW => by
    have hle : i ≤ cell2 := by omega
    obtain ⟨hp1, hp2, hI'⟩ := hI.step lab hlo hle hcnt hS (hlab i (by omega))
    refine place_ok n cnt lab cell1 cell2 bmin bmax S0 N hn hc2 hcnt hS hlab k (i + 1) _ _
      (by omega) (by omega) (by omega) hI' ?_ ?_
    · intro j hj
      simp only [upd]; split
      · exact ⟨by omega, by omega⟩
      · exact hB j hj
    · intro j hj
      simp only [upd]; split
      · have := hlab i (by omega); exact ⟨by omega, by omega⟩
      · exact hW j hj

/-! ## The relink -/

theorem relink_bnd (P : Par) (ptn : Nat → Int) (cell1 cell2 : Nat) (nx : Int) (N M : Nat)
    (hnx : I32 nx) (hc2 : cell2 < M) (hM : M ≤ 2147483648) :
    ∀ (k c1 prev : Nat) (C : Nat → Int), (∀ j < N, I32 (C j)) → prev < M →
      (∀ j < N, I32 ((relink P ptn cell1 cell2 nx k c1 prev C).1 j)) ∧
      (relink P ptn cell1 cell2 nx k c1 prev C).2 < M
  | 0, _, _, _, hC, hp => ⟨hC, hp⟩
  | k + 1, c1, prev, C, hC, hp => by
    rw [relink]
    split
    · dsimp only
      split
      · refine relink_bnd P ptn cell1 cell2 nx N M hnx hc2 hM k _ _ _ ?_ (by omega)
        intro j hj
        simp only [upd]
        split
        · exact ⟨by omega, by omega⟩
        · split
          · exact hnx
          · exact hC j hj
      · exact relink_bnd P ptn cell1 cell2 nx N M hnx hc2 hM k _ _ _ hC hp
    · exact ⟨hC, hp⟩

/-! ## `*numcells` along the pass -/

theorem ntCell_nc (P : Par) (sp : Spl) (cell1 cell2 : Nat) (s s1 : St) (b : Bool)
    (h : ntCell P sp cell1 cell2 s = some (s1, b)) : s.numcells ≤ s1.numcells := by
  unfold ntCell at h
  split at h
  · exact absurd h (by simp)
  · rename_i count bucket bmin bmax _
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact Int.le_refl _
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact scan_nc _ _ _ _ _ _

theorem ntCells_nc (P : Par) (sp : Spl) :
    ∀ (k cell1 prev : Nat) (s s' : St), ntCells P sp k cell1 prev s = some s' →
      s.numcells ≤ s'.numcells
  | 0, cell1, _, s, s', h => by
    simp only [ntCells] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; rw [h]; exact Int.le_refl _
  | k + 1, cell1, prev, s, s', h => by
    simp only [ntCells] at h
    split at h
    · split at h
      · exact absurd h (by simp)
      · split at h
        · have := ntCells_nc P sp k _ _ _ _ h
          split at this
          · exact this
          · exact this
        · split at h
          · exact absurd h (by simp)
          · rename_i s1 b hc
            have h2 := ntCells_nc P sp k _ _ _ _ h
            exact Int.le_trans (ntCell_nc P sp _ _ _ _ _ hc) h2
    · simp only [Option.some.injEq] at h; rw [h]; exact Int.le_refl _

/-! ## CT3: `relinkE`, `ntCellsE` -/

theorem ncE_cellEnd_le (ptn : Nat → Int) (level : Int) : ∀ k j, cellEnd ptn level k j ≤ j + k
  | 0, j => by simp [cellEnd]
  | k + 1, j => by
    rw [cellEnd]; split
    · have := ncE_cellEnd_le ptn level k (j + 1); omega
    · omega

theorem relinkE_bnd (P : Par) (ptn : Nat → Int) (cell1 cell2 : Nat) (nx : Int) (N M : Nat)
    (hnx : I32 nx) (hc2 : cell2 < M) (hM : M ≤ 2147483648) (hn : P.n < 2147483648) :
    ∀ (k c1 prev : Nat) (C : Nat → Int), (∀ j < N, I32 (C j)) → prev < M →
      (∀ j < N, I32 ((relinkE P ptn cell1 cell2 nx k c1 prev C).1 j)) ∧
      (relinkE P ptn cell1 cell2 nx k c1 prev C).2 < M
  | 0, _, _, _, hC, hp => ⟨hC, hp⟩
  | k + 1, c1, prev, C, hC, hp => by
    rw [relinkE]
    split
    · rename_i hle
      have hce := ncE_cellEnd_le ptn P.level (P.n - c1) c1
      have hI2 : I32 ((cellEnd ptn P.level (P.n - c1) c1 : Nat) : Int) := ⟨by omega, by omega⟩
      dsimp only
      split
      · have hC1 : ∀ j < N, I32 (upd C (c1 + 1) (cellEnd ptn P.level (P.n - c1) c1 : Int) j) := by
          intro j hj; simp only [upd]; split
          · exact hI2
          · exact hC j hj
        split
        · refine relinkE_bnd P ptn cell1 cell2 nx N M hnx hc2 hM hn k _ _ _ ?_ (by omega)
          intro j hj
          simp only [upd]
          split
          · exact ⟨by omega, by omega⟩
          · split
            · exact hnx
            · have := hC1 j hj; simp only [upd] at this; exact this
        · exact relinkE_bnd P ptn cell1 cell2 nx N M hnx hc2 hM hn k _ _ _ hC1 hp
      · exact relinkE_bnd P ptn cell1 cell2 nx N M hnx hc2 hM hn k _ _ _ hC hp
    · exact ⟨hC, hp⟩

theorem ntCellsE_nc (P : Par) (sp : Spl) :
    ∀ (k cell1 prev : Nat) (s s' : St), ntCellsE P sp k cell1 prev s = some s' →
      s.numcells ≤ s'.numcells
  | 0, cell1, _, s, s', h => by
    simp only [ntCellsE] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; rw [h]; exact Int.le_refl _
  | k + 1, cell1, prev, s, s', h => by
    simp only [ntCellsE] at h
    split at h
    · split at h
      · exact absurd h (by simp)
      · split at h
        · have := ntCellsE_nc P sp k _ _ _ _ h
          split at this
          · exact this
          · exact this
        · split at h
          · exact absurd h (by simp)
          · split at h
            · exact absurd h (by simp)
            · rename_i s1 hc
              have h2 := ntCellsE_nc P sp k _ _ _ _ h
              exact Int.le_trans (ntCell_nc P sp _ _ _ _ _ hc) h2
            · rename_i s1 hc
              have h2 := ntCellsE_nc P sp k _ _ _ _ h
              exact Int.le_trans (ntCell_nc P sp _ _ _ _ _ hc) h2
    · simp only [Option.some.injEq] at h; rw [h]; exact Int.le_refl _

end Track3.Refine.Nc
