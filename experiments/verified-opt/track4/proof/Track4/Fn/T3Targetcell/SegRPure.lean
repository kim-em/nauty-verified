import Track4.Fn.T3Targetcell.Segs

/-!
# Pure facts for the rows loop (KB)

* `kb_pairRow_bounds`, `kb_winRow_bounds`: a row adds `0` or `1` to each count `bucket[v1]`, `v1` in
  `[v1, v2)`, once, and its own count is in `[c2, c2 + (v2 - v1)]`;
* `kb_wRange_bounds`: the window is `lo ≤ hi < m`;
* `kb_rinv_step`: `RInv` from row `v2` to row `v2 + 1`.
-/

namespace Track3.Targetcell

set_option linter.deprecated false

/-- What one row does to the counts. -/
def KbRowB (v1 v2 : Nat) (bk : Nat → Int) (c2 : Int) (r : (Nat → Int) × Int) : Prop :=
  (∀ v, v < v1 ∨ v2 ≤ v → r.1 v = bk v) ∧ (∀ v, bk v ≤ r.1 v ∧ r.1 v ≤ bk v + 1) ∧
    c2 ≤ r.2 ∧ r.2 ≤ c2 + ((v2 - v1 : Nat) : Int)

theorem KbRowB.refl (v1 v2 : Nat) (bk : Nat → Int) (c2 : Int) : KbRowB v1 v2 bk c2 (bk, c2) :=
  ⟨fun _ _ => rfl, fun v => ⟨Int.le_refl _, by show bk v ≤ bk v + 1; omega⟩, Int.le_refl _,
    by show c2 ≤ c2 + _; omega⟩

theorem KbRowB.step {v1 v2 : Nat} {bk : Nat → Int} {c2 dd : Int} {r : (Nat → Int) × Int}
    (hv : v1 < v2) (h0 : 0 ≤ dd) (h1 : dd ≤ 1)
    (h : KbRowB (v1 + 1) v2 (upd bk v1 (bk v1 + dd)) (c2 + dd) r) : KbRowB v1 v2 bk c2 r := by
  obtain ⟨hA, hB, hC, hD⟩ := h
  refine ⟨fun v hv' => ?_, fun v => ?_, by omega, ?_⟩
  · rw [hA v (by omega)]; simp only [upd, if_neg (show v ≠ v1 by omega)]
  · by_cases e : v = v1
    · subst e
      have e2 : upd bk v (bk v + dd) v = bk v + dd := if_pos rfl
      rw [hA v (by omega), e2]; omega
    · have := hB v; simp only [upd, if_neg e] at this; exact this
  · have : ((v2 - (v1 + 1) : Nat) : Int) + 1 = ((v2 - v1 : Nat) : Int) := by omega
    omega

theorem kb_pairRow_bounds (P : Par) (wp : Nat → Int) (nnt a b v2 : Nat) :
    ∀ (k v1 : Nat) (bk : Nat → Int) (c2 : Int),
      KbRowB v1 v2 bk c2 (pairRow P wp nnt a b v2 k v1 bk c2)
  | 0, v1, bk, c2 => KbRowB.refl v1 v2 bk c2
  | k + 1, v1, bk, c2 => by
    by_cases hv : v1 < v2
    · simp only [pairRow, if_pos hv]
      exact KbRowB.step hv (by split <;> decide) (by split <;> decide) (kb_pairRow_bounds P wp nnt a b v2 k _ _ _)
    · simp only [pairRow, if_neg hv]; exact KbRowB.refl v1 v2 bk c2

theorem kb_winRow_bounds (P : Par) (wp : Nat → Int) (ws : Nat → BitVec 64) (nnt lo hi v2 : Nat) :
    ∀ (k v1 : Nat) (bk : Nat → Int) (c2 : Int),
      KbRowB v1 v2 bk c2 (winRow P wp ws nnt lo hi v2 k v1 bk c2)
  | 0, v1, bk, c2 => KbRowB.refl v1 v2 bk c2
  | k + 1, v1, bk, c2 => by
    by_cases hv : v1 < v2
    · simp only [winRow, if_pos hv]
      exact KbRowB.step hv (by split <;> decide) (by split <;> decide)
        (kb_winRow_bounds P wp ws nnt lo hi v2 k _ _ _)
    · simp only [winRow, if_neg hv]; exact KbRowB.refl v1 v2 bk c2

/-- The window of a cell is `lo ≤ hi < m`. -/
theorem kb_wRange_bounds (P : Par) (hlab : ∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n)
    (hnm : P.n ≤ 64 * P.m) (hlast : P.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j lo hi lo' hi' : Nat), j + 1 < P.n → lo ≤ hi → hi < P.m →
      wRange P k j lo hi = some (lo', hi') → lo' ≤ hi' ∧ hi' < P.m
  | 0, _, _, _, _, _, _, _, _, h => by simp [wRange] at h
  | k + 1, j, lo, hi, lo', hi', hj, hl, hh, h => by
    have hw := hlab (j + 1) hj
    have hwm : (P.lab (j + 1)).toNat / 64 < P.m := by
      have : (P.lab (j + 1)).toNat < P.n := (Int.toNat_lt hw.1).mpr hw.2
      omega
    simp only [wRange] at h
    split at h
    · rename_i hp
      have hj2 : j + 2 < P.n := by
        by_cases e : j + 1 = P.n - 1
        · rw [e] at hp; omega
        · omega
      refine kb_wRange_bounds P hlab hnm hlast k (j + 1) _ _ lo' hi' (by omega) ?_ ?_ h
      · split <;> split <;> omega
      · split <;> omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      constructor
      · split <;> split <;> omega
      · split <;> omega

/-- `RInv` after row `v2`: the starts unchanged, the counts bumped by at most one, row `v2`'s
own count `c ∈ [0, v2]`. -/
theorem kb_rinv_step {P : TP} {nnt v2 : Nat} {s s' : St} (hI : RInv P nnt v2 s) (hv : v2 < nnt)
    (bk : Nat → Int) (c : Int) (hb : ∀ v, s.bucket v ≤ bk v ∧ bk v ≤ s.bucket v + 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ v2) (hwp : s'.workperm = s.workperm)
    (hbk : s'.bucket = upd bk v2 c) : RInv P nnt (v2 + 1) s' where
  nnt1 := hI.nnt1
  nnt2 := hI.nnt2
  v21 := by omega
  v2n := by omega
  wpS := by rw [hwp]; exact hI.wpS
  wpC := by rw [hwp]; exact hI.wpC
  bk := by
    intro v hv'
    rw [hbk]
    by_cases e : v = v2
    · subst e
      have e2 : upd bk v c v = c := if_pos rfl
      rw [e2]; omega
    · simp only [upd, if_neg e]
      have := hI.bk v hv'; have := hb v
      omega

end Track3.Targetcell
