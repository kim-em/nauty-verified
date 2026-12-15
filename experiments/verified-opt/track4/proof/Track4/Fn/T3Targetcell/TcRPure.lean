import Track4.Fn.T3Targetcell.PureRow

/-!
# The rows loop does not depend on the incoming `workset` (iteration 11)

`t3_tcR`'s W1w and Wv paths leave `workset` with other contents than the C's (a work array).
The model's `rows` only reads `workset` in a window after clearing it (W2) and filling it (W3),
so its counts and starts do not depend on the incoming `workset`: `rows_ws`.
-/

namespace Track3.Targetcell

/-- `ws1`, `ws2` agree on the words `lo .. hi`. -/
def WAgree (lo hi : Nat) (ws1 ws2 : Nat → BitVec 64) : Prop :=
  ∀ w, lo ≤ w → w ≤ hi → ws1 w = ws2 w

theorem WAgree.addElt {lo hi : Nat} {ws1 ws2 : Nat → BitVec 64} (h : WAgree lo hi ws1 ws2)
    (c : Nat) : WAgree lo hi (addElt ws1 c) (addElt ws2 c) := by
  intro w h1 h2
  show upd ws1 (c / 64) (ws1 (c / 64) ||| bit c) w = upd ws2 (c / 64) (ws2 (c / 64) ||| bit c) w
  unfold upd
  split
  · rename_i e; subst e; rw [h _ h1 h2]
  · exact h w h1 h2

theorem wFill_agree (P : Par) {lo hi : Nat} :
    ∀ (k j : Nat) (ws1 ws2 r1 : Nat → BitVec 64), WAgree lo hi ws1 ws2 →
      wFill P k j ws1 = some r1 → ∃ r2, wFill P k j ws2 = some r2 ∧ WAgree lo hi r1 r2 := by
  intro k
  induction k with
  | zero => intro j ws1 ws2 r1 _ h; simp [wFill] at h
  | succ k ih =>
    intro j ws1 ws2 r1 ha h
    simp only [wFill] at h ⊢
    split at h
    · rename_i hp
      rw [if_pos hp]
      exact ih (j + 1) _ _ r1 (ha.addElt _) h
    · rename_i hp
      rw [if_neg hp]
      exact ⟨_, rfl, by rw [← Option.some.inj h]; exact ha.addElt _⟩

theorem wClear_agree (hi lo : Nat) (ws1 ws2 : Nat → BitVec 64) :
    WAgree lo hi (wClear hi (hi + 1 - lo) lo ws1) (wClear hi (hi + 1 - lo) lo ws2) := by
  intro w h1 h2
  rw [Pure.wClear_spec hi _ lo ws1 (Nat.le_refl _), Pure.wClear_spec hi _ lo ws2 (Nat.le_refl _),
    if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩]

theorem winWords_agree (P : Par) {lo hi : Nat} {ws1 ws2 : Nat → BitVec 64}
    (ha : WAgree lo hi ws1 ws2) (r : Nat) :
    ∀ (k w : Nat) (s1 s2 : BitVec 64), lo ≤ w →
      winWords P ws1 r hi k w s1 s2 = winWords P ws2 r hi k w s1 s2 := by
  intro k
  induction k with
  | zero => intro w s1 s2 _; rfl
  | succ k ih =>
    intro w s1 s2 hw
    simp only [winWords]
    split
    · rename_i hh
      rw [ha w hw hh]
      exact ih (w + 1) _ _ (by omega)
    · rfl

theorem winRow_agree (P : Par) (wp : Nat → Int) {lo hi : Nat} {ws1 ws2 : Nat → BitVec 64}
    (ha : WAgree lo hi ws1 ws2) (nnt v2 : Nat) :
    ∀ (k v1 : Nat) (bk : Nat → Int) (c2 : Int),
      winRow P wp ws1 nnt lo hi v2 k v1 bk c2 = winRow P wp ws2 nnt lo hi v2 k v1 bk c2 := by
  intro k
  induction k with
  | zero => intro v1 bk c2; rfl
  | succ k ih =>
    intro v1 bk c2
    simp only [winRow]
    split
    · rw [winWords_agree P ha _ _ lo 0 0 (Nat.le_refl _)]
      exact ih _ _ _
    · rfl

/-- **`rows` does not read the incoming `workset`**: from any other `workset` it ends in the
same state up to `workset`. -/
theorem rows_ws (P : Par) (nnt : Nat) :
    ∀ (k v2 : Nat) (s s' : St), rows P nnt k v2 s = some s' →
      ∀ w, ∃ w', rows P nnt k v2 { s with ws := w } = some { s' with ws := w' } := by
  intro k
  induction k with
  | zero =>
    intro v2 s s' h w
    simp only [rows, Option.some.injEq] at h
    subst h
    exact ⟨w, rfl⟩
  | succ k ih =>
    intro v2 s s' h w
    simp only [rows] at h ⊢
    split at h
    · rename_i hv
      rw [if_pos hv]
      try simp only at h ⊢
      split at h
      · rename_i hp
        rw [if_pos hp]
        exact ih _ _ _ h w
      · rename_i hp
        rw [if_neg hp]
        split at h
        · exact absurd h (by simp)
        rename_i lo hi hwr
        try simp only [hwr]
        try simp only
        split at h
        · exact absurd h (by simp)
        rename_i ws1 hwf
        obtain ⟨ws2, hwf2, hag⟩ := wFill_agree P _ _ _ _ ws1 (wClear_agree hi lo s.ws w) hwf
        simp only [hwf2]
        try simp only
        simp only [← winRow_agree P s.workperm hag nnt v2]
        exact ih _ _ _ h ws2
    · rename_i hv
      rw [if_neg hv]
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨w, rfl⟩

end Track3.Targetcell
