import BcModel
import BcWindowB

/-!
# The window test as a vertex scan

For a cell `lab[s .. e]` (`ptn[t] > level` for `s ≤ t < e`, `ptn[e] ≤ level`), the window path's
workset is `EMPTYSET` then `ADDELEMENT` of the cell's elements, and its window `[wlo, wn)` holds
every nonzero word. The model's window test `winT` of a row then holds iff the row's membership
`memb` is not constant over the cell: some `lab[t]`, `s < t ≤ e`, differs from `lab[s]`
(`winT_vertex`). This is what the vertex scan `.Lvv1` computes.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit addElt)

/-- `ISELEMENT(gr, a)`. -/
def memb (gr : Nat → BitVec 64) (a : Nat) : Bool := (gr (a / 64)).getLsbD (63 - a % 64)

theorem clear_ws : ∀ k i (st : St) w, (clear k i st).workset w = if i ≤ w ∧ w < i + k then 0#64 else st.workset w
  | 0, i, st, w => by simp only [clear]; rw [if_neg (by omega)]
  | k + 1, i, st, w => by
    simp only [clear]
    rw [clear_ws k (i + 1)]
    simp only [upd]
    by_cases h1 : i + 1 ≤ w ∧ w < i + 1 + k
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases e : w = i
      · subst e; rw [if_pos rfl, if_pos (by omega)]
      · rw [if_neg e, if_neg (by omega)]

theorem getLsbD_addElt (ws : Nat → BitVec 64) (c w x : Nat) (hx : x < 64) :
    (addElt ws c w).getLsbD x = ((ws w).getLsbD x || decide (c / 64 = w ∧ x = 63 - c % 64)) := by
  have hc : c % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [addElt, upd]
  by_cases e : w = c / 64
  · subst e
    simp only [↓reduceIte, BitVec.getLsbD_or, getLsbD_bit, true_and]
    congr 1
    apply decide_eq_decide.mpr; omega
  · rw [if_neg e]
    simp [show ¬ c / 64 = w from fun h => e h.symm]

/-- The cell `addCell` adds: `lab[j .. e]`, with `e` the end of the `ptn` scan. -/
theorem addCell_spec (P : Par) : ∀ k j (st res : St), addCell P k j st = some res →
    ∃ e, j ≤ e ∧ (∀ t, j ≤ t → t < e → P.level < P.ptn t) ∧ P.ptn e ≤ P.level ∧
      ∀ w x, x < 64 → ((res.workset w).getLsbD x = true ↔ ((st.workset w).getLsbD x = true ∨
        ∃ t, j ≤ t ∧ t ≤ e ∧ (P.lab t).toNat / 64 = w ∧ x = 63 - (P.lab t).toNat % 64))
  | 0, _, _, _, h => by cases h
  | k + 1, j, st, res, h => by
    simp only [addCell] at h
    split at h
    · rename_i hp
      obtain ⟨e, h1, h2, h3, h4⟩ := addCell_spec P k (j + 1) _ res h
      refine ⟨e, by omega, fun t ht1 ht2 => ?_, h3, fun w x hx => ?_⟩
      · by_cases et : t = j
        · subst et; omega
        · exact h2 t (by omega) ht2
      · rw [h4 w x hx]
        dsimp only
        rw [getLsbD_addElt _ _ _ _ hx]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h5 | ⟨h5, h6⟩) | ⟨t, t1, t2, t3, t4⟩)
          · exact .inl h5
          · exact .inr ⟨j, Nat.le_refl _, by omega, h5, h6⟩
          · exact .inr ⟨t, by omega, t2, t3, t4⟩
        · rintro (h5 | ⟨t, t1, t2, t3, t4⟩)
          · exact .inl (.inl h5)
          · by_cases et : t = j
            · subst et; exact .inl (.inr ⟨t3, t4⟩)
            · exact .inr ⟨t, by omega, t2, t3, t4⟩
    · rename_i hp
      cases h
      refine ⟨j, Nat.le_refl _, fun t h1 h2 => by omega, by omega, fun w x hx => ?_⟩
      dsimp only
      rw [getLsbD_addElt _ _ _ _ hx]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h5 | ⟨h5, h6⟩)
        · exact .inl h5
        · exact .inr ⟨j, Nat.le_refl _, Nat.le_refl _, h5, h6⟩
      · rintro (h5 | ⟨t, t1, t2, t3, t4⟩)
        · exact .inl h5
        · obtain rfl : t = j := by omega
          exact .inr ⟨t3, t4⟩

/-- The end of a `ptn` scan is unique. -/
theorem cell_end_unique (P : Par) (j e e' : Nat) (h1 : j ≤ e) (h2 : ∀ t, j ≤ t → t < e → P.level < P.ptn t)
    (h3 : P.ptn e ≤ P.level) (h1' : j ≤ e') (h2' : ∀ t, j ≤ t → t < e' → P.level < P.ptn t)
    (h3' : P.ptn e' ≤ P.level) : e = e' := by
  by_cases hl : e < e'
  · have := h2' e h1 hl; omega
  · by_cases hl' : e' < e
    · have := h2 e' h1' hl'; omega
    · omega

theorem lastNz_zero (ws : Nat → BitVec 64) : ∀ k j wn, lastNz ws k j = some wn →
    ∀ t, wn ≤ t → t < j → ws t = 0#64
  | 0, _, _, h => by cases h
  | k + 1, j, wn, h => by
    simp only [lastNz] at h
    split at h
    · cases h
    · split at h
      · rename_i hj h0
        have hz := lastNz_zero ws k (j - 1) wn h
        have hle := (lastNz_spec ws k (j - 1) wn h).2.1
        intro t ht1 ht2
        by_cases e : t = j - 1
        · subst e; exact h0
        · exact hz t ht1 (by omega)
      · cases h
        intro t ht1 ht2; omega

theorem and_zero_iff (a b : BitVec 64) : a &&& b = 0#64 ↔ ∀ x < 64, ¬ (a.getLsbD x = true ∧ b.getLsbD x = true) := by
  constructor
  · intro e x hx ⟨h1, h2⟩
    have := congrArg (fun y => y.getLsbD x) e
    simp only [BitVec.getLsbD_and, h1, h2, BitVec.getLsbD_zero] at this
    simp at this
  · intro H
    apply BitVec.eq_of_getLsbD_eq
    intro x hx
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases h1 : a.getLsbD x <;> cases h2 : b.getLsbD x <;> simp
    exact H x hx ⟨h1, h2⟩

section
variable (P : Par) (m s e : Nat) (ws : Nat → BitVec 64) (wlo wn : Nat)
  (hlab : ∀ t, s ≤ t → t ≤ e → (P.lab t).toNat / 64 < m)
  (hws : ∀ w x, w < m → x < 64 → ((ws w).getLsbD x = true ↔
    ∃ t, s ≤ t ∧ t ≤ e ∧ (P.lab t).toNat / 64 = w ∧ x = 63 - (P.lab t).toNat % 64))
  (hlo : ∀ t, t < wlo → ws t = 0#64) (hhi : ∀ t, wn ≤ t → t < m → ws t = 0#64) (hwn : wn ≤ m)
include hlab hws hlo hhi hwn

/-- Some word of the window meets the row (`setword1 != 0`) iff some element of the cell is in it. -/
theorem window_meets (gr : Nat → BitVec 64) (f : BitVec 64 → BitVec 64) (b : Bool)
    (hf : ∀ y x, x < 64 → (f y).getLsbD x = (y.getLsbD x == b)) :
    (∀ t < wn - wlo, ws (wlo + t) &&& f (gr (wlo + t)) = 0#64) ↔
      ∀ t, s ≤ t → t ≤ e → memb gr (P.lab t).toNat ≠ b := by
  constructor
  · intro H t t1 t2 hm
    have hw := hlab t t1 t2
    generalize hwv : (P.lab t).toNat / 64 = w at hw
    have hx : 63 - (P.lab t).toNat % 64 < 64 := by omega
    have hb := (hws w _ hw hx).mpr ⟨t, t1, t2, hwv, rfl⟩
    have h1 : wlo ≤ w := by
      by_cases c : wlo ≤ w
      · exact c
      · have := hlo w (by omega); rw [this] at hb; simp at hb
    have h2 : w < wn := by
      by_cases c : w < wn
      · exact c
      · have := hhi w (by omega) hw; rw [this] at hb; simp at hb
    have := (and_zero_iff _ _).mp (H (w - wlo) (by omega)) (63 - (P.lab t).toNat % 64) hx
    rw [show wlo + (w - wlo) = w by omega] at this
    apply this
    refine ⟨hb, ?_⟩
    rw [hf _ _ hx]
    unfold memb at hm
    rw [hwv] at hm
    rw [hm]; simp
  · intro H t ht
    rw [and_zero_iff]
    intro x hx ⟨h1, h2⟩
    have hwm : wlo + t < m := by omega
    obtain ⟨u, u1, u2, u3, u4⟩ := (hws _ x hwm hx).mp h1
    apply H u u1 u2
    rw [hf _ _ hx] at h2
    unfold memb
    rw [u3, ← u4]
    cases hg : (gr (wlo + t)).getLsbD x <;> cases b <;> simp_all

/-- `winT` as a vertex scan of the cell. -/
theorem winT_vertex (nnt : Nat) (wp : Nat → Int) (j : Nat) :
    winT P nnt wlo wn ws wp j = true ↔
      ∃ t, s < t ∧ t ≤ e ∧ memb (row P (wp (nnt + j)).toNat) (P.lab t).toNat ≠
        memb (row P (wp (nnt + j)).toNat) (P.lab s).toNat := by
  unfold winT
  dsimp only
  generalize row P (wp (nnt + j)).toNat = gr
  have A := window_meets P m s e ws wlo wn hlab hws hlo hhi hwn gr id true (fun y x _ => by simp)
  have B := window_meets P m s e ws wlo wn hlab hws hlo hhi hwn gr (fun y => ~~~y) false
    (fun y x hx => by simp [BitVec.getLsbD_not, hx])
  simp only [id] at A B
  rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne, Ne, Ne, orDown_fst, orDown_snd]
  simp only [true_and]
  rw [A, B]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Classical.not_forall, Classical.not_not] at h1 h2
    obtain ⟨t1, a1, b1, c1⟩ := h1
    obtain ⟨t2, a2, b2, c2⟩ := h2
    cases hs : memb gr (P.lab s).toNat
    · by_cases e1 : t1 = s
      · subst e1; rw [hs] at c1; cases c1
      · exact ⟨t1, by omega, b1, by rw [c1]; simp⟩
    · by_cases e2 : t2 = s
      · subst e2; rw [hs] at c2; cases c2
      · exact ⟨t2, by omega, b2, by rw [c2]; simp⟩
  · rintro ⟨t, t1, t2, ht⟩
    have hse : s ≤ e := by omega
    constructor
    · intro H
      have a := H t (by omega) t2
      have b := H s (Nat.le_refl _) hse
      cases h1 : memb gr (P.lab t).toNat <;> cases h2 : memb gr (P.lab s).toNat <;> simp_all
    · intro H
      have a := H t (by omega) t2
      have b := H s (Nat.le_refl _) hse
      cases h1 : memb gr (P.lab t).toNat <;> cases h2 : memb gr (P.lab s).toNat <;> simp_all

end

end NautyVerified.Hybrid.BcAsm
