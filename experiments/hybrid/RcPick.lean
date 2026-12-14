import RcImg

/-!
# The splitter search against the model's `pick`

The four exits of `search` (`RcLoopsB`) are the model's `RefineCore.pick`: the hint is in
`active` (`pick_hit`); the first scan finds word `j`, whose first bit after the hint is
`64 j + clz` (`pick_scan`); the first scan finds nothing and the second finds word `j`
(`pick_wrap`); both find nothing (`pick_empty`). `bit c` is bit `c % 64` counted from the most
significant end (`and_bit_ne`); `clz` is the first such bit set (`clz_first`); `bit h - 1` keeps
the bits after `h % 64` (`getMsbD_mask`). `nextElt` is the least element at or after its start
(`nextElt_some`, `nextElt_none`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.RefineCells (bit isElt)
open NautyVerified.RefineCore (nextElt pick)

theorem getMsbD_one' (j : Nat) : (1#64).getMsbD j = decide (j = 63) := by
  rw [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_one]
  by_cases h : j < 64 <;> simp [h] <;> omega

theorem getMsbD_bit (c j : Nat) (hj : j < 64) : (bit c).getMsbD j = decide (j = c % 64) := by
  have hk : c % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold bit
  generalize c % 64 = k at *
  rw [BitVec.getMsbD_ushiftRight, BitVec.getMsbD_shiftLeft, getMsbD_one']
  by_cases h : j < k
  · simp [h]; omega
  · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
    by_cases h' : j = k <;> simp [h'] <;> omega

theorem and_eq_zero_iff (x y : BitVec 64) : x &&& y = 0 ↔ ∀ j < 64, ¬ (x.getMsbD j = true ∧ y.getMsbD j = true) := by
  constructor
  · intro h j hj ⟨h1, h2⟩
    have := congrArg (fun z => z.getMsbD j) h
    simp [h1, h2] at this
  · intro h
    apply BitVec.eq_of_getMsbD_eq
    intro j hj
    simp only [BitVec.getMsbD_and, BitVec.getMsbD_zero]
    cases h1 : x.getMsbD j <;> cases h2 : y.getMsbD j <;> simp
    exact h j hj ⟨h1, h2⟩

/-- `x &&& bit c ≠ 0` is bit `c % 64` of `x`, counted from the top. -/
theorem and_bit_ne (x : BitVec 64) (c : Nat) : x &&& bit c ≠ 0 ↔ x.getMsbD (c % 64) = true := by
  have hk : c % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Ne, and_eq_zero_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hx
    apply h
    intro j hj ⟨h1, h2⟩
    rw [getMsbD_bit c j hj] at h2
    have : j = c % 64 := by simpa using h2
    subst this
    exact hx h1
  · intro hx h
    exact h (c % 64) hk ⟨hx, by rw [getMsbD_bit c _ hk]; simp⟩

theorem isElt_iff (a : Nat → BitVec 64) (c : Nat) : isElt a c = true ↔ (a (c / 64)).getMsbD (c % 64) = true := by
  rw [← and_bit_ne]; unfold isElt; simp

/-- `clz` is the first bit set, from the top. -/
theorem clz_first {x : BitVec 64} (hx : x ≠ 0) :
    x.clz.toNat < 64 ∧ x.getMsbD x.clz.toNat = true ∧ ∀ j < x.clz.toNat, x.getMsbD j = false := by
  have hcl : x.clz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx
  have h1 := BitVec.getLsbD_true_clz_of_ne_zero (w := 64) (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  refine ⟨hcl, ?_, ?_⟩
  · rw [BitVec.getMsbD_eq_getLsbD]
    simp only [hcl, decide_true, Bool.true_and]
    simpa using h1
  · intro j hj
    rw [BitVec.getMsbD_eq_getLsbD]
    simp only [show j < 64 by omega, decide_true, Bool.true_and]
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))

theorem mask_bits' : ∀ t < 64, (0x7FFFFFFFFFFFFFFF#64).getMsbD t = decide (0 < t) := by decide

theorem bit_sub_one : ∀ k : Fin 64, (1#64 <<< 63) >>> k.val - 1 = 0x7FFFFFFFFFFFFFFF#64 >>> k.val := by decide

/-- `bit h - 1` keeps the bits after `h % 64`. -/
theorem getMsbD_mask (h j : Nat) (hj : j < 64) : (bit h - 1).getMsbD j = decide (h % 64 < j) := by
  have hk : h % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold bit
  rw [show h % 64 = (⟨h % 64, hk⟩ : Fin 64).val from rfl, bit_sub_one, BitVec.getMsbD_ushiftRight]
  simp only
  by_cases hc : j < h % 64
  · simp [hc]; omega
  · simp only [hc, decide_false, Bool.not_false, Bool.true_and]
    rw [mask_bits' _ (by omega)]
    by_cases h' : h % 64 < j <;> simp [h'] <;> omega

/-! ## `nextElt` -/

theorem nextElt_some (a : Nat → BitVec 64) (m : Nat) :
    ∀ (fuel v e : Nat), v ≤ e → e < 64 * m → isElt a e = true → (∀ u, v ≤ u → u < e → isElt a u = false) →
      e - v < fuel → nextElt a m fuel v = some e := by
  intro fuel
  induction fuel with
  | zero => intro v e _ _ _ _ h; omega
  | succ f ih =>
    intro v e hve he hel hno hf
    rw [nextElt, if_pos (by omega)]
    by_cases hs : v % 64 = 0 ∧ a (v / 64) = 0
    · rw [if_pos hs]
      have hge : v + 64 ≤ e := by
        apply Nat.le_of_not_lt
        intro hlt
        have := (isElt_iff a e).mp hel
        rw [show e / 64 = v / 64 by omega, hs.2] at this
        simp at this
      exact ih (v + 64) e hge he hel (fun u h1 h2 => hno u (by omega) h2) (by omega)
    · rw [if_neg hs]
      by_cases hv : isElt a v = true
      · rw [if_pos hv]
        by_cases hve' : v = e
        · rw [hve']
        · have := hno v (Nat.le_refl _) (by omega); rw [this] at hv; cases hv
      · rw [if_neg hv]
        have hne : v ≠ e := fun h => hv (h ▸ hel)
        exact ih (v + 1) e (by omega) he hel (fun u h1 h2 => hno u (by omega) h2) (by omega)

theorem nextElt_none (a : Nat → BitVec 64) (m : Nat) :
    ∀ (fuel v : Nat), (∀ u, v ≤ u → u < 64 * m → isElt a u = false) → 64 * m - v < fuel →
      nextElt a m fuel v = none := by
  intro fuel
  induction fuel with
  | zero => intro v _ _; rfl
  | succ f ih =>
    intro v hno hf
    rw [nextElt]
    by_cases hv : v < 64 * m
    · rw [if_pos hv]
      by_cases hs : v % 64 = 0 ∧ a (v / 64) = 0
      · rw [if_pos hs]
        cases f with
        | zero => rfl
        | succ f' => exact ih (v + 64) (fun u h1 h2 => hno u (by omega) h2) (by omega)
      · rw [if_neg hs, if_neg (by rw [hno v (Nat.le_refl _) hv]; simp)]
        cases f with
        | zero => rfl
        | succ f' => exact ih (v + 1) (fun u h1 h2 => hno u (by omega) h2) (by omega)
    · rw [if_neg hv]

/-! ## The exits of the search -/

theorem pick_hit (m : Nat) (act : Nat → BitVec 64) (h : Nat) (hb : act (h / 64) &&& bit h ≠ 0) :
    pick m act h = some h := by
  unfold pick
  rw [if_pos (by unfold isElt; simpa using hb)]

/-- No element in word `i` of the scan, at or after `h + 1`. -/
theorem scan_zero_no (act : Nat → BitVec 64) (h i : Nat) (hi : h / 64 ≤ i) (hz : scanWords act h i = 0)
    (u : Nat) (hu1 : h + 1 ≤ u) (hu : u / 64 = i) : isElt act u = false := by
  have hk : u % 64 < 64 := Nat.mod_lt _ (by decide)
  cases he : isElt act u
  · rfl
  · exfalso
    have hx := (isElt_iff act u).mp he
    rw [hu] at hx
    unfold scanWords at hz
    split at hz
    · rename_i hih
      have := (and_eq_zero_iff _ _).mp hz (u % 64) hk
      apply this ⟨hx, ?_⟩
      rw [getMsbD_mask _ _ hk]; simp; omega
    · rw [hz] at hx; simp at hx

theorem not_elt_h (act : Nat → BitVec 64) (h : Nat) (hb : act (h / 64) &&& bit h = 0) : isElt act h = false := by
  unfold isElt; simp [hb]

theorem pick_scan (m : Nat) (act : Nat → BitVec 64) (h : Nat) (hhm : h < 64 * m)
    (hb : act (h / 64) &&& bit h = 0) (j : Nat) (h1 : h / 64 ≤ j) (h2 : j < m)
    (hz : ∀ i, h / 64 ≤ i → i < j → scanWords act h i = 0) (hj : scanWords act h j ≠ 0) :
    pick m act h = some (64 * j + (scanWords act h j).clz.toNat) := by
  obtain ⟨hcl, hset, hbefore⟩ := clz_first hj
  have hw : (64 * j + (scanWords act h j).clz.toNat) / 64 = j := by omega
  have hm : (64 * j + (scanWords act h j).clz.toNat) % 64 = (scanWords act h j).clz.toNat := by omega
  -- the found bit is an element after `h`
  have hsw : ∀ k, (scanWords act h j).getMsbD k = true → (act j).getMsbD k = true ∧ (j = h / 64 → h % 64 < k) := by
    intro k hk
    have hk64 : k < 64 := by
      apply Nat.lt_of_not_le; intro hc; rw [BitVec.getMsbD_of_ge _ _ hc] at hk; cases hk
    unfold scanWords at hk
    split at hk
    · rename_i hjh
      rw [BitVec.getMsbD_and, getMsbD_mask _ _ hk64] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact ⟨hk.1, fun _ => hk.2⟩
    · exact ⟨hk, fun e => absurd e (by assumption)⟩
  obtain ⟨hel, hafter⟩ := hsw _ hset
  unfold pick
  rw [if_neg (by rw [not_elt_h act h hb]; simp)]
  rw [nextElt_some act m _ (h + 1) (64 * j + (scanWords act h j).clz.toNat) ?_ (by omega) ?_ ?_ (by omega)]
  · by_cases hjh : j = h / 64
    · have := hafter hjh; omega
    · omega
  · rw [isElt_iff, hw, hm]; exact hel
  · intro u hu1 hu2
    by_cases huj : u / 64 = j
    · cases he : isElt act u
      · rfl
      · exfalso
        have hx := (isElt_iff act u).mp he
        rw [huj] at hx
        have hu64 : u % 64 < (scanWords act h j).clz.toNat := by omega
        have := hbefore _ hu64
        unfold scanWords at this
        split at this
        · rename_i hjh
          rw [BitVec.getMsbD_and, hx, getMsbD_mask _ _ (by omega)] at this
          simp at this; omega
        · rw [hx] at this; cases this
    · exact scan_zero_no act h (u / 64) (by omega) (hz _ (by omega) (by omega)) u hu1 rfl

theorem scan_none (m : Nat) (act : Nat → BitVec 64) (h : Nat)
    (hz : ∀ i, h / 64 ≤ i → i < m → scanWords act h i = 0) :
    ∀ u, h + 1 ≤ u → u < 64 * m → isElt act u = false :=
  fun u h1 h2 => scan_zero_no act h (u / 64) (by omega) (hz _ (by omega) (by omega)) u h1 rfl

theorem pick_wrap (m : Nat) (act : Nat → BitVec 64) (h : Nat)
    (hb : act (h / 64) &&& bit h = 0) (hz : ∀ i, h / 64 ≤ i → i < m → scanWords act h i = 0)
    (j : Nat) (h2 : j < m) (hz' : ∀ i, i < j → act i = 0) (hj : act j ≠ 0) :
    pick m act h = some (64 * j + (act j).clz.toNat) := by
  obtain ⟨hcl, hset, hbefore⟩ := clz_first hj
  unfold pick
  rw [if_neg (by rw [not_elt_h act h hb]; simp), nextElt_none act m _ (h + 1) (scan_none m act h hz) (by omega)]
  simp only
  rw [nextElt_some act m _ 0 (64 * j + (act j).clz.toNat) (Nat.zero_le _) (by omega) ?_ ?_ (by omega)]
  · rw [isElt_iff, show (64 * j + (act j).clz.toNat) / 64 = j by omega,
      show (64 * j + (act j).clz.toNat) % 64 = (act j).clz.toNat by omega]
    exact hset
  · intro u _ hu2
    cases he : isElt act u
    · rfl
    · exfalso
      have hx := (isElt_iff act u).mp he
      by_cases huj : u / 64 = j
      · rw [huj, hbefore _ (by omega)] at hx; cases hx
      · rw [hz' _ (by omega)] at hx; simp at hx

theorem pick_empty (m : Nat) (act : Nat → BitVec 64) (h : Nat)
    (hb : act (h / 64) &&& bit h = 0) (hz : ∀ i, h / 64 ≤ i → i < m → scanWords act h i = 0)
    (hz' : ∀ i, i < m → act i = 0) : pick m act h = none := by
  unfold pick
  rw [if_neg (by rw [not_elt_h act h hb]; simp), nextElt_none act m _ (h + 1) (scan_none m act h hz) (by omega)]
  simp only
  rw [nextElt_none act m _ 0 (fun u _ hu => by
    unfold isElt; rw [hz' _ (by omega)]; simp) (by omega)]

end NautyVerified.Hybrid.RcAsm
