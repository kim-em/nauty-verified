import Track4.Fn.T3Refine.TrivPart

/-!
# `t3_rout` (iteration 12, DM-T1/T2): the deferred `lab[c1]` store, model side

Inside `t3_rout`'s run of out-steps at a fixed `c1`, the model's `lab` (the C's array) and the
machine's array differ at most at `c1`: the C stores `lab[c1]` at every step, the machine keeps
it in `rcx` and stores it once at the end of the run. `Held m lab c1` says the memory `m` agrees
with the model `lab` except at `c1`. Inside the run every load and store is at
`c2` or `c2 - 1`, both `> c1`; every exit first stores `rcx = lab[c1]` at `c1`.
`trivial_deferred_store_committed` collects the two facts the proof uses.
-/

namespace Track3.Refine


/-- The memory `m` holds the model's `lab` except (possibly) at `c1`, whose model value is in a
register. -/
def Held (m lab : Nat → Int) (c1 : Nat) : Prop := ∀ i, i ≠ c1 → m i = lab i

theorem held_refl (lab : Nat → Int) (c1 : Nat) : Held lab lab c1 := fun _ _ => rfl

/-- **The deferred `lab[c1]` store is committed.** While the store is pending (`Held m lab c1`,
`lab[c1]` in `rcx`): (1) a read of the memory at any index `i ≠ c1` (in the run: `c2`,
`c2 - 1`, both `> c1`) returns the model's value, and (2) the store of the register's value
`lab c1` at `c1`, which every exit of the run performs before it leaves `t3_rout`, makes the
memory equal to the model's `lab`. -/
theorem trivial_deferred_store_committed {m lab : Nat → Int} {c1 : Nat} (h : Held m lab c1) :
    (∀ i, i ≠ c1 → m i = lab i) ∧ upd m c1 (lab c1) = lab := by
  refine ⟨h, funext fun i => ?_⟩
  simp only [upd]
  split
  · subst i; rfl
  · exact h i (by assumption)

/-- The run's out-step on the held memory: storing `lab[c1]` (the register) at `c2 ≠ c1` gives
the held memory of the model's swap. -/
theorem held_swap {m lab : Nat → Int} {c1 c2 : Nat} (h : Held m lab c1) (hne : c2 ≠ c1) :
    Held (upd m c2 (lab c1)) (upd (upd lab c1 (lab c2)) c2 (lab c1)) c1 := by
  intro i hi
  simp only [upd]
  split
  · rfl
  · exact h i hi

/-- The swap's new `lab[c1]` is the old `lab[c2]`. -/
theorem swap_c1 (lab : Nat → Int) {c1 c2 : Nat} (hne : c2 ≠ c1) :
    upd (upd lab c1 (lab c2)) c2 (lab c1) c1 = lab c2 := by
  simp [upd, Ne.symm hne]

theorem TvLabOk.held {P : TP} {m lab : Nat → Int} {c1 : Nat} (hl : TvLabOk P lab)
    (h : Held m lab c1) {i : Nat} (hi : i < P.n) (hne : i ≠ c1) : 0 ≤ m i ∧ m i < P.n := by
  rw [h i hne]; exact hl i hi

/-- `TvLabOk.swap` without the layout. -/
theorem TvLabOk.swap' {P : TP} {lab : Nat → Int} (h : TvLabOk P lab) {a b : Nat} (ha : a < P.n)
    (hb : b < P.n) : TvLabOk P (upd (upd lab a (lab b)) b (lab a)) := by
  intro i hi
  simp only [upd]
  split
  · exact h a ha
  · split
    · exact h b hb
    · exact h i hi

/-! ## `split`'s steps -/

/-- `split` with `c1 > c2` returns at once (`split_gt` without the layout). -/
theorem split_gt' (P : Par) (v k : Nat) (lab : Nat → Int) (c1 c2 : Int) (h : ¬ c1 ≤ c2) :
    split P v k lab c1 c2 = some (lab, c1, c2) := by
  cases k <;> simp only [split, h, ↓reduceIte]

/-- An out-step of `split` (`lab[c1]` not in the row): swap `lab[c1]`, `lab[c2]`, `--c2`. -/
theorem split_out (P : Par) (v k : Nat) (lab : Nat → Int) (c1 c2 : Nat) (h : c1 ≤ c2)
    (ha : adj P v (lab c1).toNat = false) :
    split P v (k + 1) lab c1 c2 =
      split P v k (upd (upd lab c1 (lab c2)) c2 (lab c1)) c1 ((c2 : Int) - 1) := by
  simp only [split, show ((c1 : Int) ≤ c2) by omega, ↓reduceIte, Int.toNat_natCast, ha,
    Bool.false_eq_true]

/-- An in-step of `split` (`lab[c1]` in the row): `++c1`. -/
theorem split_in (P : Par) (v k : Nat) (lab : Nat → Int) (c1 : Nat) (c2 : Int) (h : (c1 : Int) ≤ c2)
    (ha : adj P v (lab c1).toNat = true) :
    split P v (k + 1) lab c1 c2 = split P v k lab ((c1 : Int) + 1) c2 := by
  simp only [split, h, ↓reduceIte, Int.toNat_natCast, ha]

/-- `split` with `c1 ≤ c2` needs fuel. -/
theorem split_zero (P : Par) (v : Nat) (lab : Nat → Int) (c1 c2 : Int) (h : c1 ≤ c2) :
    split P v 0 lab c1 c2 = none := by
  simp [split, h]

/-- The last out-step `c1 = c2`: the swap is with itself, then `split` stops. -/
theorem split_self (P : Par) (v k : Nat) (lab : Nat → Int) (c1 : Nat)
    (ha : adj P v (lab c1).toNat = false) :
    split P v (k + 1) lab c1 c1 = some (lab, (c1 : Int), (c1 : Int) - 1) := by
  rw [split_out P v k lab c1 c1 (Nat.le_refl _) ha]
  have e : upd (upd lab c1 (lab c1)) c1 (lab c1) = lab := funext fun i => by
    simp only [upd]; split <;> simp_all
  rw [e, split_gt' _ _ _ _ _ _ (by omega)]

/-- An in-step whose `++c1` passes `c2`: `split` stops. -/
theorem split_in_last (P : Par) (v k : Nat) (lab : Nat → Int) (c1 : Nat) (c2 : Int)
    (h : (c1 : Int) ≤ c2) (h' : c2 < (c1 : Int) + 1) (ha : adj P v (lab c1).toNat = true) :
    split P v (k + 1) lab c1 c2 = some (lab, (c1 : Int) + 1, c2) := by
  rw [split_in P v k lab c1 c2 h ha, split_gt' _ _ _ _ _ _ (by omega)]

end Track3.Refine
