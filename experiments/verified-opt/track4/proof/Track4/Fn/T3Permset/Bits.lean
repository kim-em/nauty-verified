import Track4.Fn.Permset

/-!
# `t3_permset`: the pure layer (lowest bit first)

`t3_permset` takes the set bits of a word from the *least* significant end: with `x ≠ 0`,
`popcnt(x ^ -x)` is the number of bits above `x`'s lowest set bit, which in nauty's
most-significant-first numbering is the index `b` of that bit (the largest element of the word);
`x &= x - 1` clears it. gcc's `permset` takes them from the most significant end (`bsr`).

The loop invariant is gcc's `Permset.Inv`, which describes the *set* of members taken so far, so
the order does not matter: `inv_step_any` takes any set bit (`inv_step` asked for the leading one).
-/

namespace Track3.Permset

open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Track4 (addW)
open Track4.Fn.Permset (Inv Taken setwordsMem_addW getMsbD_xor_bitAt)

/-- `b` is the last (least significant) set bit of `x`, in nauty's numbering. -/
def LastBit (x : BitVec 64) (b : Nat) : Prop :=
  b < 64 ∧ x.getMsbD b = true ∧ ∀ j, b < j → j < 64 → x.getMsbD j = false

theorem lastBit_aux (x : BitVec 64) :
    ∀ k, (∃ j < k, x.getMsbD j = true) →
      ∃ b, b < k ∧ x.getMsbD b = true ∧ ∀ j, b < j → j < k → x.getMsbD j = false := by
  intro k
  induction k with
  | zero => rintro ⟨j, hj, -⟩; omega
  | succ k ih =>
    rintro ⟨j, hj, hx⟩
    by_cases hk : x.getMsbD k = true
    · exact ⟨k, by omega, hk, fun j h1 h2 => by omega⟩
    · have hjk : j < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact h
        · subst h; exact absurd hx hk
      obtain ⟨b, hb, hbx, hlast⟩ := ih ⟨j, hjk, hx⟩
      refine ⟨b, by omega, hbx, fun j' h1 h2 => ?_⟩
      by_cases e : j' = k
      · subst e; simpa using hk
      · exact hlast j' h1 (by omega)

theorem lastBit_exists {x : BitVec 64} (hx : x ≠ 0#64) : ∃ b, LastBit x b := by
  have : ∃ j < 64, x.getMsbD j = true := by
    refine Classical.byContradiction fun h => hx ?_
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    simp only [BitVec.getMsbD_zero]
    by_cases e : x.getMsbD i = true
    · exact absurd ⟨i, hi, e⟩ h
    · simpa using e
  obtain ⟨b, hb, h1, h2⟩ := lastBit_aux x 64 this
  exact ⟨b, hb, h1, h2⟩

/-- The first `b` bits (nauty's numbering): `2^64 - 2^(64-b)`. -/
def pfx (b : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 2 ^ (64 - b))

theorem pfx_bits : ∀ b < 64, ∀ i < 64, (pfx b).getMsbD i = decide (i < b) := by decide +kernel

theorem pfx_cpop : ∀ b < 64, (pfx b).cpop = BitVec.ofNat 64 b := by decide +kernel

/-- Above the last set bit, `x ^ -x` is all ones; at and below it, zero. -/
theorem xor_neg_eq {x : BitVec 64} {b : Nat} (hb : LastBit x b) : x ^^^ -x = pfx b := by
  obtain ⟨hb64, hbx, hlast⟩ := hb
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [pfx_bits b hb64 i hi, BitVec.getMsbD_xor, BitVec.getMsbD_neg]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  apply decide_eq_decide.2
  constructor
  · rintro ⟨j, hj, hij, hx⟩
    by_cases h : j ≤ b
    · omega
    · rw [hlast j (by omega) hj] at hx; exact absurd hx (by decide)
  · intro h; exact ⟨b, hb64, h, hbx⟩

/-- `popcnt(x ^ -x)` is the last set bit. -/
theorem cpop_xor_neg {x : BitVec 64} {b : Nat} (hb : LastBit x b) :
    (x ^^^ -x).cpop = BitVec.ofNat 64 b := by
  rw [xor_neg_eq hb]; exact pfx_cpop b hb.1

/-- `x & (x - 1)` clears the last set bit. -/
theorem and_sub_one_eq {x : BitVec 64} {b : Nat} (hb : LastBit x b) :
    x &&& (x - 1#64) = x ^^^ bitAt b := by
  obtain ⟨hb64, hbx, hlast⟩ := hb
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [← BitVec.not_neg, BitVec.getMsbD_and, BitVec.getMsbD_not, BitVec.getMsbD_neg,
    getMsbD_xor_bitAt x hb64 hi]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hxi : x.getMsbD i = true
  · rw [hxi]
    have hib : i ≤ b := by
      by_cases h : i ≤ b
      · exact h
      · rw [hlast i (by omega) hi] at hxi; exact absurd hxi (by decide)
    by_cases e : i = b
    · subst e
      have : ¬ ∃ j < 64, i < j ∧ x.getMsbD j = true := by
        rintro ⟨j, hj, hij, hx⟩; rw [hlast j hij hj] at hx; exact absurd hx (by decide)
      simp [this]
    · have : ∃ j < 64, i < j ∧ x.getMsbD j = true := ⟨b, hb64, by omega, hbx⟩
      simp [this, e]
  · have hxi' : x.getMsbD i = false := by simpa using hxi
    have hne : i ≠ b := fun e => by subst e; rw [hbx] at hxi'; exact absurd hxi' (by decide)
    rw [hxi']; simp [hne]

/-! ## The invariant step, for any set bit -/

/-- **Order independence.** One bit taken: `c` any set bit of `x` (not necessarily the leading
one, as gcc's `Permset.inv_step` asked), member `64 wi + c` of `set1`, its image added. `Inv`
records only *which* members have been taken, and `addW` (`set2[v/64] |= bit(v%64)`) commutes and
is idempotent, so the bits may be taken in any order: `t3_permset` takes them lowest first. -/
theorem inv_step_any {w1 : Nat → BitVec 64} {perm : Array Nat} {M wi : Nat} {x : BitVec 64}
    {w2 : Nat → BitVec 64} (h : Inv w1 perm M wi x w2) (hwi : wi < M) {c : Nat}
    (hc64 : c < 64) (hcx : x.getMsbD c = true) :
    Inv w1 perm M wi (x ^^^ bitAt c) (addW w2 perm[64 * wi + c]!) := by
  have hu : (64 * wi + c) / 64 = wi := by omega
  have hu' : (64 * wi + c) % 64 = c := by omega
  refine ⟨fun v hv => ?_, fun j hj hx => ?_⟩
  · rw [setwordsMem_addW, Bool.or_eq_true, h.1 v hv, decide_eq_true_eq]
    constructor
    · rintro (⟨u, ⟨hu1, hs, hw⟩, hp⟩ | rfl)
      · refine ⟨u, ⟨hu1, hs, ?_⟩, hp⟩
        rcases hw with hw | ⟨hw, h2⟩
        · exact .inl hw
        · refine .inr ⟨hw, ?_⟩
          rw [getMsbD_xor_bitAt x hc64 (Nat.mod_lt _ (by decide)), h2]
          have : u % 64 ≠ c := fun e => by rw [e, hcx] at h2; exact absurd h2 (by decide)
          simp [this]
      · refine ⟨64 * wi + c, ⟨by omega, ?_, .inr ⟨hu, ?_⟩⟩, rfl⟩
        · simp only [SetwordsMem, hu, hu']; exact h.2 c hc64 hcx
        · rw [hu', getMsbD_xor_bitAt x hc64 hc64, hcx]; simp
    · rintro ⟨u, ⟨hu1, hs, hw⟩, hp⟩
      rcases hw with hw | ⟨hw, h2⟩
      · exact .inl ⟨u, ⟨hu1, hs, .inl hw⟩, hp⟩
      · rw [getMsbD_xor_bitAt x hc64 (Nat.mod_lt _ (by decide))] at h2
        by_cases e : u % 64 = c
        · right; rw [← hp]; congr 1; omega
        · left
          refine ⟨u, ⟨hu1, hs, .inr ⟨hw, ?_⟩⟩, hp⟩
          simpa [e] using h2
  · rw [getMsbD_xor_bitAt x hc64 hj] at hx
    by_cases e : j = c
    · subst e; exact h.2 j hj hcx
    · simp [e] at hx; exact h.2 j hj hx

/-- `x ^^^ bitAt c` clears a set bit: the measure decreases. -/
theorem xor_lt_any {x : BitVec 64} {c : Nat} (hc64 : c < 64) (hcx : x.getMsbD c = true) :
    (x ^^^ bitAt c).toNat < x.toNat := by
  have e : x ^^^ bitAt c = x &&& ~~~ bitAt c := by
    apply BitVec.eq_of_getMsbD_eq
    intro j hj
    rw [getMsbD_xor_bitAt x hc64 hj, BitVec.getMsbD_and, BitVec.getMsbD_not,
      NautyVerified.Spec.getMsbD_bitAt hc64 hj]
    by_cases e : j = c
    · subst e; simp [hcx, hj]
    · simp [e, hj]
  have hne : x ^^^ bitAt c ≠ x := fun h' => by
    have := congrArg (·.getMsbD c) h'
    simp only [getMsbD_xor_bitAt x hc64 hc64, hcx] at this
    simp at this
  have hle : (x ^^^ bitAt c).toNat ≤ x.toNat := by
    rw [e, BitVec.toNat_and]; exact Nat.and_le_left
  have : (x ^^^ bitAt c).toNat ≠ x.toNat := fun h' => hne (BitVec.eq_of_toNat_eq h')
  omega

/-- The member taken is in `set1`, hence a vertex: `64 wi + c < n` (the `perm` read is in
bounds). -/
theorem taken_lt {n : Nat} {w1 : Nat → BitVec 64} {sv : Hex.GraphIso.Nauty.VSet n}
    {perm : Array Nat} {M wi : Nat} {x : BitVec 64} {w2 : Nat → BitVec 64}
    (hs : SetRep w1 M sv) (h : Inv w1 perm M wi x w2) (hwi : wi < M) {c : Nat} (hc64 : c < 64)
    (hcx : x.getMsbD c = true) : 64 * wi + c < n := by
  have hmem : sv.mem (64 * wi + c) = true := by
    rw [← hs.2 _ (by omega), SetwordsMem, show (64 * wi + c) / 64 = wi by omega,
      show (64 * wi + c) % 64 = c by omega]
    exact h.2 _ hc64 hcx
  exact Hex.GraphIso.Nauty.VSet.mem_lt hmem

end Track3.Permset
