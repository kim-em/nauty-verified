import Std.Tactic.BVDecide

namespace NautyVerified.Standalone.Autom

abbrev Word := BitVec 64
def isolated (x : Word) := -x &&& x
def clear (x : Word) := x &&& (x - 1)
def selected (x : Word) := 63 - (isolated x).clz.toNat

private theorem isolated_first (x : Word) (k : Nat) :
    (isolated x).getLsbD k = true ↔
    x.getLsbD k = true ∧ ¬∃ j < k, x.getLsbD j = true := by
  by_cases kb : k < 64
  · simp only [isolated, BitVec.getLsbD_and, BitVec.getLsbD_neg, kb, decide_true, Bool.true_and]
    cases h : x.getLsbD k <;> simp
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt kb)]

theorem isolated_nonzero {x : Word} (h : x ≠ 0) : isolated x ≠ 0 := by
  have hit := BitVec.getLsbD_true_ctz_of_ne_zero h
  have low : ¬∃ j < x.ctz.toNat, x.getLsbD j = true := by
    rintro ⟨j,hj,m⟩
    simp [BitVec.getLsbD_false_of_lt_ctz hj] at m
  have hh := (isolated_first x _).mpr ⟨hit,low⟩
  rintro eq
  simp [eq] at hh

theorem clear_decreases {x : Word} (h : x ≠ 0) : (clear x).toNat < x.toNat := by
  have pos : x.toNat ≠ 0 := fun eq => h (BitVec.eq_of_toNat_eq eq)
  have le : x.toNat &&& (x-1).toNat ≤ (x-1).toNat := Nat.and_le_right
  change x.toNat &&& (x-1).toNat < x.toNat
  apply Nat.lt_of_le_of_lt le
  simp only [BitVec.toNat_sub]
  have b := x.isLt
  change (2^64-1+x.toNat)%2^64 < x.toNat
  omega

theorem selected_lt (x : Word) : selected x < 64 := by unfold selected; omega

theorem isolated_bit {x : Word} (hx : x ≠ 0) (k : Nat) :
    (isolated x).getLsbD k = true ↔ k = selected x := by
  have hit := BitVec.getLsbD_true_clz_of_ne_zero (by decide : 0 < 64) (isolated_nonzero hx)
  change (isolated x).getLsbD (selected x) = true at hit
  constructor
  · intro hk
    have a := (isolated_first x _).mp hk
    have b := (isolated_first x _).mp hit
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => a.2 ⟨_,h,b.1⟩)
    · exact Nat.le_of_not_gt (fun h => b.2 ⟨_,h,a.1⟩)
  · rintro rfl
    exact hit

theorem bit_partition {x : Word} (hx : x ≠ 0) (k : Nat) :
    x.getLsbD k = true ↔ k = selected x ∨ (clear x).getLsbD k = true := by
  rw [← isolated_bit hx]
  have eq : -x = ~~~(x-1#64) := by rw [BitVec.not_sub_one_eq_not_add_one, BitVec.neg_eq_not_add]
  by_cases kb : k < 64
  · simp only [isolated, clear, eq, BitVec.getLsbD_and, BitVec.getLsbD_not, kb, decide_true,
      Bool.true_and,Bool.and_eq_true]
    cases x.getLsbD k <;> cases (x-1#64).getLsbD k <;> decide
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt kb)]

def scanBits (x : Word) (test : Nat → Bool) : Bool :=
  if h : x = 0 then true
  else test (63 - selected x) && scanBits (clear x) test
termination_by x.toNat
decreasing_by exact clear_decreases h

theorem scanBits_iff (x : Word) (test : Nat → Bool) :
    scanBits x test = true ↔ ∀ k, x.getLsbD k = true → test (63-k) = true := by
  rw [scanBits]
  split
  · rename_i eq
    simp [eq]
  · rename_i nz
    rw [Bool.and_eq_true, scanBits_iff (clear x)]
    constructor
    · rintro ⟨hit, tail⟩ k hk
      rcases (bit_partition nz k).mp hk with rfl | member
      · exact hit
      · exact tail k member
    · intro h
      exact ⟨h _ ((bit_partition nz _).mpr (.inl rfl)),
        fun k hk => h k ((bit_partition nz _).mpr (.inr hk))⟩
termination_by x.toNat
decreasing_by apply clear_decreases; assumption

end NautyVerified.Standalone.Autom
