import SgStep
import CellsFlags

/-!
# Arithmetic normal forms for the blocks of `refine_sg_pure`

`hide_flags` replaces the status flags of the current state by a variable before a
conditional jump; `kstep` then leaves the branch condition as a test on the variable
rather than evaluating the flags of symbolic values (which runs `Nat` division by
`whnf`). The rest are the rewrites the blocks use on what `kstep` leaves (several
copied from the private ones of `CellsBlocksC`).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

theorem hide_flags [Kraken.WellFormedLayout sg] {P : MachineState → Prop} {r : Reg64s} {z : RegZmms}
    {st : StatusFlags} {df : Bool} {m : DataMem} {pc : _root_.Int64}
    (h : ∀ S : StatusFlags, S = st → Eventually (step1 sg.toExecutable) P
      ⟨{regs := r, zmms := z, status := S, df := df, dmem := m}, pc⟩) :
    Eventually (step1 sg.toExecutable) P ⟨{regs := r, zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  h st rfl

theorem msb_ofNat32 (c : Nat) (h : c < 2 ^ 31) : (BitVec.ofNat 32 c).msb = false := by
  rw [BitVec.msb_eq_decide]; simp; omega

theorem beq_zero32 (c : Nat) (h : c < 2 ^ 32) : (BitVec.ofNat 32 c == 0#32) = decide (c = 0) := by
  by_cases h0 : c = 0
  · subst h0; rfl
  · have : BitVec.ofNat 32 c ≠ 0#32 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    simp [h0, this]

theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem i64_one : Int64.toInt 1 = 1 := by decide

theorem succ32 (i : Nat) : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem succ32' (i : Nat) (h : i < 2 ^ 64) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 i).toNat + 1) = BitVec.ofNat 32 (i + 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem succ64 (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem succ64' (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]

theorem succ64'' (i : Nat) (h : i < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 i).toNat + 1) = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem addr_m4 (P : BitVec 64) (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 31) :
    P + BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c)) * 4#64 + BitVec.ofInt 64 (-4 : Int64).toInt =
      P + BitVec.ofNat 64 (4 * (c - 1)) := by
  rw [setWidth_ofNat c (by omega), signExtend_ofNat c h2,
    show BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 - 4#64 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

theorem addr_m4' (P : BitVec 64) (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 31) :
    P + BitVec.ofNat 64 (4 * c) + BitVec.ofInt 64 (-4 : Int64).toInt = P + BitVec.ofNat 64 (4 * (c - 1)) := by
  rw [show BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 - 4#64 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

theorem addr_m4z (P : BitVec 64) (c : Nat) (h1 : 1 ≤ c) :
    P + BitVec.ofNat 64 c * 4#64 + BitVec.ofInt 64 (-4 : Int64).toInt = P + BitVec.ofNat 64 (4 * (c - 1)) := by
  rw [show BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 - 4#64 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 k * 4#64 by
    rw [BitVec.ofNat_mul, BitVec.mul_comm]]
  bv_omega

theorem cnt_eq (c : Nat) :
    (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 c))).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)]

theorem cnt_eq64 (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

theorem bit_eq (c : Nat) : NautyVerified.Sparse.RefineSg.bit c = (9223372036854775808#64).ushiftRight (c % 64) := rfl

theorem bit_eq0 (c : Nat) (h : c % 64 = 0) : NautyVerified.Sparse.RefineSg.bit c = 9223372036854775808#64 := by
  rw [bit_eq, h]; rfl

theorem nbit_eq0 (c : Nat) (h : c % 64 = 0) : 9223372036854775807#64 = ~~~NautyVerified.Sparse.RefineSg.bit c := by
  rw [bit_eq0 c h]; rfl

theorem shr6 (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 c >>> 6) = BitVec.ofNat 64 (c / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  try rw [Nat.mod_eq_of_lt (by omega)]

theorem shr6' (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 ((BitVec.ofNat 32 c).ushiftRight 6) = BitVec.ofNat 64 (c / 64) := shr6 c hc

theorem sw_add1 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v + 1#64) = v + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := v.isLt
  omega

theorem cf64 (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  by_cases h : a.toNat < b.toNat
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = 2 ^ 64 - b.toNat + a.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [h, decide_true, bne_iff_ne, ne_eq]
    omega
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = a.toNat - b.toNat := by
      rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, bne_eq_false_iff_eq]
    omega

theorem pred32 (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 32) :
    BitVec.ofNat 32 c - 1 = BitVec.ofNat 32 (c - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem toNat_ofNat32' (v : Nat) (h : v < 2 ^ 32) : ((BitVec.ofNat 32 v).toNat : Int) = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem toNat_ofInt32 (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (by omega)]; rfl

theorem toNat_ofNat32 (x : Nat) (h : x < 2 ^ 32) : ((BitVec.ofNat 32 x).toNat : Int) = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sw_ofInt32 (x : Int) : (BitVec.ofInt 32 x).setWidth 64 = BitVec.ofNat 64 (x % 2 ^ 32).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have : (x % 2 ^ 32).toNat < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rfl

theorem test_le0 (x : BitVec 32) : (x.msb != false || x == 0#32) = decide (x.toInt ≤ 0) := by
  have h1 : x.msb = decide (x.toInt < 0) := by
    rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
    split <;> simp <;> omega
  have h2 : (x == 0#32) = decide (x.toInt = 0) := by
    by_cases hx : x = 0#32
    · subst hx; rfl
    · have : x.toInt ≠ 0 := fun e => hx (by rw [← BitVec.toInt_inj]; simpa using e)
      simp [hx, this]
  rw [h1, h2]
  by_cases a : x.toInt < 0 <;> by_cases b : x.toInt = 0 <;> simp [a, b] <;> omega

theorem ofNat16_sw (m : BitVec 32) : BitVec.ofNat 16 (m.setWidth 64).toNat = m.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32)]

theorem ofNat16_u (x : UInt64) (m : BitVec 32) (h : x.toBitVec = m.setWidth 64) :
    BitVec.ofNat 16 x.toNat = m.setWidth 16 := by
  rw [← ofNat16_sw, ← h]; rfl

theorem beq_ofNat32_sub (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0#32) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0#32 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

theorem sub_beq0 {w : Nat} (a b : BitVec w) : (a - b == 0#w) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : a - b ≠ 0#w := fun e => h (by
      have := congrArg (· + b) e
      simp only [BitVec.sub_add_cancel, BitVec.zero_add] at this
      exact this)
    simp [h, this]

end NautyVerified.Hybrid.SgAsm
