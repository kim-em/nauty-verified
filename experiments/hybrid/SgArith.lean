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

end NautyVerified.Hybrid.SgAsm
