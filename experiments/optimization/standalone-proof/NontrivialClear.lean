import Kraken.Tactics
import NontrivialBucket

namespace NautyVerified.Standalone

open Std Kraken.X64.Parser

set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout

/-- The slot addressed by the descending clear loop for the current ECX. -/
def clearSlot (base index : UInt64) : BitVec 64 :=
  base.toBitVec + index.toBitVec * 4#64 + BitVec.ofInt 64 (-4)

private theorem clearStep (s : MachineData) (old : Int)
    (zero : s.regs.rax = 0)
    (valueAt : Mem.loadInt s.dmem (clearSlot s.regs.rdi s.regs.rcx) 4 = some old) :
    let left := s.regs.rcx.toBitVec.setWidth 32 - 1#32
    NontrivialAt 206 s fun t =>
      t.pc = nontrivialExe.addrOf (if left = 0 then 210 else 206) ∧
      t.data.regs = {s.regs with rcx := .ofBitVec (left.setWidth 64)} ∧
      t.data.dmem = Mem.storeInt s.dmem (clearSlot s.regs.rdi s.regs.rcx) 4 0 := by
  dsimp only
  have disp : (-4 : Int64).toInt = -4 :=
    Int64.toInt_neg_ofNat_of_le (n := 4) (by decide)
  unfold clearSlot at valueAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, disp,
      MachineData.store, Kraken.Effects.All_require_write_access, valueAt, Kraken.Effects.All,
      zero]
    sym => kstep 1; tactic =>
      apply nontrivialBranch (k := 209) (cc := .ne) (label := "L298") _ rfl (dest := 206) rfl
      have branchCond (x : BitVec 32) : ((! (x == BitVec.zero 32)) = true) = (x ≠ 0) := by
        simp
      simp (config := {zetaDelta := true}) only [CondCode.interp, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, branchCond]
      have branchIndex (x : BitVec 32) :
          (if x ≠ 0 then 206 else 209 + 1) = (if x = 0 then 210 else 206) := by
        by_cases h : x = 0 <;> simp [h]
      apply Eventually.done
      refine ⟨congrArg nontrivialExe.addrOf (branchIndex _), ?_, ?_⟩
      · simp only [zero]
        rfl
      · rfl

/-- The writes made by the clear loop in descending slot order. -/
def clearBuckets (base : UInt64) : Nat → DataMem → DataMem
  | 0, mem => mem
  | k+1, mem => clearBuckets base k
      (Mem.storeInt mem (clearSlot base (UInt64.ofNat (k+1))) 4 0)

/-- The native bucket clear touches each of the supplied slots once. It
terminates with ECX zero and preserves every other general-purpose register. -/
theorem linked_refine_clear_buckets (s : MachineData) (count : Nat)
    (positive : 0 < count) (fits : count < 2^32)
    (remaining : s.regs.rcx = UInt64.ofNat count) (zero : s.regs.rax = 0)
    (readable : ∀ i < count, ∃ old, Mem.loadInt s.dmem
      (clearSlot s.regs.rdi (UInt64.ofNat (i+1))) 4 = some old)
    (apart : ∀ i < count, ∀ j < count, i < j →
      ByteDisjoint (clearSlot s.regs.rdi (UInt64.ofNat (i+1))) 4
        (clearSlot s.regs.rdi (UInt64.ofNat (j+1))) 4) :
    NontrivialAt 206 s fun t =>
      t.pc = nontrivialExe.addrOf 210 ∧ t.data.regs = {s.regs with rcx := 0} ∧
      t.data.dmem = clearBuckets s.regs.rdi count s.dmem := by
  induction count generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨old, valueAt⟩ := readable k (by omega)
    rw [← remaining] at valueAt
    refine eventually_trans _ _ _ _ (clearStep s old zero valueAt) ?_
    rintro ⟨data, address⟩ ⟨pc, regs, mem⟩
    have left : s.regs.rcx.toBitVec.setWidth 32 - 1#32 = BitVec.ofNat 32 k := by
      rw [remaining]
      change (BitVec.ofNat 64 (k+1)).setWidth 32 - 1#32 = _
      rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
      simpa only [Nat.add_sub_cancel] using
        BitVec.ofNat_sub_ofNat_of_le (w := 32) (k+1) 1 (by decide) (by omega)
    rw [left] at pc regs
    have pdi : data.regs.rdi = s.regs.rdi := by
      have h := congrArg Reg64s.rdi regs
      exact h
    have prax : data.regs.rax = 0 := by
      have h := congrArg Reg64s.rax regs
      exact h.trans zero
    have prcx : data.regs.rcx = UInt64.ofNat k := by
      rw [regs]
      apply UInt64.toBitVec_inj.mp
      change (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 k
      exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
    have stored : data.dmem = Mem.storeInt s.dmem
        (clearSlot s.regs.rdi (UInt64.ofNat (k+1))) 4 0 := by
      rw [mem, remaining]
    by_cases kz : k = 0
    · subst k
      apply Eventually.done
      exact ⟨pc, regs, stored⟩
    · have nonzero : BitVec.ofNat 32 k ≠ 0 := by
        intro h
        have he := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^32 by omega)] at he
        exact kz he
      rw [ite_eq_right nonzero] at pc
      change address = nontrivialExe.addrOf 206 at pc
      subst address
      have readable' : ∀ i < k, ∃ old, Mem.loadInt data.dmem
          (clearSlot data.regs.rdi (UInt64.ofNat (i+1))) 4 = some old := by
        intro i hi
        rw [stored, pdi, load_store_other _ _ _ _ _ _ (apart i (by omega) k (by omega) hi)]
        exact readable i (by omega)
      have apart' : ∀ i < k, ∀ j < k, i < j →
          ByteDisjoint (clearSlot data.regs.rdi (UInt64.ofNat (i+1))) 4
            (clearSlot data.regs.rdi (UInt64.ofNat (j+1))) 4 := by
        intro i hi j hj h
        rw [pdi]
        exact apart i (by omega) j (by omega) h
      refine eventually_weaken _ _ _ _ ?_
        (ih data (by omega) (by omega) prcx prax readable' apart')
      intro t ht
      obtain ⟨pc, regs', mem'⟩ := ht
      refine ⟨pc, ?_, ?_⟩
      · rw [regs', regs]
      · rw [mem', pdi, stored, clearBuckets]

theorem clearSlot_eq_countSlot (base : UInt64) (i : Nat) :
    clearSlot base (UInt64.ofNat (i+1)) = countSlot base (UInt64.ofNat i) := by
  change base.toBitVec + BitVec.ofNat 64 (i+1) * 4#64 + BitVec.ofInt 64 (-4) =
    base.toBitVec + BitVec.ofNat 64 i * 4#64
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc, BitVec.add_assoc]
  have cancel : BitVec.ofNat 64 1 * 4#64 + BitVec.ofInt 64 (-4) = 0#64 := by
    rw [BitVec.ofInt_neg, BitVec.ofInt_ofNat]
    decide
  rw [cancel, BitVec.add_zero]

private theorem clearBuckets_preserves (base : UInt64) (mem : DataMem) (count : Nat)
    (addr : BitVec 64) (width : Nat)
    (apart : ∀ i < count, ByteDisjoint addr width
      (clearSlot base (UInt64.ofNat (i+1))) 4) :
    Mem.loadInt (clearBuckets base count mem) addr width = Mem.loadInt mem addr width := by
  induction count generalizing mem with
  | zero => rfl
  | succ k ih =>
    rw [clearBuckets, ih _ (fun i hi => apart i (by omega)),
      load_store_other _ _ _ _ _ _ (apart k (by omega))]

theorem clearBuckets_zero (base : UInt64) (mem : DataMem) (count : Nat)
    (apart : ∀ i < count, ∀ j < count, i < j →
      ByteDisjoint (clearSlot base (UInt64.ofNat (i+1))) 4
        (clearSlot base (UInt64.ofNat (j+1))) 4)
    (i : Nat) (hi : i < count) :
    Mem.loadInt (clearBuckets base count mem) (countSlot base (UInt64.ofNat i)) 4 = some 0 := by
  rw [← clearSlot_eq_countSlot]
  induction count generalizing mem i with
  | zero => omega
  | succ k ih =>
    rw [clearBuckets]
    by_cases eq : i = k
    · subst i
      rw [clearBuckets_preserves _ _ _ _ _ (fun j hj a ha b hb h =>
        apart j (by omega) k (by omega) hj b hb a ha h.symm)]
      exact load_store_same _ _ _ _ (by decide) (by decide) (by decide)
    · exact ih _ (fun i hi j hj h => apart i (by omega) j (by omega) h) i (by omega)

end NautyVerified.Standalone
