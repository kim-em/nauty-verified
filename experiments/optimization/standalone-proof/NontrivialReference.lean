import NontrivialCount
import HexGraphIso.Nauty.Search.Refine

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty Std

private theorem popCount_eq_cpop {w : Nat} (x : BitVec w) :
    popCount x.toNat = x.cpop.toNat := by
  induction x using BitVec.concat_induction with
  | nil => decide
  | @concat w x b ih =>
    rw [BitVec.toNat_cpop_concat, BitVec.toNat_concat, popCount_eq]
    have hb : b.toNat < 2 := by cases b <;> decide
    rw [show (x.toNat * 2 + b.toNat) / 2 = x.toNat by omega, ih]
    rw [show (x.toNat * 2 + b.toNat) % 2 = b.toNat by omega]

private theorem popCount_reverse {w : Nat} (x : BitVec w) :
    popCount x.reverse.toNat = popCount x.toNat := by
  rw [popCount_eq_cpop, popCount_eq_cpop, BitVec.cpop_reverse]

private theorem reverse_and {w : Nat} (x y : BitVec w) :
    (x &&& y).reverse = x.reverse &&& y.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_reverse, BitVec.getMsbD_and]

/-- Native dense rows are low word first, with MSB-first vertex numbering
inside each word. Use the same convention for the working splitter set. -/
def denseCountWords (row work : Nat) : Nat → List (BitVec 64 × BitVec 64)
  | 0 => []
  | k+1 =>
      ((BitVec.ofNat 64 row).reverse, (BitVec.ofNat 64 work).reverse) ::
        denseCountWords (row / 2^64) (work / 2^64) k

@[simp] theorem denseCountWords_length (row work k : Nat) :
    (denseCountWords row work k).length = k := by
  induction k generalizing row work with
  | zero => rfl
  | succ k ih => simp [denseCountWords, ih]

theorem denseCountWords_count (row work k : Nat)
    (hr : row < 2^(64*k)) (hw : work < 2^(64*k)) :
    intersectionWordCount (denseCountWords row work k) = popCount (row &&& work) := by
  induction k generalizing row work with
  | zero =>
    have rzero : row = 0 := by simpa using hr
    have wzero : work = 0 := by simpa using hw
    simp [rzero, wzero, denseCountWords, intersectionWordCount]
  | succ k ih =>
    have reduce (x : Nat) (h : x < 2^(64*(k+1))) : x / 2^64 < 2^(64*k) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr
      rwa [← Nat.pow_add, ← Nat.mul_succ]
    have divAnd : (row &&& work) / 2^64 = (row / 2^64) &&& (work / 2^64) := by
      simpa only [Nat.shiftRight_eq_div_pow] using
        (Nat.shiftRight_and_distrib (a := row) (b := work) (i := 64))
    rw [denseCountWords, intersectionWordCount, ← reverse_and, popCount_reverse,
      BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.and_mod_two_pow,
      ih _ _ (reduce _ hr) (reduce _ hw), ← divAnd]
    exact (popCount_split_pow 64 (row &&& work)).symm

/-- The machine's row intersection loop computes the same neighbour count
as the `VSet.cardInter` used in `countsOf`. -/
theorem linked_refine_count_cardInter {n : Nat} (s : MachineData) (row work : VSet n)
    (positive : 0 < n) (fits : n < 2^32)
    (remaining : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 ((n+63)/64))
    (zeroCount : s.regs.r9 = 0)
    (memory : CountWordsAt s.dmem s.regs.rdi s.regs.rsi
      (denseCountWords row.toNat work.toNat ((n+63)/64))) :
    NontrivialAt 222 s fun t =>
      t.pc = nontrivialExe.addrOf 237 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = 0 ∧
      t.data.regs.r9 = UInt64.ofNat (work.cardInter row) ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r8 = s.regs.r8 ∧
      countPreserved t.data.regs = countPreserved s.regs := by
  have packed : n ≤ 64 * ((n+63)/64) := by omega
  have powBound : 2^n ≤ 2^(64*((n+63)/64)) := Nat.pow_le_pow_right (by decide) packed
  have reference : intersectionWordCount (denseCountWords row.toNat work.toNat ((n+63)/64)) =
      work.cardInter row := by
    rw [denseCountWords_count _ _ _ (Nat.lt_of_lt_of_le row.toNat_lt powBound)
      (Nat.lt_of_lt_of_le work.toNat_lt powBound), VSet.cardInter_comm, VSet.cardInter_eq_popCount]
  have countFits : work.cardInter row < 2^32 := by
    rw [VSet.cardInter_eq]
    exact Nat.lt_of_le_of_lt (work.inter row).card_le fits
  have lengthPositive : 0 < (denseCountWords row.toNat work.toNat ((n+63)/64)).length := by
    rw [denseCountWords_length]
    omega
  have lengthFits : (denseCountWords row.toNat work.toNat ((n+63)/64)).length < 2^32 := by
    rw [denseCountWords_length]
    omega
  have init : s.regs.rcx.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (denseCountWords row.toNat work.toNat ((n+63)/64)).length := by
    rwa [denseCountWords_length]
  refine eventually_weaken _ _ _ _ ?_
    (linked_refine_count_words s _ lengthPositive lengthFits init memory)
  intro t ht
  obtain ⟨pc, hm, cx, acc, bp, r8, keep, zero⟩ := ht
  refine ⟨pc, hm, cx, ?_, bp, r8, keep⟩
  have initZero : CountAccumulator s := by
    unfold CountAccumulator
    rw [zeroCount]
    rfl
  have lowBits : t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (work.cardInter row) := by
    rw [acc, zeroCount, reference]
    change (0#32 + BitVec.ofNat 32 _) = _
    exact BitVec.zero_add _
  apply UInt64.toBitVec_inj.mp
  rw [zero initZero, lowBits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFits]
  have fits64 : work.cardInter row < 2^64 := by omega
  change work.cardInter row % 2^64 = (BitVec.ofNat 64 (work.cardInter row)).toNat
  rw [BitVec.toNat_ofNat]

end NautyVerified.Standalone
