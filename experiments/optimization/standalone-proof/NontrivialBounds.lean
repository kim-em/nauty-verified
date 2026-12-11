import Kraken.Tactics
import NontrivialEntry

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty Std Kraken.X64.Parser

set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout

def minCountAddress (s : MachineData) := s.regs.rbp.toBitVec + BitVec.ofInt 64 (-124)
def maxCountAddress (s : MachineData) := s.regs.rbp.toBitVec + BitVec.ofInt 64 (-128)

private theorem subBorrow (x y : BitVec 32) :
    ((x-y).unsigned != x.unsigned - y.unsigned) = decide (x.toNat < y.toNat) := by
  by_cases h : x.toNat < y.toNat
  · have ne : (x-y).unsigned ≠ x.unsigned - y.unsigned := by
      unfold BitVec.unsigned
      omega
    simp [h, ne]
  · have le : y ≤ x := by rw [BitVec.le_def]; omega
    have eq : (x-y).unsigned = x.unsigned - y.unsigned := by
      unfold BitVec.unsigned
      rw [BitVec.toNat_sub_of_le le]
      omega
    simp [h, eq]

private theorem subZero (x y : BitVec 32) :
    ((x-y) == BitVec.zero 32) = decide (x.toNat = y.toNat) := by
  have zeroEq : BitVec.zero 32 = (0#32) := rfl
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, zeroEq]
  constructor
  · intro h
    have eq := congrArg (· + y) h
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at eq
    rw [eq]
  · intro h
    rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]

private theorem belowOrEqual (x y : BitVec 32) :
    ((decide (x.toNat < y.toNat) || ((x-y) == BitVec.zero 32)) = true) = (x.toNat ≤ y.toNat) := by
  rw [subZero]
  apply propext
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem updateMin (s : MachineData) (old : BitVec 32)
    (oldAt : Mem.loadInt s.dmem (minCountAddress s) 4 = some (old.toNat : Int)) :
    let count := s.regs.r9.toBitVec.setWidth 32
    NontrivialAt 241 s fun t =>
      t.pc = nontrivialExe.addrOf 244 ∧ t.data.regs = s.regs ∧
      t.data.dmem = if count.toNat < old.toNat then
        Mem.storeInt s.dmem (minCountAddress s) 4 count.toInt else s.dmem := by
  dsimp only
  have disp : (-124 : Int64).toInt = -124 :=
    Int64.toInt_neg_ofNat_of_le (n := 124) (by decide)
  unfold minCountAddress at oldAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, disp,
      MachineData.load, Kraken.Effects.All_require_read_access, oldAt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
    apply nontrivialBranch (k := 242) (cc := .ae) (label := "L309") _ rfl (dest := 244) rfl
    simp only [CondCode.interp, subBorrow]
    by_cases h : (s.regs.r9.toBitVec.setWidth 32).toNat < old.toNat
    · simp only [show (BitVec.ofNat 32 s.regs.r9.toNat).toNat < old.toNat from h,
        decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_left h]
      sym => kstep 1; tactic =>
        simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
          BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
          BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, disp,
          MachineData.store, Kraken.Effects.All_require_write_access, oldAt,
          Kraken.Effects.All]
        apply Eventually.done
        exact ⟨congrArg nontrivialExe.addrOf (show 243 + 1 = 244 from rfl), rfl, rfl⟩
    · simp only [show ¬(BitVec.ofNat 32 s.regs.r9.toNat).toNat < old.toNat from h,
        decide_false, Bool.not_false, ↓reduceIte, ite_eq_right h]
      apply Eventually.done
      exact ⟨rfl, rfl, rfl⟩

private theorem updateMax (s : MachineData) (old : BitVec 32)
    (oldAt : Mem.loadInt s.dmem (maxCountAddress s) 4 = some (old.toNat : Int)) :
    let count := s.regs.r9.toBitVec.setWidth 32
    NontrivialAt 244 s fun t =>
      t.pc = nontrivialExe.addrOf 248 ∧ t.data.regs = s.regs ∧
      t.data.dmem = if old.toNat < count.toNat then
        Mem.storeInt s.dmem (maxCountAddress s) 4 count.toInt else s.dmem := by
  dsimp only
  have disp : (-128 : Int64).toInt = -128 :=
    Int64.toInt_neg_ofNat_of_le (n := 128) (by decide)
  unfold maxCountAddress at oldAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, disp,
      MachineData.load, Kraken.Effects.All_require_read_access, oldAt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All]
    apply nontrivialBranch (k := 246) (cc := .be) (label := "L313") _ rfl (dest := 248) rfl
    simp only [CondCode.interp, subBorrow, belowOrEqual]
    by_cases h : old.toNat < (s.regs.r9.toBitVec.setWidth 32).toNat
    · have hn : ¬ (BitVec.ofNat 32 s.regs.r9.toNat).toNat ≤ old.toNat := by
        change ¬ (s.regs.r9.toBitVec.setWidth 32).toNat ≤ old.toNat
        omega
      simp only [ite_eq_right hn, ite_eq_left h]
      sym => kstep 1; tactic =>
        simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
          BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
          BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, disp,
          MachineData.store, Kraken.Effects.All_require_write_access, oldAt,
          Kraken.Effects.All]
        apply Eventually.done
        exact ⟨congrArg nontrivialExe.addrOf (show 247 + 1 = 248 from rfl), rfl, rfl⟩
    · have hl : (BitVec.ofNat 32 s.regs.r9.toNat).toNat ≤ old.toNat := by
        change (s.regs.r9.toBitVec.setWidth 32).toNat ≤ old.toNat
        omega
      simp only [ite_eq_left hl, ite_eq_right h]
      apply Eventually.done
      exact ⟨rfl, rfl, rfl⟩

/-- Update the unsigned running bounds for a cell count and preserve other
memory. The bound slots are disjoint 32-bit entries in the refinement frame. -/
theorem linked_refine_update_count_bounds (s : MachineData) (oldMin oldMax : BitVec 32)
    (minAt : Mem.loadInt s.dmem (minCountAddress s) 4 = some (oldMin.toNat : Int))
    (maxAt : Mem.loadInt s.dmem (maxCountAddress s) 4 = some (oldMax.toNat : Int))
    (apart : ByteDisjoint (maxCountAddress s) 4 (minCountAddress s) 4)
    (fits : (s.regs.r9.toBitVec.setWidth 32).toNat < 2^31) :
    let count := (s.regs.r9.toBitVec.setWidth 32).toNat
    let minMem := if count < oldMin.toNat then
      Mem.storeInt s.dmem (minCountAddress s) 4 (count : Int) else s.dmem
    let maxMem := if oldMax.toNat < count then
      Mem.storeInt minMem (maxCountAddress s) 4 (count : Int) else minMem
    NontrivialAt 241 s fun t =>
      t.pc = nontrivialExe.addrOf 248 ∧ t.data.regs = s.regs ∧ t.data.dmem = maxMem ∧
      Mem.loadInt t.data.dmem (minCountAddress s) 4 = some ((min count oldMin.toNat : Nat) : Int) ∧
      Mem.loadInt t.data.dmem (maxCountAddress s) 4 = some ((max count oldMax.toNat : Nat) : Int) := by
  dsimp only
  have countInt : (s.regs.r9.toBitVec.setWidth 32).toInt =
      ((s.regs.r9.toBitVec.setWidth 32).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_eq_of_le] <;> omega
  refine eventually_trans _ _ _ _ (updateMin s oldMin minAt) ?_
  rintro ⟨data, address⟩ ⟨pc, regs, mem⟩
  change address = nontrivialExe.addrOf 244 at pc
  subst address
  rw [countInt] at mem
  have sameMax : maxCountAddress data = maxCountAddress s := by
    unfold maxCountAddress
    rw [regs]
  have maxAt' : Mem.loadInt data.dmem (maxCountAddress data) 4 = some (oldMax.toNat : Int) := by
    rw [sameMax, mem]
    split
    · rw [load_store_other _ _ _ _ _ _ apart]
      exact maxAt
    · exact maxAt
  refine eventually_weaken _ _ _ _ ?_ (updateMax data oldMax maxAt')
  intro t ht
  obtain ⟨pc, regs', mem'⟩ := ht
  rw [sameMax, regs, countInt, mem] at mem'
  refine ⟨pc, regs'.trans regs, mem', ?_, ?_⟩
  · rw [mem']
    split <;> try rw [load_store_other _ _ _ _ _ _ (fun i hi j hj eq => apart j hj i hi eq.symm)]
    all_goals
      split <;> rename_i h
      · rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega), Nat.min_eq_left (Nat.le_of_lt h)]
      · rw [Nat.min_eq_right (by omega)]
        exact minAt
  · rw [mem']
    split <;> rename_i h
    · rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega), Nat.max_eq_left (Nat.le_of_lt h)]
    · rw [Nat.max_eq_right (by omega)]
      split
      · rw [load_store_other _ _ _ _ _ _ apart]
        exact maxAt
      · exact maxAt

/-- Advance the native cell index and branch back to load the next label
exactly when the incremented index is at most the inclusive cell end. -/
theorem linked_refine_advance_count_cell (s : MachineData) (last : BitVec 32)
    (lastAt : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-88)) 4 =
      some (last.toNat : Int)) :
    let next := s.regs.r8.toBitVec.setWidth 32 + 1#32
    NontrivialAt 248 s fun t =>
      t.pc = nontrivialExe.addrOf (if next.toNat ≤ last.toNat then 213 else 252) ∧
      t.data.regs = {s.regs with r8 := .ofBitVec (next.setWidth 64)} ∧ t.data.dmem = s.dmem := by
  dsimp only
  have disp : (-88 : Int64).toInt = -88 :=
    Int64.toInt_neg_ofNat_of_le (n := 88) (by decide)
  unfold NontrivialAt
  sym => kstep 2; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, disp,
      MachineData.load, Kraken.Effects.All_require_read_access, lastAt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
    apply nontrivialBranch (k := 251) (cc := .be) (label := "L2af") _ rfl (dest := 213) rfl
    simp (config := {zetaDelta := true}) only [CondCode.interp, subBorrow, belowOrEqual]
    have narrow32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    simp only [narrow32, show 251 + 1 = 252 from rfl]
    apply Eventually.done
    exact ⟨rfl, rfl, rfl⟩

end NautyVerified.Standalone
