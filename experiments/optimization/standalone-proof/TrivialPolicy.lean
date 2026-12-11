import RefinePicker
import SplitCall
import HexGraphIso.Nauty.Spec.Achieved

namespace NautyVerified.Standalone.TrivialPolicy
open Hex.GraphIso.Nauty Std Kraken.X64.Parser Picker
local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

private def frameSlot (s : MachineData) (off : Int) := s.regs.rbp.toBitVec + BitVec.ofInt 64 off

local macro "read_operand" : tactic => `(tactic|
  simp (config := {zetaDelta := true}) only [address_size,Width.bits,Width.bytes,BitVec.setWidth_eq,
    BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat,BitVec.add_zero,show BitVec.ofInt 64 0 = 0#64 by rfl,
    MachineData.load,Kraken.Effects.All_require_read_access,Int64.reduceToInt,BitVec.ofInt_ofNat,
    Nat.shiftRight_zero,BitVec.ofNat_toNat,Kraken.Effects.All,BitVec.ofInt_natCast])

private theorem setup165 (s : MachineData) (i : Nat) (fit : i < 2^32)
    (index : s.regs.r10 = .ofNat i) :
    NontrivialAt 165 s fun t => t.pc = nontrivialExe.addrOf 170 ∧ t.data.regs = setupRegs s i ∧
      t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 3; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      sym => kstep 1; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) [index, setupRegs, Nat.mod_eq_of_lt fit,
          Nat.mod_eq_of_lt (show i < 2^64 by omega)]
        rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide) fit]
        apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        change (i%2^64) >>> 6 = (i/64)%2^64
        rw [Nat.shiftRight_eq_div_pow]
        omega
private theorem shift165 (s : MachineData) (i : Nat) (fit : i < 2^32)
    (a : s.regs.rax = 1) (c : s.regs.rcx = (setupRegs s i).rcx) :
    NontrivialAt 170 s fun t => t.pc = nontrivialExe.addrOf 171 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (mask i)} ∧ t.data.dmem = s.dmem := by
  have cnt : count6 s.regs.rcx = 63-i%64 := by
    rw [c]; change count6 (.ofBitVec (((BitVec.ofNat 32 i) ^^^ 63).setWidth 64)) = _
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] using count6_eq (BitVec.ofNat 32 i)
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    have lt : count6 s.regs.rcx < 64 := Nat.lt_succ_of_le (Nat.and_le_right ..)
    by_cases hz : count6 s.regs.rcx = 0 <;> by_cases ho : count6 s.regs.rcx = 1 <;>
      simp only [← count6.eq_def, lt, hz, ho, ite_true, ite_false, Kraken.Effects.All,
        BitVec.shiftLeft_zero, Nat.reduceEqDiff, Nat.reduceLT]
    all_goals intros; apply Eventually.done; refine ⟨rfl,?_,rfl⟩
    all_goals simp (config := {zetaDelta := true}) [mask, ← cnt, hz, ho, a, count6] <;>
      first | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 0 from hz]; rfl) | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 1 from ho]; rfl)


private theorem setup179 (s : MachineData) (i : Nat) (fit : i < 2^32)
    (index : s.regs.r10 = .ofNat i) :
    NontrivialAt 179 s fun t => t.pc = nontrivialExe.addrOf 184 ∧ t.data.regs = setupRegs s i ∧
      t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 3; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      sym => kstep 1; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) [index, setupRegs, Nat.mod_eq_of_lt fit,
          Nat.mod_eq_of_lt (show i < 2^64 by omega)]
        rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide) fit]
        apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        change (i%2^64) >>> 6 = (i/64)%2^64
        rw [Nat.shiftRight_eq_div_pow]
        omega
private theorem shift179 (s : MachineData) (i : Nat) (fit : i < 2^32)
    (a : s.regs.rax = 1) (c : s.regs.rcx = (setupRegs s i).rcx) :
    NontrivialAt 184 s fun t => t.pc = nontrivialExe.addrOf 185 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (mask i)} ∧ t.data.dmem = s.dmem := by
  have cnt : count6 s.regs.rcx = 63-i%64 := by
    rw [c]; change count6 (.ofBitVec (((BitVec.ofNat 32 i) ^^^ 63).setWidth 64)) = _
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] using count6_eq (BitVec.ofNat 32 i)
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    have lt : count6 s.regs.rcx < 64 := Nat.lt_succ_of_le (Nat.and_le_right ..)
    by_cases hz : count6 s.regs.rcx = 0 <;> by_cases ho : count6 s.regs.rcx = 1 <;>
      simp only [← count6.eq_def, lt, hz, ho, ite_true, ite_false, Kraken.Effects.All,
        BitVec.shiftLeft_zero, Nat.reduceEqDiff, Nat.reduceLT]
    all_goals intros; apply Eventually.done; refine ⟨rfl,?_,rfl⟩
    all_goals simp (config := {zetaDelta := true}) [mask, ← cnt, hz, ho, a, count6] <;>
      first | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 0 from hz]; rfl) | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 1 from ho]; rfl)


private theorem setup191 (s : MachineData) (i : Nat) (fit : i < 2^32)
    (index : s.regs.r8 = .ofNat i) :
    NontrivialAt 191 s fun t => t.pc = nontrivialExe.addrOf 196 ∧ t.data.regs = setupRegs s i ∧
      t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 3; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      sym => kstep 1; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) [index, setupRegs, Nat.mod_eq_of_lt fit,
          Nat.mod_eq_of_lt (show i < 2^64 by omega)]
        rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide) fit]
        apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        change (i%2^64) >>> 6 = (i/64)%2^64
        rw [Nat.shiftRight_eq_div_pow]
        omega
private theorem shift191 (s : MachineData) (i : Nat) (fit : i < 2^32)
    (a : s.regs.rax = 1) (c : s.regs.rcx = (setupRegs s i).rcx) :
    NontrivialAt 196 s fun t => t.pc = nontrivialExe.addrOf 197 ∧
      t.data.regs = {s.regs with rax := .ofBitVec (mask i)} ∧ t.data.dmem = s.dmem := by
  have cnt : count6 s.regs.rcx = 63-i%64 := by
    rw [c]; change count6 (.ofBitVec (((BitVec.ofNat 32 i) ^^^ 63).setWidth 64)) = _
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] using count6_eq (BitVec.ofNat 32 i)
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    have lt : count6 s.regs.rcx < 64 := Nat.lt_succ_of_le (Nat.and_le_right ..)
    by_cases hz : count6 s.regs.rcx = 0 <;> by_cases ho : count6 s.regs.rcx = 1 <;>
      simp only [← count6.eq_def, lt, hz, ho, ite_true, ite_false, Kraken.Effects.All,
        BitVec.shiftLeft_zero, Nat.reduceEqDiff, Nat.reduceLT]
    all_goals intros; apply Eventually.done; refine ⟨rfl,?_,rfl⟩
    all_goals simp (config := {zetaDelta := true}) [mask, ← cnt, hz, ho, a, count6] <;>
      first | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 0 from hz]; rfl) | (rw [show s.regs.rcx.toNat % 256 &&& 63 = 1 from ho]; rfl)


private theorem test (s : MachineData) (a : VSet n) (i : Nat) (ib : i < 2^32)
    (ar : s.regs.rax = .ofBitVec (mask i)) (dx : s.regs.rdx = .ofNat (i/64))
    (read : Mem.loadInt s.dmem (s.regs.r13.toBitVec + BitVec.ofNat 64 (i/64) * 8#64) 8 =
      some ((denseRowWord a.toNat (i/64)).toNat : Int)) :
    NontrivialAt 171 s fun t => t.pc = nontrivialExe.addrOf (if a.mem i then 190 else 173) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, Int64.toInt_zero, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,
      BitVec.add_zero, MachineData.load, Width.bytes, Width.bits, dx, show (UInt64.ofNat (i/64)).toBitVec = BitVec.ofNat 64 (i/64) by rfl,
      Kraken.Effects.All_require_read_access, read, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    intro _
    apply nontrivialBranch (k := 172) (cc := .ne) (label := "L261") _ rfl (dest := 190) rfl
    apply Eventually.done
    refine ⟨?_, rfl,rfl⟩
    have guard := bit_mask (denseRowWord a.toNat (i/64)) i
    rw [denseRowWord_mem] at guard
    simp (config := {zetaDelta := true}) [CondCode.interp, ar, BitVec.and_comm]
    rw [BitVec.and_comm (mask i)]
    cases h : a.mem i
    · simp [guard.mpr h]
    · simp [show denseRowWord a.toNat (i/64) &&& mask i ≠ 0#64 by intro z; simp [h] at guard; exact guard z]


theorem insert_word (a : VSet n) (i j : Nat) (ib : i<n) :
    denseRowWord (a.insert i).toNat j =
    if j=i/64 then denseRowWord a.toNat j ||| mask i else denseRowWord a.toNat j := by
  apply BitVec.eq_of_getMsbD_eq
  intro v vb
  rw [dense_msb _ _ v vb,VSet.mem_insert]
  by_cases same : j=i/64
  · rw [ite_eq_left same,BitVec.getMsbD_or,dense_msb _ _ v vb]
    have bit : (mask i).getMsbD v = decide (v=i%64) := by
      rw [mask,← BitVec.twoPow_eq,BitVec.getMsbD_eq_getLsbD,BitVec.getLsbD_twoPow]
      simp [vb,show 63-i%64<64 by omega,show (63-i%64=64-1-v) ↔ v=i%64 by omega]
    rw [bit]
    by_cases atI : v=i%64
    · simp [atI,ib,show 64*j+i%64=i by omega]
    · simp [atI,ib,show i≠64*j+v by omega]
  · rw [ite_eq_right same,dense_msb _ _ v vb]
    simp [ib,show i≠64*j+v by omega]

def insertMem (mem : DataMem) (base : UInt64) (a : VSet n) (i : Nat) :=
  Mem.storeInt mem (wordAddress base (i/64)) 8 (denseRowWord (a.insert i).toNat (i/64)).toInt

private theorem write185 (s : MachineData) (a : VSet n) (i : Nat) (ib : i<n)
    (ar : s.regs.rax = .ofBitVec (mask i)) (dx : s.regs.rdx = .ofNat (i/64))
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 185 s fun t => t.pc = nontrivialExe.addrOf 186 ∧ t.data.regs = s.regs ∧
      t.data.dmem = insertMem s.dmem s.regs.r13 a i := by
  have pos : s.regs.r13.toBitVec + BitVec.ofNat 64 (i/64) * 8#64 = wordAddress s.regs.r13 (i/64) := by
    change _ + BitVec.ofNat 64 (i/64) * 8#64 = _ + BitVec.ofNat 64 (8*(i/64))
    rw [Nat.mul_comm 8, BitVec.ofNat_mul]
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    have rd := image (i/64) (by omega)
    change Mem.loadInt s.dmem (wordAddress s.regs.r13 (i/64)) 8 = _ at rd
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, Int64.toInt_zero, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,
      BitVec.add_zero, MachineData.load, Width.bytes, Width.bits, dx, show (UInt64.ofNat (i/64)).toBitVec = BitVec.ofNat 64 (i/64) by rfl,
      pos, Kraken.Effects.All_require_read_access, rd, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      ar, MachineData.store, Kraken.Effects.All_require_write_access]
    intros
    apply Eventually.done
    refine ⟨rfl,?_,?_⟩
    · rfl
    · simp (config := {zetaDelta := true}) [insertMem,insert_word a i (i/64) ib,BitVec.or_comm]

private theorem write197 (s : MachineData) (a : VSet n) (i : Nat) (ib : i<n)
    (ar : s.regs.rax = .ofBitVec (mask i)) (dx : s.regs.rdx = .ofNat (i/64))
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 197 s fun t => t.pc = nontrivialExe.addrOf 198 ∧ t.data.regs = s.regs ∧
      t.data.dmem = insertMem s.dmem s.regs.r13 a i := by
  have pos : s.regs.r13.toBitVec + BitVec.ofNat 64 (i/64) * 8#64 = wordAddress s.regs.r13 (i/64) := by
    change _ + BitVec.ofNat 64 (i/64) * 8#64 = _ + BitVec.ofNat 64 (8*(i/64))
    rw [Nat.mul_comm 8, BitVec.ofNat_mul]
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    have rd := image (i/64) (by omega)
    change Mem.loadInt s.dmem (wordAddress s.regs.r13 (i/64)) 8 = _ at rd
    simp (config := {zetaDelta := true}) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, Int64.toInt_zero, BitVec.ofInt_mul, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,
      BitVec.add_zero, MachineData.load, Width.bytes, Width.bits, dx, show (UInt64.ofNat (i/64)).toBitVec = BitVec.ofNat 64 (i/64) by rfl,
      pos, Kraken.Effects.All_require_read_access, rd, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      ar, MachineData.store, Kraken.Effects.All_require_write_access]
    intros
    apply Eventually.done
    refine ⟨rfl,?_,?_⟩
    · rfl
    · simp (config := {zetaDelta := true}) [insertMem,insert_word a i (i/64) ib,BitVec.or_comm]


def stable (r : Reg64s) := {r with rax := 0,rcx := 0,rdx := 0}

private theorem word_read (s : MachineData) (a : VSet n) (i : Nat) (ib : i<n)
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    Mem.loadInt s.dmem (s.regs.r13.toBitVec + BitVec.ofNat 64 (i/64)*8#64) 8 =
      some ((denseRowWord a.toNat (i/64)).toNat : Int) := by
  have rd := image (i/64) (by omega)
  change Mem.loadInt s.dmem (_ + BitVec.ofNat 64 (8*(i/64))) 8 = _ at rd
  rw [Nat.mul_comm 8,BitVec.ofNat_mul] at rd
  exact rd


private theorem bit165 (s : MachineData) (a : VSet n) (i : Nat) (ib : i<n) (fit : n < 2^31)
    (ix : s.regs.r10 = .ofNat i) (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 165 s fun t => t.pc = nontrivialExe.addrOf (if a.mem i then 190 else 173) ∧
      stable t.data.regs = stable s.regs ∧ t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (setup165 s i (by omega) ix)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  subst pc
  apply eventually_trans _ _ _ _ (shift165 b i (by omega) (by rw [br];rfl) (by rw [br];rfl))
  rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
  dsimp only at loc cr cm
  subst pc
  have rep : DenseRowAt c.dmem c.regs.r13 ((n+63)/64) a := by rw [cm,bm,cr,br];exact image
  apply eventually_weaken _ _ _ _ _ (test c a i (by omega) (by rw [cr]) (by rw [cr,br];rfl) (word_read c a i ib rep))
  rintro t ⟨atPC,reg,mem⟩
  exact ⟨atPC,by rw [reg,cr,br];rfl,by rw [mem,cm,bm]⟩

private theorem bit179 (s : MachineData) (a : VSet n) (i : Nat) (ib : i<n) (fit : n < 2^31)
    (ix : s.regs.r10 = .ofNat i) (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 179 s fun t => t.pc = nontrivialExe.addrOf 186 ∧
      stable t.data.regs = stable s.regs ∧ t.data.dmem = insertMem s.dmem s.regs.r13 a i := by
  apply eventually_trans _ _ _ _ (setup179 s i (by omega) ix)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  subst pc
  apply eventually_trans _ _ _ _ (shift179 b i (by omega) (by rw [br];rfl) (by rw [br];rfl))
  rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
  dsimp only at loc cr cm
  subst pc
  have rep : DenseRowAt c.dmem c.regs.r13 ((n+63)/64) a := by rw [cm,bm,cr,br];exact image
  apply eventually_weaken _ _ _ _ _ (write185 c a i ib (by rw [cr]) (by rw [cr,br];rfl) rep)
  rintro t ⟨atPC,reg,mem⟩
  exact ⟨atPC,by rw [reg,cr,br];rfl,by rw [mem,cm,bm];rw [cr,br];rfl⟩

private theorem bit191 (s : MachineData) (a : VSet n) (i : Nat) (ib : i<n) (fit : n < 2^31)
    (ix : s.regs.r8 = .ofNat i) (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a) :
    NontrivialAt 191 s fun t => t.pc = nontrivialExe.addrOf 198 ∧
      stable t.data.regs = stable s.regs ∧ t.data.dmem = insertMem s.dmem s.regs.r13 a i := by
  apply eventually_trans _ _ _ _ (setup191 s i (by omega) ix)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  subst pc
  apply eventually_trans _ _ _ _ (shift191 b i (by omega) (by rw [br];rfl) (by rw [br];rfl))
  rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
  dsimp only at loc cr cm
  subst pc
  have rep : DenseRowAt c.dmem c.regs.r13 ((n+63)/64) a := by rw [cm,bm,cr,br];exact image
  apply eventually_weaken _ _ _ _ _ (write197 c a i ib (by rw [cr]) (by rw [cr,br];rfl) rep)
  rintro t ⟨atPC,reg,mem⟩
  exact ⟨atPC,by rw [reg,cr,br];rfl,by rw [mem,cm,bm];rw [cr,br];rfl⟩

private theorem signed (v : Nat) (h : v < 2^31) : (BitVec.ofNat 32 v).toInt = (v : Int) := by
  rw [← BitVec.ofInt_natCast];exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

private theorem hint188 (s : MachineData) (i : Nat) (fit : i<2^31) (ix : s.regs.r10 = .ofNat i)
    (old : Int) (writable : Mem.loadInt s.dmem (frameSlot s (-72)) 4 = some old) :
    NontrivialAt 188 s fun t => t.pc = nontrivialExe.addrOf 345 ∧ t.data.regs = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem (frameSlot s (-72)) 4 (i : Int) := by
  unfold frameSlot at writable ⊢
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size,Width.bits,Width.bytes,BitVec.setWidth_eq,
      BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat,BitVec.add_zero,show BitVec.ofInt 64 0 = 0#64 by rfl,
      show (-72 : Int64).toInt = -72 by decide,MachineData.store,Kraken.Effects.All_require_write_access,
      Kraken.Effects.All,writable,ix,UInt64.toNat_ofNat',Nat.shiftRight_zero,BitVec.ofNat_toNat,
      Nat.mod_eq_of_lt (by omega : i<2^64),signed i fit]
    apply step_at (p := splitProgram ++ refineProgram) (k := 189) (d := ⸨dir| jmp L46f ⸩) rfl
    letI := nontrivialExe.labels
    have target : Kraken.label! "L46f" = nontrivialExe.addrOf 345 :=
      Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := splitProgram ++ refineProgram) (k := 345) (lbl := "L46f") rfl)
    simp only [Directive.interp,Instr.interp,Operation.interp,RelRegOrMem.interp,ConstExpr.interp!,
      Kraken.Effects.All,Int64.ofBitVec_toBitVec]
    rw [Int64.add_comm,Int64.sub_add_cancel,target]
    apply Eventually.done
    exact ⟨rfl,rfl,rfl⟩

private theorem hint200 (s : MachineData) (i : Nat) (fit : i<2^31) (ix : s.regs.r8 = .ofNat i)
    (old : Int) (writable : Mem.loadInt s.dmem (frameSlot s (-72)) 4 = some old) :
    NontrivialAt 200 s fun t => t.pc = nontrivialExe.addrOf 345 ∧ t.data.regs = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem (frameSlot s (-72)) 4 (i : Int) := by
  unfold frameSlot at writable ⊢
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size,Width.bits,Width.bytes,BitVec.setWidth_eq,
      BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat,BitVec.add_zero,show BitVec.ofInt 64 0 = 0#64 by rfl,
      show (-72 : Int64).toInt = -72 by decide,MachineData.store,Kraken.Effects.All_require_write_access,
      Kraken.Effects.All,writable,ix,UInt64.toNat_ofNat',Nat.shiftRight_zero,BitVec.ofNat_toNat,
      Nat.mod_eq_of_lt (by omega : i<2^64),signed i fit]
    apply step_at (p := splitProgram ++ refineProgram) (k := 201) (d := ⸨dir| jmp L46f ⸩) rfl
    letI := nontrivialExe.labels
    have target : Kraken.label! "L46f" = nontrivialExe.addrOf 345 :=
      Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := splitProgram ++ refineProgram) (k := 345) (lbl := "L46f") rfl)
    simp only [Directive.interp,Instr.interp,Operation.interp,RelRegOrMem.interp,ConstExpr.interp!,
      Kraken.Effects.All,Int64.ofBitVec_toBitVec]
    rw [Int64.add_comm,Int64.sub_add_cancel,target]
    apply Eventually.done
    exact ⟨rfl,rfl,rfl⟩


private theorem eq32 (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b = 0#32) ↔ a=b := by
  rw [show (BitVec.ofNat 32 a - BitVec.ofNat 32 b = 0#32) ↔ BitVec.ofNat 32 a = BitVec.ofNat 32 b by bv_omega]
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using eq
  · rintro rfl;rfl

private theorem choose_side (s : MachineData) (lo hi cut : Nat)
    (lb : lo<cut) (hb : cut≤hi) (fit : hi<2^31)
    (left : s.regs.r9 = .ofNat (cut-1)) (right : s.regs.r8 = .ofNat cut) (start : s.regs.r10 = .ofNat lo)
    (endAt : Mem.loadInt s.dmem (frameSlot s (-88)) 4 = some (hi : Int)) :
    NontrivialAt 173 s fun t => t.pc = nontrivialExe.addrOf (if cut-1-lo < hi-cut then 179 else 190) ∧
      stable t.data.regs = stable s.regs ∧ t.data.dmem = s.dmem := by
  have sub (a b : Nat) (h : b≤a) : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a-b) := by
    rw [←Nat.sub_add_cancel h,BitVec.ofNat_add,BitVec.add_sub_cancel]
    simp
  unfold frameSlot at endAt
  unfold NontrivialAt
  sym => kstep 3; tactic =>
    read_operand
    rw [endAt]
    simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
    sym => kstep 2; tactic =>
      apply nontrivialBranch (k := 178) (cc := .ae) (label := "L261") _ rfl (dest := 190) rfl
      apply Eventually.done
      refine ⟨?_,rfl,rfl⟩
      simp (config := {zetaDelta := true}) [CondCode.interp,subBorrow,left,right,start,UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : cut<2^64),Nat.mod_eq_of_lt (by omega : lo<2^64),
        Nat.mod_eq_of_lt (by omega : cut-1<2^64),Nat.mod_eq_of_lt (by omega : hi<2^32),
        Nat.mod_eq_of_lt (by omega : cut<2^32),Nat.mod_eq_of_lt (by omega : lo<2^32),
        Nat.mod_eq_of_lt (by omega : cut-1<2^32),sub hi cut hb, sub (cut-1) lo (by omega)]
      by_cases lt : cut-1-lo<hi-cut
      · simp [lt,show ¬(4294967296-cut+hi)%4294967296 ≤ (4294967296-lo+(cut-1))%4294967296 by omega]
      · simp [lt,show (4294967296-cut+hi)%4294967296 ≤ (4294967296-lo+(cut-1))%4294967296 by omega]

private theorem check_left_hint (s : MachineData) (lo left : Nat) (loFit : lo<2^32) (leftFit : left<2^32)
    (ix : s.regs.r9 = .ofNat left) (base : s.regs.r10 = .ofNat lo) :
    NontrivialAt 186 s fun t => t.pc = nontrivialExe.addrOf (if left=lo then 188 else 345) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    apply nontrivialBranch (k := 187) (cc := .ne) (label := "L46f") _ rfl (dest := 345) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,ix,base,
      Nat.mod_eq_of_lt (by omega : left<2^64),Nat.mod_eq_of_lt (by omega : lo<2^64),eq32 left lo leftFit loFit]

private theorem check_right_hint (s : MachineData) (hi cut : Nat) (hf : hi<2^32) (cf : cut<2^32)
    (ix : s.regs.r8 = .ofNat cut) (endAt : Mem.loadInt s.dmem (frameSlot s (-88)) 4 = some (hi : Int)) :
    NontrivialAt 198 s fun t => t.pc = nontrivialExe.addrOf (if cut=hi then 200 else 345) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold frameSlot at endAt
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    read_operand
    rw [endAt]
    simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
    apply nontrivialBranch (k := 199) (cc := .ne) (label := "L46f") _ rfl (dest := 345) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,ix,Nat.mod_eq_of_lt (by omega : cut<2^64),eq32 cut hi cf hf]


def rightSide (a : VSet n) (lo hi cut : Nat) : Bool :=
  a.mem lo || decide (hi-cut ≤ cut-1-lo)

def sideIndex (a : VSet n) (lo hi cut : Nat) := if rightSide a lo hi cut then cut else lo

def newHint (a : VSet n) (lo hi cut : Nat) : Bool :=
  if rightSide a lo hi cut then cut == hi else cut-1 == lo

def updateMem (mem : DataMem) (active : UInt64) (hint : BitVec 64) (a : VSet n) (lo hi cut : Nat) :=
  let i := sideIndex a lo hi cut
  let m := insertMem mem active a i
  if newHint a lo hi cut then Mem.storeInt m hint 4 (i : Int) else m

private theorem endLeft (s : MachineData) (a : VSet n) (lo hi cut : Nat)
    (fit : n<2^31) (hb : hi<n) (lb : lo<cut) (cb : cut≤hi)
    (idx : s.regs.r10 = .ofNat lo)
    (left : s.regs.r9 = .ofNat (cut-1))
    (old : Int) (hint : Mem.loadInt s.dmem (frameSlot s (-72)) 4 = some old)
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a)
    (sep : ∀ k ∈ [(-72 : Int),-88], ByteDisjoint (frameSlot s k) 4 (wordAddress s.regs.r13 (lo/64)) 8) :
    let mem := insertMem s.dmem s.regs.r13 a lo
    NontrivialAt 179 s fun t => t.pc = nontrivialExe.addrOf 345 ∧ stable t.data.regs = stable s.regs ∧
      t.data.dmem = if cut-1=lo then Mem.storeInt mem (frameSlot s (-72)) 4 (lo : Int) else mem := by
  dsimp only
  apply eventually_trans _ _ _ _ (bit179 s a lo (by omega) fit idx image)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  subst pc
  have sameBase : b.regs.rbp = s.regs.rbp := by have x := congrArg Reg64s.rbp br;exact x
  have sameSlot (k : Int) : frameSlot b k = frameSlot s k := by simp [frameSlot,sameBase]
  have memory (k : Int) (h : k ∈ [(-72 : Int),-88]) :
      Mem.loadInt b.dmem (frameSlot b k) 4 = Mem.loadInt s.dmem (frameSlot s k) 4 := by
    rw [sameSlot,bm,insertMem,load_store_other _ _ _ _ _ _ (sep k h)]
  have ix : b.regs.r10 = .ofNat lo := by have x := congrArg Reg64s.r10 br;exact x.trans idx
  apply eventually_trans _ _ _ _ (check_left_hint b lo (cut-1) (by omega) (by omega) (by have x := congrArg Reg64s.r9 br;exact x.trans left) ix)
  rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
  dsimp only at loc cr cm
  by_cases eq : cut-1=lo
  · simp only [eq,ite_true] at loc ⊢
    subst pc
    apply eventually_weaken _ _ _ _ _ (hint188 c lo (by omega) (by rw [cr];exact ix) old
      (by rw [cm];change Mem.loadInt b.dmem (c.regs.rbp.toBitVec + _) _ = _;rw [cr];exact (memory _ (by decide)).trans hint))
    rintro t ⟨pc,regs,mem⟩
    refine ⟨pc,by rw [regs,cr,br],?_⟩
    have slotC (k : Int) : frameSlot c k = frameSlot s k := by unfold frameSlot;rw [cr,sameBase]
    rw [mem,cm,bm,slotC] <;> rw [eq]
  · simp only [eq,ite_false] at loc ⊢
    apply Eventually.done
    exact ⟨loc,by rw [cr,br],cm.trans bm⟩

private theorem endRight (s : MachineData) (a : VSet n) (lo hi cut : Nat)
    (fit : n<2^31) (hb : hi<n) (lb : lo<cut) (cb : cut≤hi)
    (idx : s.regs.r8 = .ofNat cut)
    (last : Mem.loadInt s.dmem (frameSlot s (-88)) 4 = some (hi : Int))
    (old : Int) (hint : Mem.loadInt s.dmem (frameSlot s (-72)) 4 = some old)
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a)
    (sep : ∀ k ∈ [(-72 : Int),-88], ByteDisjoint (frameSlot s k) 4 (wordAddress s.regs.r13 (cut/64)) 8) :
    let mem := insertMem s.dmem s.regs.r13 a cut
    NontrivialAt 190 s fun t => t.pc = nontrivialExe.addrOf 345 ∧ stable t.data.regs = stable s.regs ∧
      t.data.dmem = if cut=hi then Mem.storeInt mem (frameSlot s (-72)) 4 (cut : Int) else mem := by
  dsimp only
  apply step_at (p := splitProgram ++ refineProgram) (k := 190) (d := .label "L261") rfl
  apply eventually_trans _ _ _ _ (bit191 s a cut (by omega) fit idx image)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  subst pc
  have sameBase : b.regs.rbp = s.regs.rbp := by have x := congrArg Reg64s.rbp br;exact x
  have sameSlot (k : Int) : frameSlot b k = frameSlot s k := by simp [frameSlot,sameBase]
  have memory (k : Int) (h : k ∈ [(-72 : Int),-88]) :
      Mem.loadInt b.dmem (frameSlot b k) 4 = Mem.loadInt s.dmem (frameSlot s k) 4 := by
    rw [sameSlot,bm,insertMem,load_store_other _ _ _ _ _ _ (sep k h)]
  have ix : b.regs.r8 = .ofNat cut := by have x := congrArg Reg64s.r8 br;exact x.trans idx
  apply eventually_trans _ _ _ _ (check_right_hint b hi cut (by omega) (by omega) ix ((memory _ (by decide)).trans last))
  rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
  dsimp only at loc cr cm
  by_cases eq : cut=hi
  · simp only [eq,ite_true] at loc ⊢
    subst pc
    apply eventually_weaken _ _ _ _ _ (hint200 c cut (by omega) (by rw [cr];exact ix) old
      (by rw [cm];change Mem.loadInt b.dmem (c.regs.rbp.toBitVec + _) _ = _;rw [cr];exact (memory _ (by decide)).trans hint))
    rintro t ⟨pc,regs,mem⟩
    refine ⟨pc,by rw [regs,cr,br],?_⟩
    have slotC (k : Int) : frameSlot c k = frameSlot s k := by unfold frameSlot;rw [cr,sameBase]
    rw [mem,cm,bm,slotC] <;> rw [eq]
  · simp only [eq,ite_false] at loc ⊢
    apply Eventually.done
    exact ⟨loc,by rw [cr,br],cm.trans bm⟩


theorem policy (s : MachineData) (a : VSet n) (lo hi cut : Nat)
    (fit : n<2^31) (hb : hi<n) (lb : lo<cut) (cb : cut≤hi)
    (first : s.regs.r10 = .ofNat lo) (left : s.regs.r9 = .ofNat (cut-1)) (right : s.regs.r8 = .ofNat cut)
    (last : Mem.loadInt s.dmem (frameSlot s (-88)) 4 = some (hi : Int))
    (old : Int) (hint : Mem.loadInt s.dmem (frameSlot s (-72)) 4 = some old)
    (image : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) a)
    (sep : ∀ i ∈ [lo,cut], ∀ k ∈ [(-72 : Int),-88], ByteDisjoint (frameSlot s k) 4 (wordAddress s.regs.r13 (i/64)) 8) :
    NontrivialAt 165 s fun t => t.pc = nontrivialExe.addrOf 345 ∧ stable t.data.regs = stable s.regs ∧
      t.data.dmem = updateMem s.dmem s.regs.r13 (frameSlot s (-72)) a lo hi cut := by
  have L (d : MachineData) (dr : stable d.regs = stable s.regs) (dm : d.dmem=s.dmem)
      (choice : rightSide a lo hi cut = false) :
      NontrivialAt 179 d fun t => t.pc = nontrivialExe.addrOf 345 ∧ stable t.data.regs = stable s.regs ∧
        t.data.dmem = updateMem s.dmem s.regs.r13 (frameSlot s (-72)) a lo hi cut := by
    have base : d.regs.r13 = s.regs.r13 := by have h := congrArg Reg64s.r13 dr;exact h
    have loc (k : Int) : frameSlot d k = frameSlot s k := by
      have h := congrArg Reg64s.rbp dr;unfold frameSlot;change d.regs.rbp = s.regs.rbp at h;rw [h]
    apply eventually_weaken _ _ _ _ _ (endLeft d a lo hi cut fit hb lb cb
      (by have h := congrArg Reg64s.r10 dr;exact h.trans first) (by have h := congrArg Reg64s.r9 dr;exact h.trans left)
      old (by rw [dm,loc];exact hint) (by rw [dm,base];exact image) (by intro k hk;rw [loc,base];exact sep lo (by simp) k hk))
    rintro t ⟨pc,reg,mem⟩
    exact ⟨pc,reg.trans dr,by simpa [updateMem,sideIndex,newHint,choice,dm,base,loc] using mem⟩
  have R (d : MachineData) (dr : stable d.regs = stable s.regs) (dm : d.dmem=s.dmem)
      (choice : rightSide a lo hi cut = true) :
      NontrivialAt 190 d fun t => t.pc = nontrivialExe.addrOf 345 ∧ stable t.data.regs = stable s.regs ∧
        t.data.dmem = updateMem s.dmem s.regs.r13 (frameSlot s (-72)) a lo hi cut := by
    have base : d.regs.r13 = s.regs.r13 := by have h := congrArg Reg64s.r13 dr;exact h
    have loc (k : Int) : frameSlot d k = frameSlot s k := by
      have h := congrArg Reg64s.rbp dr;unfold frameSlot;change d.regs.rbp = s.regs.rbp at h;rw [h]
    apply eventually_weaken _ _ _ _ _ (endRight d a lo hi cut fit hb lb cb
      (by have h := congrArg Reg64s.r8 dr;exact h.trans right) (by rw [dm,loc];exact last)
      old (by rw [dm,loc];exact hint) (by rw [dm,base];exact image) (by intro k hk;rw [loc,base];exact sep cut (by simp) k hk))
    rintro t ⟨pc,reg,mem⟩
    exact ⟨pc,reg.trans dr,by simpa [updateMem,sideIndex,newHint,choice,dm,base,loc] using mem⟩
  apply eventually_trans _ _ _ _ (bit165 s a lo (by omega) fit first image)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  cases hit : a.mem lo with
  | true =>
    simp only [hit,ite_true] at loc
    subst pc
    exact R b br bm (by simp [rightSide,hit])
  | false =>
    simp only [hit,Bool.false_eq_true,ite_false] at loc
    subst pc
    apply eventually_trans _ _ _ _ (choose_side b lo hi cut lb cb (by omega)
      (by have h := congrArg Reg64s.r9 br;exact h.trans left) (by have h := congrArg Reg64s.r8 br;exact h.trans right)
      (by have h := congrArg Reg64s.r10 br;exact h.trans first) (by have h := congrArg Reg64s.rbp br
                                                                    change b.regs.rbp = s.regs.rbp at h
                                                                    unfold frameSlot at last ⊢;rw [bm,h];exact last))
    rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
    dsimp only at loc cr cm
    by_cases lt : cut-1-lo < hi-cut
    · simp only [lt,ite_true] at loc
      subst pc
      exact L c (cr.trans br) (cm.trans bm) (by simp [rightSide,hit,show ¬hi-cut ≤ cut-1-lo by omega])
    · simp only [lt,ite_false] at loc
      subst pc
      exact R c (cr.trans br) (cm.trans bm) (by simp [rightSide,hit,show hi-cut ≤ cut-1-lo by omega])


private theorem start_boundary (s : MachineData) (cut level : Nat) (pos : 0 < cut) (fit : cut < 2^31) (lev : level < 2^31)
    (ix : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 cut)
    (read : Mem.loadInt s.dmem (frameSlot s (-68)) 4 = some (level : Int)) :
    NontrivialAt 155 s fun t => t.pc = nontrivialExe.addrOf 158 ∧ t.data.regs =
      {s.regs with r8 := .ofNat cut,r9 := .ofNat (cut-1),rcx := .ofNat level} ∧ t.data.dmem = s.dmem := by
  unfold frameSlot at read
  unfold NontrivialAt
  sym => kstep 3; tactic =>
    read_operand
    rw [read]
    simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
    apply Eventually.done
    refine ⟨rfl,?_,rfl⟩
    simp (config := {zetaDelta := true}) [ix,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : cut<2^32),
      BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : level<2^32)]
    refine ⟨rfl,rfl,?_⟩
    apply UInt64.toBitVec_inj.mp
    have narrow : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 cut := ix
    have dec : BitVec.ofNat 32 cut + 4294967295#32 = BitVec.ofNat 32 (cut-1) := by
      rw [show cut = (cut-1)+1 by omega,BitVec.ofNat_add]
      simp [BitVec.add_assoc]
    change ((s.regs.rax.toBitVec + 18446744073709551615#64).setWidth 32).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide),narrow,show (18446744073709551615#64).setWidth 32 = 4294967295#32 by rfl, dec,
      BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : cut-1<2^32)]
    rfl

private theorem write_boundary (s : MachineData) (i level : Nat) (ib : i < 2^31) (lev : level < 2^31)
    (ix : s.regs.r9 = .ofNat i) (arg : s.regs.rcx = .ofNat level)
    (old : Int) (present : Mem.loadInt s.dmem (labelSlot s.regs.r12.toBitVec i) 4 = some old) :
    NontrivialAt 158 s fun t => t.pc = nontrivialExe.addrOf 159 ∧ t.data.regs = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem (labelSlot s.regs.r12.toBitVec i) 4 (level : Int) := by
  unfold NontrivialAt
  unfold labelSlot at present ⊢
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,BitVec.setWidth_eq,
      BitVec.ofInt_toInt,BitVec.ofInt_mul,BitVec.ofNat_uInt64ToNat,BitVec.add_zero,Int64.toInt_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl,show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 by rfl,
      MachineData.store,Kraken.Effects.All_require_write_access,ix,arg,UInt64.toNat_ofNat',Nat.shiftRight_zero,
      BitVec.ofNat_toNat,show (UInt64.ofNat i).toBitVec = BitVec.ofNat 64 i by rfl,
      Nat.mod_eq_of_lt (by omega : level<2^64),Nat.mod_eq_of_lt (by omega : i<2^64),signed _ lev,present,Kraken.Effects.All]
    apply Eventually.done
    exact ⟨rfl,rfl,rfl⟩

private theorem boundary_mash (s : MachineData) (code i : Nat) (ix : s.regs.r9 = .ofNat i)
    (cc : s.regs.r14 = .ofNat code) (cf : code < 2^32) (ib : i<2^32) :
    NontrivialAt 159 s fun t => t.pc = nontrivialExe.addrOf 162 ∧
      t.data.regs = {s.regs with r14 := .ofNat (mash code i)} ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    intros
    sym => kstep 2; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      apply Eventually.done
      refine ⟨rfl,?_,rfl⟩
      simp (config := {zetaDelta := true}) [cc,ix,mash, Nat.mod_eq_of_lt cf, Nat.mod_eq_of_lt ib,
        Nat.mod_eq_of_lt (by omega : code < 2^64),Nat.mod_eq_of_lt (by omega : i < 2^64)]
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      change ((_ &&& _ : BitVec 64).toNat) =
        (((BitVec.ofNat 64 code ^^^ 27421#64) + BitVec.ofNat 64 i) &&& 32767#64).toNat
      simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_add,BitVec.toNat_xor,
        Nat.mod_eq_of_lt (by omega : i<2^64),Nat.mod_eq_of_lt (by omega : code<2^64)]
      change (i+(code ^^^ 27421))%2^32%2^64%2^32%2^64 &&& 32767 =
        (((code ^^^ 27421)+i)%2^64 &&& 32767)
      rw [show (32767 : Nat) = 2^15-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
      omega

private theorem count_step (s : MachineData) (cells lo : Nat) (ptr : BitVec 64)
    (cf : cells+1<2^31) (lf : lo<2^32)
    (num : Mem.loadInt s.dmem (frameSlot s (-56)) 8 = some (ptr.toNat : Int))
    (read : Mem.loadInt s.dmem ptr 4 = some (cells : Int))
    (first : Mem.loadInt s.dmem (frameSlot s (-84)) 4 = some (lo : Int))
    (sep : ByteDisjoint (frameSlot s (-84)) 4 ptr 4) :
    NontrivialAt 162 s fun t => t.pc = nontrivialExe.addrOf 165 ∧ t.data.regs =
      {s.regs with rax := .ofBitVec ptr,r10 := .ofNat lo} ∧
      t.data.dmem = Mem.storeInt s.dmem ptr 4 ((cells+1 : Nat) : Int) := by
  have signedInc : (BitVec.ofNat 32 cells + 1#32).toInt = ((cells+1 : Nat) : Int) := by
    rw [← BitVec.ofNat_add]; exact signed _ cf
  have inc : (BitVec.ofNat 32 cells + (1 : BitVec 32)).toInt = ((cells+1 : Nat) : Int) := signedInc
  have after := (load_store_other s.dmem _ _ 4 4 ((cells+1 : Nat) : Int) sep).trans first
  unfold frameSlot at num after
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    read_operand
    rw [num]
    simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
    sym => kstep 1; tactic =>
      read_operand
      rw [read]
      simp (config := {zetaDelta := true}) only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat,MachineData.store,
        Width.bytes,Width.bits,Kraken.Effects.All_require_write_access,read,BitVec.setWidth_eq,signedInc]
      sym => kstep 1; tactic =>
        read_operand
        rw [inc,after]
        simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) lf]
        rfl



private theorem guard151 (s : MachineData) (cut lo : Nat) (cf : cut<2^32) (bf : lo<2^32)
    (ix : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 cut)
    (rd : Mem.loadInt s.dmem (frameSlot s (-84)) 4 = some (lo : Int)) :
    NontrivialAt 151 s fun t => t.pc = nontrivialExe.addrOf (if cut≤lo then 345 else 153) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold frameSlot at rd
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    read_operand
    rw [rd]
    simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
    apply nontrivialBranch (k := 152) (cc := .be) (label := "L46f") _ rfl (dest := 345) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,ix,subBorrow,eq32 cut lo cf bf,
      Nat.mod_eq_of_lt cf,Nat.mod_eq_of_lt bf]
    by_cases eq : cut=lo <;> by_cases lt : cut<lo <;>
      simp [eq,lt,show cut≤lo ↔ cut<lo ∨ cut=lo by omega,show lo<cut ↔ ¬(cut<lo ∨ cut=lo) by omega]

private theorem guard153 (s : MachineData) (cut hi : Nat) (cf : cut<2^32) (bf : hi<2^32)
    (ix : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 cut)
    (rd : Mem.loadInt s.dmem (frameSlot s (-88)) 4 = some (hi : Int)) :
    NontrivialAt 153 s fun t => t.pc = nontrivialExe.addrOf (if hi<cut then 345 else 155) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  unfold frameSlot at rd
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    read_operand
    rw [rd]
    simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
    apply nontrivialBranch (k := 154) (cc := .a) (label := "L46f") _ rfl (dest := 345) rfl
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,ix,subBorrow,eq32 cut hi cf bf,
      Nat.mod_eq_of_lt cf,Nat.mod_eq_of_lt bf]
    by_cases eq : cut=hi <;> by_cases lt : cut<hi <;>
      simp [eq,lt,show hi≤cut ↔ ¬cut<hi by omega,show cut≤hi ↔ cut<hi ∨ cut=hi by omega,show hi<cut ↔ ¬(cut<hi ∨ cut=hi) by omega]

private def boundaryAddress (s : MachineData) (cut : Nat) := labelSlot s.regs.r12.toBitVec (cut-1)

private def boundaryMem (s : MachineData) (level cut : Nat) :=
  Mem.storeInt s.dmem (boundaryAddress s cut) 4 (level : Int)

private def countedMem (s : MachineData) (level cut cells : Nat) (ptr : BitVec 64) :=
  Mem.storeInt (boundaryMem s level cut) ptr 4 ((cells+1 : Nat) : Int)

structure CellData (s : MachineData) (st : RefineSt n) (level lo hi : Nat) (ptr : BitVec 64) : Prop where
  cells : Mem.loadInt s.dmem ptr 4 = some (st.numcells : Int)
  countPtr : Mem.loadInt s.dmem (frameSlot s (-56)) 8 = some (ptr.toNat : Int)
  first : Mem.loadInt s.dmem (frameSlot s (-84)) 4 = some (lo : Int)
  last : Mem.loadInt s.dmem (frameSlot s (-88)) 4 = some (hi : Int)
  lev : Mem.loadInt s.dmem (frameSlot s (-68)) 4 = some (level : Int)
  hint : Mem.loadInt s.dmem (frameSlot s (-72)) 4 = some (st.hint : Int)
  code : s.regs.r14 = .ofNat st.longcode
  ptn : LabelsAt s.dmem s.regs.r12.toBitVec st.ptn
  active : DenseRowAt s.dmem s.regs.r13 ((n+63)/64) st.active

/-- The partition cell, active bitset, local variables, and counter are
    separate native allocations. Each obligation is a byte-range property. -/
structure Separate (s : MachineData) (st : RefineSt n) (lo hi cut : Nat) (ptr : BitVec 64) : Prop where
  ptrPtn : ByteDisjoint ptr 4 (boundaryAddress s cut) 4
  framePtn : ∀ off w, (off,w) ∈ [((-56 : Int),8),(-84,4),(-88,4),(-72,4)] →
    ByteDisjoint (frameSlot s off) w (boundaryAddress s cut) 4
  frameCount : ∀ off ∈ [(-84 : Int),-88,-72], ByteDisjoint (frameSlot s off) 4 ptr 4
  rowPtn : ∀ j < (n+63)/64, ByteDisjoint (wordAddress s.regs.r13 j) 8 (boundaryAddress s cut) 4
  rowCount : ∀ j < (n+63)/64, ByteDisjoint (wordAddress s.regs.r13 j) 8 ptr 4
  ptnDistinct : ∀ j < n, j≠cut-1 → ByteDisjoint (labelSlot s.regs.r12.toBitVec j) 4 (boundaryAddress s cut) 4
  ptnCount : ∀ j < n, ByteDisjoint (labelSlot s.regs.r12.toBitVec j) 4 ptr 4
  ptnActive : ∀ j < n, ∀ i ∈ [lo,cut], ByteDisjoint (labelSlot s.regs.r12.toBitVec j) 4 (wordAddress s.regs.r13 (i/64)) 8
  ptnHint : ∀ j < n, ByteDisjoint (labelSlot s.regs.r12.toBitVec j) 4 (frameSlot s (-72)) 4
  countActive : ∀ i ∈ [lo,cut], ByteDisjoint ptr 4 (wordAddress s.regs.r13 (i/64)) 8
  countHint : ByteDisjoint ptr 4 (frameSlot s (-72)) 4
  rowHint : ∀ j < (n+63)/64, ByteDisjoint (wordAddress s.regs.r13 j) 8 (frameSlot s (-72)) 4
  frameRow : ∀ i ∈ [lo,cut], ∀ off ∈ [(-72 : Int),-88], ByteDisjoint (frameSlot s off) 4 (wordAddress s.regs.r13 (i/64)) 8

def preserved (r : Reg64s) := {r with rax := 0,rcx := 0,rdx := 0,r8 := 0,r9 := 0,r10 := 0,r14 := 0}

private theorem modify_cell (s : MachineData) (st : RefineSt n) (level lo hi cut : Nat) (ptr : BitVec 64)
    (fit : n<2^31) (lb : lo<cut) (cb : cut≤hi) (hb : hi<n) (ps : st.ptn.size=n) (lev : level<2^31)
    (cf : st.numcells+1<2^31) (codeFit : st.longcode<2^32)
    (ix : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 cut)
    (h : CellData s st level lo hi ptr) (sep : Separate s st lo hi cut ptr) :
    NontrivialAt 155 s fun t => t.pc = nontrivialExe.addrOf 345 ∧ preserved t.data.regs = preserved s.regs ∧
      t.data.regs.r14 = .ofNat (mash st.longcode (cut-1)) ∧
      t.data.dmem = updateMem (countedMem s level cut st.numcells ptr) s.regs.r13 (frameSlot s (-72)) st.active lo hi cut := by
  apply eventually_trans _ _ _ _ (start_boundary s cut level (by omega) (by omega) lev ix h.lev)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  subst pc
  apply eventually_trans _ _ _ _ (write_boundary b (cut-1) level (by omega) lev (by rw [br]) (by rw [br])
    (st.ptn[cut-1]! : Int) (by rw [bm,br];exact h.ptn _ (by omega)))
  rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
  dsimp only at loc cr cm
  subst pc
  have memC : c.dmem = boundaryMem s level cut := by rw [cm,bm,br];rfl
  apply eventually_trans _ _ _ _ (boundary_mash c st.longcode (cut-1) (by rw [cr,br]) (by rw [cr,br];exact h.code) codeFit (by omega))
  rintro ⟨d,pc⟩ ⟨loc,dr,dm⟩
  dsimp only at loc dr dm
  subst pc
  rw [memC] at dm
  have fD (off : Int) : frameSlot d off = frameSlot s off := by unfold frameSlot;rw [dr,cr,br]
  have loadD (off : Int) (w : Nat) (hw : (off,w) ∈ [((-56 : Int),8),(-84,4),(-88,4),(-72,4)]) :
      Mem.loadInt d.dmem (frameSlot d off) w = Mem.loadInt s.dmem (frameSlot s off) w := by
    rw [dm,fD,boundaryMem,load_store_other _ _ _ _ _ _ (sep.framePtn off w hw)]
  apply eventually_trans _ _ _ _ (count_step d st.numcells lo ptr cf (by omega)
    ((loadD _ _ (by decide)).trans h.countPtr)
    (by rw [dm,boundaryMem,load_store_other _ _ _ _ _ _ sep.ptrPtn];exact h.cells)
    ((loadD _ _ (by decide)).trans h.first) (by rw [fD];exact sep.frameCount _ (by decide)))
  rintro ⟨e,pc⟩ ⟨loc,er,em⟩
  dsimp only at loc er em
  subst pc
  rw [dm] at em
  change e.dmem = countedMem s level cut st.numcells ptr at em
  have fE (off : Int) : frameSlot e off = frameSlot s off := by unfold frameSlot;rw [er,dr,cr,br]
  have actE : e.regs.r13 = s.regs.r13 := by rw [er,dr,cr,br]
  have loadE (off : Int) (hw : off ∈ [(-88 : Int),-72]) :
      Mem.loadInt e.dmem (frameSlot e off) 4 = Mem.loadInt s.dmem (frameSlot s off) 4 := by
    have h1 : off ∈ [(-84 : Int),-88,-72] := by simp at hw ⊢;omega
    have h2 : (off,4) ∈ [((-56 : Int),8),(-84,4),(-88,4),(-72,4)] := by simp at hw ⊢;omega
    rw [em,fE,countedMem,load_store_other _ _ _ _ _ _ (sep.frameCount off h1),boundaryMem,
      load_store_other _ _ _ _ _ _ (sep.framePtn off 4 h2)]
  have row : DenseRowAt e.dmem e.regs.r13 ((n+63)/64) st.active := by
    intro j jb
    change Mem.loadInt e.dmem (wordAddress e.regs.r13 j) 8 = _
    rw [em,actE,countedMem,load_store_other _ _ _ _ _ _ (sep.rowCount j jb),boundaryMem,load_store_other _ _ _ _ _ _ (sep.rowPtn j jb)]
    exact h.active j jb
  apply eventually_weaken _ _ _ _ _ (policy e st.active lo hi cut fit hb lb cb (by rw [er]) (by rw [er,dr,cr,br])
    (by rw [er,dr,cr,br]) ((loadE _ (by decide)).trans h.last) (st.hint : Int) ((loadE _ (by decide)).trans h.hint)
    row (by intro i incl k hk;rw [fE,actE];exact sep.frameRow i incl k hk))
  rintro t ⟨pc,reg,mem⟩
  have p : preserved t.data.regs = preserved e.regs := by have h := congrArg preserved reg;exact h
  have code := congrArg Reg64s.r14 reg
  change t.data.regs.r14 = e.regs.r14 at code
  exact ⟨pc,by rw [p,er,dr,cr,br];rfl,by rw [code,er,dr],by rw [mem,em,actE,fE]⟩

theorem insert_represents (mem : DataMem) (base : UInt64) (a : VSet n) (i : Nat)
    (image : DenseRowAt mem base ((n+63)/64) a) (fit : n < 2^32) (ib : i < n) :
    DenseRowAt (insertMem mem base a i) base ((n+63)/64) (a.insert i) := by
  intro j jb
  by_cases same : j=i/64
  · subst j
    unfold insertMem
    rw [store_unsigned]
    apply load_store_same _ _ _ _ (by decide) (by omega)
    have hb := (denseRowWord (a.insert i).toNat (i/64)).isLt
    omega
  · change Mem.loadInt (insertMem mem base a i) (wordAddress base j) 8 = _
    unfold insertMem
    rw [load_store_other _ _ _ _ _ _ (apart_words base j (i/64) (by omega) (by omega) same),
      insert_word a i j ib,ite_eq_right same]
    exact image j jb

private theorem storeLabel (mem : DataMem) (base : BitVec 64) (lab : Array Nat) (i v : Nat)
    (h : LabelsAt mem base lab) (hi : i < lab.size) (hv : v < 2^32)
    (sep : ∀ j < lab.size, j ≠ i → ByteDisjoint (labelSlot base j) 4 (labelSlot base i) 4) :
    LabelsAt (Mem.storeInt mem (labelSlot base i) 4 (v : Int)) base (lab.set! i v) := by
  intro j hj
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj
  by_cases eq : i = j
  · subst j
    rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega)]
    simp [Array.set!_eq_setIfInBounds, getElem!_def, hi]
  · rw [load_store_other _ _ _ _ _ _ (sep j hj (Ne.symm eq)), h j hj]
    simp [Array.set!_eq_setIfInBounds, getElem!_def, hi, hj, eq, Ne.symm eq]


private theorem policy_ref (st : RefineSt n) (level lo hi cut : Nat) (inside : lo<cut ∧ cut≤hi) :
    trivialSplit level lo hi (cut : Int) ((cut : Int)-1) st =
      {st with
        ptn := st.ptn.set! (cut-1) level
        longcode := mash st.longcode (cut-1)
        numcells := st.numcells+1
        active := st.active.insert (sideIndex st.active lo hi cut)
        hint := if newHint st.active lo hi cut then sideIndex st.active lo hi cut else st.hint} := by
  have natLeft : ((cut : Int)-1).toNat = cut-1 := by omega
  have cond : (↑lo ≤ (cut : Int)-1 ∧ (cut : Int) ≤ ↑hi) := by omega
  simp only [trivialSplit,Int.ofNat_eq_natCast,cond,ite_true,Int.toNat_natCast,natLeft,sideIndex,newHint,rightSide]
  by_cases h : st.active.mem lo = true <;> by_cases side : hi-cut ≤ cut-1-lo <;>
    by_cases right : cut=hi <;> by_cases left : cut-1=lo <;> simp [h,side,right,left] <;> by_cases z : hi-cut=0 <;> simp [z]

private theorem trivial_no_split (st : RefineSt n) (level lo hi cut : Nat) (out : cut≤lo ∨ hi<cut) :
    trivialSplit level lo hi (cut : Int) ((cut : Int)-1) st = st := by
  rw [trivialSplit,ite_eq_right]
  simp only [Int.ofNat_eq_natCast];omega

structure Result (s : MachineData) (ptr : BitVec 64) (n : Nat) (st : RefineSt n) (t : MachineState) : Prop where
  pc : t.pc = nontrivialExe.addrOf 345
  frame : preserved t.data.regs = preserved s.regs
  code : t.data.regs.r14 = .ofNat st.longcode
  cells : Mem.loadInt t.data.dmem ptr 4 = some (st.numcells : Int)
  ptn : LabelsAt t.data.dmem s.regs.r12.toBitVec st.ptn
  active : DenseRowAt t.data.dmem s.regs.r13 ((n+63)/64) st.active
  hint : Mem.loadInt t.data.dmem (frameSlot s (-72)) 4 = some (st.hint : Int)

private theorem from_original {st : RefineSt n} (h : CellData s st level lo hi ptr) (t : MachineState)
    (pc : t.pc = nontrivialExe.addrOf 345) (reg : t.data.regs = s.regs) (mem : t.data.dmem = s.dmem) :
    Result s ptr n st t := by
  refine ⟨pc,by rw [reg],by rw [reg];exact h.code,?_,?_,?_,?_⟩
  all_goals rw [mem]
  · exact h.cells
  · exact h.ptn
  · exact h.active
  · exact h.hint

private theorem changed (s : MachineData) (st : RefineSt n) (level lo hi cut : Nat) (ptr : BitVec 64)
    (fit : n<2^31) (lb : lo<cut) (cb : cut≤hi) (hb : hi<n) (ps : st.ptn.size=n) (lev : level<2^31)
    (cf : st.numcells+1<2^31) (h : CellData s st level lo hi ptr) (sep : Separate s st lo hi cut ptr)
    (t : MachineState) (loc : t.pc = nontrivialExe.addrOf 345) (rg : preserved t.data.regs=preserved s.regs)
    (code : t.data.regs.r14=.ofNat (mash st.longcode (cut-1)))
    (mem : t.data.dmem=updateMem (countedMem s level cut st.numcells ptr) s.regs.r13 (frameSlot s (-72)) st.active lo hi cut) :
    Result s ptr n (trivialSplit level lo hi (cut : Int) ((cut : Int)-1) st) t := by
  let i := sideIndex st.active lo hi cut
  have inc : i ∈ [lo,cut] := by unfold i sideIndex;split <;> simp
  have ib : i < n := by simp at inc;omega
  let m := countedMem s level cut st.numcells ptr
  let after := insertMem m s.regs.r13 st.active i
  have active₀ : DenseRowAt m s.regs.r13 ((n+63)/64) st.active := by
    intro j jb
    change Mem.loadInt m (wordAddress s.regs.r13 j) 8 = _
    unfold m countedMem
    rw [load_store_other _ _ _ _ _ _ (sep.rowCount j jb),
      boundaryMem,load_store_other _ _ _ _ _ _ (sep.rowPtn j jb)]
    exact h.active j jb
  have act : DenseRowAt after s.regs.r13 ((n+63)/64) (st.active.insert i) := insert_represents _ _ _ _ active₀ (by omega) ib
  have cnt : Mem.loadInt after ptr 4 = some ((st.numcells+1 : Nat) : Int) := by
    unfold after insertMem
    rw [load_store_other _ _ _ _ _ _ (sep.countActive i inc)]
    unfold m countedMem;exact load_store_same _ _ _ _ (by decide) (by omega) (by omega)
  have part : LabelsAt after s.regs.r12.toBitVec (st.ptn.set! (cut-1) level) := by
    have orig := storeLabel s.dmem s.regs.r12.toBitVec st.ptn (cut-1) level h.ptn (by omega) (by omega)
      (fun j jb diff => sep.ptnDistinct j (by omega) diff)
    intro j jb
    have bound : j < n := by simpa [Array.set!_eq_setIfInBounds,ps] using jb
    unfold after insertMem m countedMem
    rw [load_store_other _ _ _ _ _ _ (sep.ptnActive j bound i inc),load_store_other _ _ _ _ _ _ (sep.ptnCount j bound)]
    exact orig j jb
  have hRead : Mem.loadInt after (frameSlot s (-72)) 4 = some (st.hint : Int) := by
    unfold after insertMem m countedMem
    rw [load_store_other _ _ _ _ _ _ (sep.frameRow i inc _ (by decide)),
      load_store_other _ _ _ _ _ _ (sep.frameCount _ (by decide)),boundaryMem,
      load_store_other _ _ _ _ _ _ (sep.framePtn _ _ (by decide))]
    exact h.hint
  rw [policy_ref st level lo hi cut ⟨lb,cb⟩]
  change t.data.dmem = if newHint st.active lo hi cut then Mem.storeInt after (frameSlot s (-72)) 4 (i : Int) else after at mem
  cases write : newHint st.active lo hi cut
  · simp only [write,Bool.false_eq_true,ite_false] at mem ⊢
    exact ⟨loc,rg,code,by rw [mem];exact cnt,by rw [mem];exact part,by rw [mem];exact act,by rw [mem];exact hRead⟩
  · simp only [write,ite_true] at mem ⊢
    refine ⟨loc,rg,code,?_,?_,?_,?_⟩
    · rw [mem,load_store_other _ _ _ _ _ _ sep.countHint];exact cnt
    · intro j jb
      have bound : j<n := by simpa [Array.set!_eq_setIfInBounds,ps] using jb
      rw [mem,load_store_other _ _ _ _ _ _ (sep.ptnHint j bound)];exact part j jb
    · intro j jb
      change Mem.loadInt t.data.dmem (wordAddress s.regs.r13 j) 8 = _
      rw [mem,load_store_other _ _ _ _ _ _ (sep.rowHint j jb)];exact act j jb
    · rw [mem];exact load_store_same _ _ _ _ (by decide) (by omega) (by omega)


/-- At the split call's native continuation, eax is the first non-neighbour
    position. The block implements all of trivialSplit, including empty
    halves, the active-cell rule, equal-length ties and ordered hint updates. -/
theorem trivialSplit_correct (s : MachineData) (st : RefineSt n) (level lo hi cut : Nat) (ptr : BitVec 64)
    (fit : n<2^31) (bounds : lo≤hi ∧ hi<n) (cutBound : cut≤hi+1)
    (ps : st.ptn.size=n) (lev : level<2^31) (cf : st.numcells+1<2^31) (codeFit : st.longcode<2^32)
    (ix : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 cut)
    (h : CellData s st level lo hi ptr) (separate : lo<cut → cut≤hi → Separate s st lo hi cut ptr) :
    let next := trivialSplit level lo hi (cut : Int) ((cut : Int)-1) st
    NontrivialAt 151 s fun t => Result s ptr n next t ∧
      t.data.dmem = if lo<cut ∧ cut≤hi then
        updateMem (countedMem s level cut st.numcells ptr) s.regs.r13 (frameSlot s (-72)) st.active lo hi cut
        else s.dmem := by
  dsimp only
  apply eventually_trans _ _ _ _ (guard151 s cut lo (by omega) (by omega) ix h.first)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  by_cases lb : cut≤lo
  · simp only [lb,ite_true] at loc
    apply Eventually.done
    rw [trivial_no_split st level lo hi cut (.inl lb),ite_eq_right (by omega)]
    exact ⟨from_original h _ loc br bm,bm⟩
  · simp only [lb,ite_false] at loc
    subst pc
    apply eventually_trans _ _ _ _ (guard153 b cut hi (by omega) (by omega) (by rw [br];exact ix)
      (by unfold frameSlot;rw [bm,br];exact h.last))
    rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
    dsimp only at loc cr cm
    rw [br] at cr
    rw [bm] at cm
    by_cases hb : hi<cut
    · simp only [hb,ite_true] at loc
      apply Eventually.done
      rw [trivial_no_split st level lo hi cut (.inr hb),ite_eq_right (by omega)]
      exact ⟨from_original h _ loc cr cm,cm⟩
    · simp only [hb,ite_false] at loc
      subst pc
      have frame (off : Int) : frameSlot c off = frameSlot s off := by unfold frameSlot;rw [cr]
      have bnd : boundaryAddress c cut = boundaryAddress s cut := by unfold boundaryAddress;rw [cr]
      have hc : CellData c st level lo hi ptr := by
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · rw [cm];exact h.cells
        · rw [cm,frame];exact h.countPtr
        · rw [cm,frame];exact h.first
        · rw [cm,frame];exact h.last
        · rw [cm,frame];exact h.lev
        · rw [cm,frame];exact h.hint
        · rw [cr];exact h.code
        · rw [cm,cr];exact h.ptn
        · rw [cm,cr];exact h.active
      have sc : Separate c st lo hi cut ptr := by
        have sf := separate (by omega) (by omega)
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · rw [bnd];exact sf.ptrPtn
        · intro off w belong;rw [frame,bnd];exact sf.framePtn off w belong
        · intro off belong;rw [frame];exact sf.frameCount off belong
        · intro j jb;rw [cr,bnd];exact sf.rowPtn j jb
        · rw [cr];exact sf.rowCount
        · rw [cr,bnd];exact sf.ptnDistinct
        · rw [cr];exact sf.ptnCount
        · rw [cr];exact sf.ptnActive
        · rw [cr,frame];exact sf.ptnHint
        · rw [cr];exact sf.countActive
        · rw [frame];exact sf.countHint
        · rw [cr,frame];exact sf.rowHint
        · intro i hi k hk;rw [frame,cr];exact sf.frameRow i hi k hk
      apply eventually_weaken _ _ _ _ _ (modify_cell c st level lo hi cut ptr fit (by omega) (by omega) bounds.2 ps lev cf codeFit
        (by rw [cr];exact ix) hc sc)
      rintro t ⟨pc,reg,code,mem⟩
      have eq : countedMem c level cut st.numcells ptr = countedMem s level cut st.numcells ptr := by
        unfold countedMem boundaryMem;rw [bnd,cm]
      rw [eq,frame,cr] at mem
      exact ⟨changed s st level lo hi cut ptr fit (by omega) (by omega) bounds.2 ps lev cf h
        (separate (by omega) (by omega)) t pc (by rwa [cr] at reg) code mem,by rw [ite_eq_left (by omega)];exact mem⟩


/-- Addresses read by the caller across the splitting subroutine. -/
def ReadByPolicy (s : MachineData) (n : Nat) (ptr addr : BitVec 64) (w : Nat) : Prop :=
  (addr=ptr ∧ w=4) ∨
  (∃ k, (k,w) ∈ [((-56 : Int),8),(-84,4),(-88,4),(-68,4),(-72,4)] ∧ addr=frameSlot s k) ∨
  (∃ j<n, addr=labelSlot s.regs.r12.toBitVec j ∧ w=4) ∨
  (∃ j<(n+63)/64, addr=wordAddress s.regs.r13 j ∧ w=8)

def splitCut (g : VSet n) (lab : Array Nat) (lo hi : Nat) :=
  (splitCellLoop g (hi-lo+2) lab (lo : Int) (hi : Int)).2.1.toNat

/-- The actual native CALL, its two-pointer label partition, and its caller's
    full policy implement trivialCell on an arbitrary nonsingleton target cell. -/
theorem trivialCell_correct (s : MachineData) (st : RefineSt n) (g : VSet n) (words : Nat → BitVec 64)
    (level lo hi : Nat) (ptr : BitVec 64) (fit : n<2^31) (bounds : lo<hi ∧ hi<n) (ps : st.ptn.size=n)
    (ls : st.lab.size=n) (lev : level<2^31) (cf : st.numcells+1<2^31) (codeFit : st.longcode<2^32)
    (args : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lo ∧ s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (image : SplitCallImage s st.lab g words) (h : CellData s st level lo hi ptr)
    (away : ∀ addr w, ReadByPolicy s n ptr addr w →
      OutsideLabels s.regs.rsi.toBitVec st.lab.size addr w ∧ ByteDisjoint addr w (s.regs.rsp.toBitVec-8#64) 8)
    (sep : ∀ cut, lo<cut → cut≤hi → Separate s st lo hi cut ptr)
    (labCount : ∀ j<n, ByteDisjoint (labelSlot s.regs.rsi.toBitVec j) 4 ptr 4)
    (labPtn : ∀ j<n, ∀ k<n, ByteDisjoint (labelSlot s.regs.rsi.toBitVec j) 4 (labelSlot s.regs.r12.toBitVec k) 4)
    (labActive : ∀ j<n, ∀ k∈[lo,hi,splitCut g st.lab lo hi], ByteDisjoint (labelSlot s.regs.rsi.toBitVec j) 4 (wordAddress s.regs.r13 (k/64)) 8)
    (labHint : ∀ j<n, ByteDisjoint (labelSlot s.regs.rsi.toBitVec j) 4 (frameSlot s (-72)) 4) :
    let next := trivialCell level g lo hi st
    NontrivialAt 150 s fun t => t.pc = nontrivialExe.addrOf 345 ∧ t.data.regs.rsp = s.regs.rsp ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12=s.regs.r12 ∧
      t.data.regs.r13=s.regs.r13 ∧ t.data.regs.r15=s.regs.r15 ∧ t.data.regs.r14=.ofNat next.longcode ∧
      LabelsAt t.data.dmem s.regs.r12.toBitVec next.ptn ∧ DenseRowAt t.data.dmem s.regs.r13 ((n+63)/64) next.active ∧
      Mem.loadInt t.data.dmem ptr 4 = some (next.numcells : Int) ∧
      Mem.loadInt t.data.dmem (frameSlot s (-72)) 4 = some (next.hint : Int) ∧ LabelsAt t.data.dmem s.regs.rsi.toBitVec next.lab := by
  dsimp only
  let run := splitCellLoop g (hi-lo+2) st.lab (lo : Int) (hi : Int)
  let cut := run.2.1.toNat
  let sorted := {st with lab := run.1}
  have spec := splitCellLoop_spec (gRow := g) (hi+1-lo) (hi-lo+2) st.lab (lo : Int) (hi : Int)
    (by omega) (by omega) (by omega) (by omega)
  have a : run.2.1 = (lo : Int) + ((segN st.lab lo (hi+1-lo)).countP (g.mem ·) : Int) := spec.1
  have b : run.2.2 = (lo : Int) + ((segN st.lab lo (hi+1-lo)).countP (g.mem ·) : Int) - 1 := spec.2.1
  have count := List.countP_le_length (p := (g.mem ·)) (l := segN st.lab lo (hi+1-lo))
  rw [segN_length] at count
  have cutA : run.2.1 = (cut : Int) := by dsimp [cut];omega
  have cutB : run.2.2 = (cut : Int)-1 := by omega
  have cutBound : cut ≤ hi+1 := by omega
  have ref : trivialCell level g lo hi st = trivialSplit level lo hi (cut : Int) ((cut : Int)-1) sorted := by
    rw [trivialCell,ite_eq_right (by simp [show lo≠hi by omega])]
    change trivialSplit level lo hi run.2.1 run.2.2 sorted = _
    rw [cutA,cutB]
  have labs : (trivialCell level g lo hi st).lab = run.1 := by
    rw [ref,trivialSplit_lab]
  apply eventually_trans _ _ _ _ (linked_refine_split_call_correct s st.lab g words lo hi (hi-lo+2) image
    (by omega) (by omega) ⟨by omega,by omega⟩ args.1 args.2 (by omega))
  rintro ⟨d,pc⟩ ⟨loc,sp,saved,res,lab,memory⟩
  change pc = nontrivialExe.addrOf 151 at loc
  subst pc
  obtain ⟨rBx,rBp,r12,r13,r14,r15⟩ := saved
  dsimp only at rBx rBp r12 r13 r14 r15 lab sp
  change d.regs.rax.toNat = cut at res
  have same (addr : BitVec 64) (w : Nat) (rp : ReadByPolicy s n ptr addr w) :
      Mem.loadInt d.dmem addr w = Mem.loadInt s.dmem addr w := by
    obtain ⟨outside,stack⟩ := away addr w rp
    exact memory addr w outside stack
  have slots (k : Int) : frameSlot d k = frameSlot s k := by unfold frameSlot;rw [rBp]
  have boundary : boundaryAddress d cut = boundaryAddress s cut := by unfold boundaryAddress;rw [r12]
  have field (k : Int) (w : Nat) (hk : (k,w) ∈ [((-56 : Int),8),(-84,4),(-88,4),(-68,4),(-72,4)]) :
      Mem.loadInt d.dmem (frameSlot d k) w = Mem.loadInt s.dmem (frameSlot s k) w := by
    rw [slots];exact same _ _ (.inr (.inl ⟨k,hk,rfl⟩))
  have hdr : CellData d sorted level lo hi ptr := by
    refine ⟨(same _ _ (.inl ⟨rfl,rfl⟩)).trans h.cells,(field _ _ (by decide)).trans h.countPtr,
      (field _ _ (by decide)).trans h.first,(field _ _ (by decide)).trans h.last,(field _ _ (by decide)).trans h.lev,
      (field _ _ (by decide)).trans h.hint,r14.trans h.code,?_,?_⟩
    · intro j jb
      have bound : j<n := by change j<st.ptn.size at jb;omega
      rw [r12,same _ _ (.inr (.inr (.inl ⟨j,bound,rfl,rfl⟩)))]
      exact h.ptn j jb
    · intro j jb
      change Mem.loadInt d.dmem (wordAddress d.regs.r13 j) 8 = _
      rw [r13,same _ _ (.inr (.inr (.inr ⟨j,jb,rfl,rfl⟩)))]
      exact h.active j jb
  have sepD (loC : lo<cut) (cHi : cut≤hi) : Separate d sorted lo hi cut ptr := by
    have sf := sep cut loC cHi
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [boundary];exact sf.ptrPtn
    · intro off w belong;rw [slots,boundary];exact sf.framePtn off w belong
    · intro off belong;rw [slots];exact sf.frameCount off belong
    · intro j jb;rw [r13,boundary];exact sf.rowPtn j jb
    · rw [r13];exact sf.rowCount
    · rw [r12,boundary];exact sf.ptnDistinct
    · rw [r12];exact sf.ptnCount
    · rw [r12,r13];exact sf.ptnActive
    · rw [r12,slots];exact sf.ptnHint
    · rw [r13];exact sf.countActive
    · rw [slots];exact sf.countHint
    · rw [r13,slots];exact sf.rowHint
    · intro i hi k hk;rw [slots,r13];exact sf.frameRow i hi k hk
  apply eventually_weaken _ _ _ _ _ (trivialSplit_correct d sorted level lo hi cut ptr fit ⟨by omega,bounds.2⟩ cutBound ps lev cf codeFit (by rw [res])
    hdr sepD)
  rintro t ⟨result,mem⟩
  obtain ⟨pc,regs,code,cells,ptn,act,hint⟩ := result
  rw [ref]
  refine ⟨pc,?_,?_,?_,?_,?_,?_,code,by rwa [r12] at ptn,by rwa [r13] at act,cells,by rwa [slots] at hint,?_⟩
  · have h := congrArg Reg64s.rsp regs;exact h.trans sp
  · have h := congrArg Reg64s.rbx regs;exact h.trans rBx
  · have h := congrArg Reg64s.rbp regs;exact h.trans rBp
  · have h := congrArg Reg64s.r12 regs;exact h.trans r12
  · have h := congrArg Reg64s.r13 regs;exact h.trans r13
  · have h := congrArg Reg64s.r15 regs;exact h.trans r15
  rw [←ref,labs]
  intro j jb
  have boundsJ : j<n := by
    have eq : run.1.size=st.lab.size := spec.2.2.1
    omega
  by_cases changed : lo<cut ∧ cut≤hi
  · rw [ite_eq_left changed] at mem
    rw [mem]
    unfold updateMem
    let chosen := sideIndex sorted.active lo hi cut
    have choice : chosen ∈ [lo,hi,splitCut g st.lab lo hi] := by
      change (if rightSide _ lo hi cut then cut else lo) ∈ [lo,hi,cut]
      split <;> simp
    have erase := labActive j boundsJ chosen choice
    have dis : ByteDisjoint (labelSlot s.regs.rsi.toBitVec j) 4 (wordAddress d.regs.r13 (chosen/64)) 8 := by rwa [r13]
    have hSlot : ByteDisjoint (labelSlot s.regs.rsi.toBitVec j) 4 (frameSlot d (-72)) 4 := by rw [slots];exact labHint j boundsJ
    have pSlot : ByteDisjoint (labelSlot s.regs.rsi.toBitVec j) 4 (boundaryAddress d cut) 4 := by
      rw [boundary];exact labPtn j boundsJ (cut-1) (by omega)
    split
    · rw [load_store_other _ _ _ _ _ _ hSlot]
      unfold insertMem
      rw [load_store_other _ _ _ _ _ _ dis]
      unfold countedMem boundaryMem
      rw [load_store_other _ _ _ _ _ _ (labCount j boundsJ),load_store_other _ _ _ _ _ _ pSlot]
      exact lab j jb
    · unfold insertMem
      rw [load_store_other _ _ _ _ _ _ dis]
      unfold countedMem boundaryMem
      rw [load_store_other _ _ _ _ _ _ (labCount j boundsJ),load_store_other _ _ _ _ _ _ pSlot]
      exact lab j jb
  · rw [ite_eq_right changed] at mem
    rw [mem];exact lab j jb

end NautyVerified.Standalone.TrivialPolicy
