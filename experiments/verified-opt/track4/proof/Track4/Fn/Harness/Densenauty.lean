import Track4.Lib.NautyTop
import Track4.Lib.RomInv
import Track4.Fn.Isautom
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.DN
open Track4.Dense Track4.NautyState Track4.Fn

theorem sar6 {i : Nat} (hi : i < 2 ^ 31) :
    (BitVec.ofNat 32 i).sshiftRight 6 = BitVec.ofNat 32 (i / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem low32_64 (x : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp [x.isLt]

theorem sext_small {j : Nat} (hj : j < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 j) = BitVec.ofNat 64 j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp; omega

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem ofNat_u64 (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toInt_ofNat32 {x : Nat} (h : x < 2^31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

theorem sw32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem row_addr (g : BitVec 64) (M i j : Nat) (hj : j < 2 ^ 31) :
    cellAddr 8 g (M * i + j) = cellAddr 8 g (M * i) + BitVec.ofInt 64 ((j : Int) * ((8 : Nat) : Int)) := by
  rw [cellAddr, cellAddr, show ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

section Loop
attribute [local instance] chunk053_layout
-- use_load_rom

/-- What the loop's end keeps of the start state. -/
def Kept (s d : MachineData) : Prop :=
  d.dmem = s.dmem ∧ d.rom = s.rom ∧ d.df = s.df ∧ d.regs.rsp = s.regs.rsp ∧
  d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
  d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15 ∧
  d.regs.rcx = s.regs.rcx ∧ d.regs.r9 = s.regs.r9

set_option maxHeartbeats 4000000 in
theorem loopA1 (s : MachineData) {n : Nat}
    (g : BitVec 64) (gw : Nat → BitVec 64) (M i : Nat) (F : Mem 64 → Prop)
    (hmem : s.dmem =⋆ CellsAt 8 g (words gw) (M * n) ⋆ F)
    (hrom : s.rom = denseImage.romMem) (habs : Absent naugraphBit 512 s.dmem)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 g (M * i))
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * M))
    (hrax : s.regs.rax.toBitVec = bitAt (i % 64))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hnl : (gw (M * i + i / 64)).getMsbD (i % 64) = false) (hn : n < 2 ^ 31) (hin : i < n) (hnM : n ≤ 64 * M) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => (st.pc = chunk053.toExecutable.addrOf 44 ∧ i + 1 = n ∧ Kept s st.data) ∨
        (st.pc = chunk053.toExecutable.addrOf 35 ∧ i + 1 < n ∧ Kept s st.data ∧
          st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
          st.data.regs.r10.toBitVec = cellAddr 8 g (M * (i + 1)) ∧
          st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * M) ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 ((i + 1) % 64)))
      ⟨s, chunk053.toExecutable.addrOf 36⟩ := by
  have hi : i < 2 ^ 31 := by omega
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  have hr8n : s.regs.r8.toNat = i := by
    rw [← UInt64.toNat_toBitVec, hr8, BitVec.toNat_ofNat]; omega
  have hj : M * i + i / 64 < M * n := by
    have := Nat.mul_le_mul_left M (show i + 1 ≤ n by omega)
    rw [Nat.mul_succ] at this; omega
  obtain ⟨Fg, hg⟩ := CellsAt.load hmem hj
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hg ?_
    simp (config := { zetaDelta := true }) only [address_size, hr8n, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofNat_u64, sw32_64, sar6 hi, sext_small (show i / 64 < 2 ^ 31 by omega),
      toInt_ofNat64 (show i / 64 < 2 ^ 63 by omega), BitVec.ofInt_toInt, hr10,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    exact row_addr g M i (i / 64) (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i va _
  have hva : va = gw (M * i + i / 64) &&& bitAt (i % 64) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrax, BitVec.setWidth_eq, words,
      ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
    exact BitVec.and_comm _ _
  clear_value va; subst hva
  simp only [Iso.and_bitAt (Nat.mod_lt i (by omega)), hnl]
  simp only [Bool.not_false, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.IO.ite_True']
  sym =>
  kstep 4
  tactic =>
  rename_i v8 _ v10 _ vc stc
  have hv8 : v8 = BitVec.ofNat 32 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hr8, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hv10 : v10 = cellAddr 8 g (M * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hr10, hrdi, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [cellAddr, cellAddr, Nat.mul_succ, Nat.mul_add, BitVec.ofNat_add]
    ac_rfl
  have hz : stc.zf = decide (n = i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hv8, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, low32_64, cond_z32]
    simp only [BitVec.setWidth_eq, hrbx]
    by_cases h : n = i + 1
    · simp [h]
    · have : BitVec.ofNat 32 n ≠ BitVec.ofNat 32 (i + 1) := fun e => h (by
        have := congrArg BitVec.toNat e; simp at this; omega)
      simp [h, this]
  clear_value v8 v10 stc; subst hv8 hv10
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h : n = i + 1
  · simp only [h, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inl ⟨rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i va _
    have hva : va = BitVec.ofNat 32 ((i + 1) % 64) := by
      simp (config := { zetaDelta := true }) only [ofNat_u64, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, low32_64, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, sw32_64]
      rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    clear_value va; subst hva
    refine .done _ (Or.inr ⟨rfl, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ?_, rfl, hrdi, ?_⟩)
    · show BitVec.setWidth 64 (BitVec.ofNat 32 (i + 1)) = _
      apply BitVec.eq_of_toNat_eq; simp; omega
    · show BitVec.setWidth 64 (BitVec.ofNat 32 ((i + 1) % 64)) = _
      apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 4000000 in
theorem loopA2 (s : MachineData) {n : Nat}
    (g : BitVec 64) (gw : Nat → BitVec 64) (M i : Nat) (F : Mem 64 → Prop)
    (hmem : s.dmem =⋆ CellsAt 8 g (words gw) (M * n) ⋆ F)
    (hrom : s.rom = denseImage.romMem) (habs : Absent naugraphBit 512 s.dmem)
    (hr8 : s.regs.rdx.toBitVec = BitVec.ofNat 64 i)
    (hr10 : s.regs.r8.toBitVec = cellAddr 8 g (M * i))
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * M))
    (hrax : s.regs.rax.toBitVec = bitAt (i % 64))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hnl : (gw (M * i + i / 64)).getMsbD (i % 64) = false) (hn : n < 2 ^ 31) (hin : i < n) (hnM : n ≤ 64 * M) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => (st.pc = chunk053.toExecutable.addrOf 44 ∧ i + 1 = n ∧ Kept s st.data) ∨
        (st.pc = chunk053.toExecutable.addrOf 119 ∧ i + 1 < n ∧ Kept s st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 1) ∧
          st.data.regs.r8.toBitVec = cellAddr 8 g (M * (i + 1)) ∧
          st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * M) ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 ((i + 1) % 64)))
      ⟨s, chunk053.toExecutable.addrOf 120⟩ := by
  have hi : i < 2 ^ 31 := by omega
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  have hr8n : s.regs.rdx.toNat = i := by
    rw [← UInt64.toNat_toBitVec, hr8, BitVec.toNat_ofNat]; omega
  have hj : M * i + i / 64 < M * n := by
    have := Nat.mul_le_mul_left M (show i + 1 ≤ n by omega)
    rw [Nat.mul_succ] at this; omega
  obtain ⟨Fg, hg⟩ := CellsAt.load hmem hj
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hg ?_
    simp (config := { zetaDelta := true }) only [address_size, hr8n, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofNat_u64, sw32_64, sar6 hi, sext_small (show i / 64 < 2 ^ 31 by omega),
      toInt_ofNat64 (show i / 64 < 2 ^ 63 by omega), BitVec.ofInt_toInt, hr10,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    exact row_addr g M i (i / 64) (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i va _
  have hva : va = gw (M * i + i / 64) &&& bitAt (i % 64) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrax, BitVec.setWidth_eq, words,
      ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
    exact BitVec.and_comm _ _
  clear_value va; subst hva
  simp only [Iso.and_bitAt (Nat.mod_lt i (by omega)), hnl]
  simp only [Bool.not_false, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.IO.ite_True']
  sym =>
  kstep 4
  tactic =>
  rename_i v8 _ v10 _ vc stc
  have hv8 : v8 = BitVec.ofNat 32 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hr8, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hv10 : v10 = cellAddr 8 g (M * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hr10, hrdi, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [cellAddr, cellAddr, Nat.mul_succ, Nat.mul_add, BitVec.ofNat_add]
    ac_rfl
  have hz : stc.zf = decide (n = i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hv8, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, low32_64, cond_z32]
    simp only [BitVec.setWidth_eq, hrbx]
    by_cases h : n = i + 1
    · simp [h]
    · have : BitVec.ofNat 32 n ≠ BitVec.ofNat 32 (i + 1) := fun e => h (by
        have := congrArg BitVec.toNat e; simp at this; omega)
      simp [h, this]
  clear_value v8 v10 stc; subst hv8 hv10
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h : n = i + 1
  · simp only [h, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inl ⟨rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i va _
    have hva : va = BitVec.ofNat 32 ((i + 1) % 64) := by
      simp (config := { zetaDelta := true }) only [ofNat_u64, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, low32_64, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, sw32_64]
      rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    clear_value va; subst hva
    refine .done _ (Or.inr ⟨rfl, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ?_, rfl, hrdi, ?_⟩)
    · show BitVec.setWidth 64 (BitVec.ofNat 32 (i + 1)) = _
      apply BitVec.eq_of_toNat_eq; simp; omega
    · show BitVec.setWidth 64 (BitVec.ofNat 32 ((i + 1) % 64)) = _
      apply BitVec.eq_of_toNat_eq; simp; omega


end Loop

theorem bitsU_ofInt (j : Nat) : BitVec.ofInt 64 (bitsU j) = bitAt j := by
  rw [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bit_addr {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 bitTbl j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  bv_omega

section LoopRom
attribute [local instance] chunk053_layout
use_load_rom

/-- `mov bit(,%rax,8), %rax` at chunk index 35 (and 119): the `bit[]` load from `.rodata`. -/
theorem bitB1 (s : MachineData) (j : Nat) (hj : j < 64)
    (hrom : s.rom = denseImage.romMem) (habs : Absent naugraphBit 512 s.dmem)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = chunk053.toExecutable.addrOf 36 ∧ st.data = { s with
        regs := { s.regs with rax := ⟨bitAt j⟩ } })
      ⟨s, chunk053.toExecutable.addrOf 35⟩ := by
  have hbit : RomCells 8 bitTbl bitsU 64 s.rom := by rw [hrom]; exact dense_bitTbl
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrax, BitVec.setWidth_eq]
    rw [bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrax, BitVec.setWidth_eq]
    rw [bit_addr hj]
    exact hbit j hj
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [bitsU_ofInt]

/-- The same load at index 119. -/
theorem bitB2 (s : MachineData) (j : Nat) (hj : j < 64)
    (hrom : s.rom = denseImage.romMem) (habs : Absent naugraphBit 512 s.dmem)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = chunk053.toExecutable.addrOf 120 ∧ st.data = { s with
        regs := { s.regs with rax := ⟨bitAt j⟩ } })
      ⟨s, chunk053.toExecutable.addrOf 119⟩ := by
  have hbit : RomCells 8 bitTbl bitsU 64 s.rom := by rw [hrom]; exact dense_bitTbl
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrax, BitVec.setWidth_eq]
    rw [bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrax, BitVec.setWidth_eq]
    rw [bit_addr hj]
    exact hbit j hj
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [bitsU_ofInt]

end LoopRom

theorem Kept.trans {a b c : MachineData} (h1 : Kept a b) (h2 : Kept b c) : Kept a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := h2
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7,
    f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11, f12.trans e12⟩

theorem Kept.refl (a : MachineData) : Kept a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No vertex of `G` has a loop: bit `i` of row `i` is clear. -/
def NoLoops (n M : Nat) (gw : Nat → BitVec 64) : Prop :=
  ∀ i < n, (gw (M * i + i / 64)).getMsbD (i % 64) = false

section
attribute [local instance] chunk053_layout

/-- The loop of `densenauty`'s loop test for `m = 1`'s register use (`L40974a`): no loop is
found, and it leaves at `L409762`. -/
theorem loop1 (s0 : MachineData) {n : Nat} (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat)
    (F : Mem 64 → Prop) (hmem : s0.dmem =⋆ CellsAt 8 g (words gw) (M * n) ⋆ F)
    (hrom : s0.rom = denseImage.romMem) (habs : Absent naugraphBit 512 s0.dmem)
    (hrbx : s0.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hnl : NoLoops n M gw) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) :
    ∀ k i (s : MachineData), n - i = k → i < n → Kept s0 s →
      s.regs.r8.toBitVec = BitVec.ofNat 64 i →
      s.regs.r10.toBitVec = cellAddr 8 g (M * i) →
      s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * M) →
      s.regs.rax.toBitVec = bitAt (i % 64) →
      Eventually (step1 chunk053.toExecutable)
        (fun st => st.pc = chunk053.toExecutable.addrOf 44 ∧ Kept s0 st.data)
        ⟨s, chunk053.toExecutable.addrOf 36⟩ := by
  intro k
  induction k with
  | zero => intro i s hk hi; omega
  | succ k ih =>
    intro i s hk hi hks hr8 hr10 hrdi hrax
    have e1 := hks.1
    have e2 := hks.2.1
    have e5 := hks.2.2.2.2.1
    have hA := loopA1 s g gw M i F (by rw [e1]; exact hmem) (by rw [e2]; exact hrom)
      (by rw [e1]; exact habs) hr8 hr10 hrdi hrax (by rw [e5]; exact hrbx) (hnl i hi) hn hi hnM
    refine eventually_trans _ _ _ _ hA fun ⟨d, pc⟩ hd => ?_
    rcases hd with ⟨hpc, -, hkd⟩ | ⟨hpc, hlt, hkd, h8, h10, hdi, hax⟩
    · simp only at hpc hkd; subst hpc
      exact .done _ ⟨rfl, hks.trans hkd⟩
    · simp only at hpc hkd h8 h10 hdi hax; subst hpc
      have hkd' := hks.trans hkd
      refine eventually_trans _ _ _ _ (bitB1 d ((i + 1) % 64) (Nat.mod_lt _ (by omega))
        (by rw [hkd'.2.1]; exact hrom) (by rw [hkd'.1]; exact habs) hax) fun ⟨d', pc'⟩ hd' => ?_
      obtain ⟨hpc', hd'⟩ := hd'
      simp only at hpc' hd'; subst hpc' hd'
      exact ih (i + 1) _ (by omega) hlt (hkd'.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩) h8 h10 hdi rfl


/-- The loop of `densenauty`'s loop test for `m ≠ 1`'s register use (`L40987b`): no loop is
found, and it leaves at `L409762`. -/
theorem loop2 (s0 : MachineData) {n : Nat} (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat)
    (F : Mem 64 → Prop) (hmem : s0.dmem =⋆ CellsAt 8 g (words gw) (M * n) ⋆ F)
    (hrom : s0.rom = denseImage.romMem) (habs : Absent naugraphBit 512 s0.dmem)
    (hrbx : s0.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hnl : NoLoops n M gw) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M) :
    ∀ k i (s : MachineData), n - i = k → i < n → Kept s0 s →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 i →
      s.regs.r8.toBitVec = cellAddr 8 g (M * i) →
      s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * M) →
      s.regs.rax.toBitVec = bitAt (i % 64) →
      Eventually (step1 chunk053.toExecutable)
        (fun st => st.pc = chunk053.toExecutable.addrOf 44 ∧ Kept s0 st.data)
        ⟨s, chunk053.toExecutable.addrOf 120⟩ := by
  intro k
  induction k with
  | zero => intro i s hk hi; omega
  | succ k ih =>
    intro i s hk hi hks hr8 hr10 hrdi hrax
    have e1 := hks.1
    have e2 := hks.2.1
    have e5 := hks.2.2.2.2.1
    have hA := loopA2 s g gw M i F (by rw [e1]; exact hmem) (by rw [e2]; exact hrom)
      (by rw [e1]; exact habs) hr8 hr10 hrdi hrax (by rw [e5]; exact hrbx) (hnl i hi) hn hi hnM
    refine eventually_trans _ _ _ _ hA fun ⟨d, pc⟩ hd => ?_
    rcases hd with ⟨hpc, -, hkd⟩ | ⟨hpc, hlt, hkd, h8, h10, hdi, hax⟩
    · simp only at hpc hkd; subst hpc
      exact .done _ ⟨rfl, hks.trans hkd⟩
    · simp only at hpc hkd h8 h10 hdi hax; subst hpc
      have hkd' := hks.trans hkd
      refine eventually_trans _ _ _ _ (bitB2 d ((i + 1) % 64) (Nat.mod_lt _ (by omega))
        (by rw [hkd'.2.1]; exact hrom) (by rw [hkd'.1]; exact habs) hax) fun ⟨d', pc'⟩ hd' => ?_
      obtain ⟨hpc', hd'⟩ := hd'
      simp only at hpc' hd'; subst hpc' hd'
      exact ih (i + 1) _ (by omega) hlt (hkd'.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩) h8 h10 hdi rfl

end
end Track4.Fn.Harness.DN

namespace Track4.Fn.Harness.DN
open Track4.Dense Track4.NautyState Track4.Fn Track4.NautyTop
open Kraken.Stack (Owned)

/-! ## The frame -/

/-- `densenauty`'s three stack arguments above its return address at `r`: `m`, `n`, `h`. -/
def DArgs (r : BitVec 64) (M n : Nat) (pc : BitVec 64) : Mem 64 → Prop :=
  ArgInt (r + 8) M ⋆ (ArgInt (r + 16) n ⋆ ArgPtr (r + 24) pc)

/-- The fixed parameters: entry `rsp` `r`, the stack `K` `nauty()` needs, the return address,
`m`, `n`, `canong`, the graph. -/
structure Loc where
  r : BitVec 64
  K : Nat
  ra : Int64
  M : Nat
  n : Nat
  pc : BitVec 64
  g : BitVec 64
  gw : Nat → BitVec 64

/-- The 136-byte frame below `r`: `nauty()`'s first two stack arguments (`va`), the next four
(also `nauty_zalloc`'s return address and stack, `vz`), 4 free bytes, the `edx` spill `b`, and
ten 8-byte slots (`vc`: the `rcx`/`r9` spills, two free, the six saved registers). -/
def Fr (r : BitVec 64) (va vz vc : Nat → Int) (b : Int) : Mem 64 → Prop :=
  CellsAt 8 (r - 80) vc 10 ⋆ (cell 4 (r - 84) b ⋆ (CellsAt 8 (r - 120) vz 4 ⋆
    (CellsAt 8 (r - 136) va 2 ⋆ Owned 4 (r - 88))))

/-- Above and below the frame: the return address, `nauty()`'s stack and return address. -/
def Up (L : Loc) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 144) ⋆ (Owned 8 (L.r - 144) ⋆ X))

/-- What `densenauty` reads or writes besides the stack. -/
def Xs (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int) (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  DArgs L.r L.M L.n L.pc ⋆ (optR.At ov ⋆ (naugraphR.At nb ⋆ (CellsAt 8 L.g (words L.gw) (L.M * L.n) ⋆ Z)))

/-- The whole memory. -/
def Mm (L : Loc) (va vz vc : Nat → Int) (b : Int) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  Fr L.r va vz vc b ⋆ Up L (Xs L ov nb Z)

theorem reserve_split (r : BitVec 64) (K : Nat) (hK : K < 2 ^ 60) :
    Reserve (144 + K) r = Reserve K (r - 144) ⋆ (Owned 8 (r - 144) ⋆ (Owned 16 (r - 136) ⋆
      (Owned 32 (r - 120) ⋆ (Owned 4 (r - 88) ⋆ (Owned 4 (r - 84) ⋆ Owned 80 (r - 80)))))) := by
  rw [Reserve, Reserve, show 144 + K = K + (8 + (16 + (32 + (4 + (4 + 80))))) by omega,
    Owned.split K _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 16 _ _ (by omega),
    Owned.split 32 _ _ (by omega), Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega)]
  have e1 : r - BitVec.ofNat 64 (K + (8 + (16 + (32 + (4 + (4 + 80)))))) =
      r - 144 - BitVec.ofNat 64 K := by bv_omega
  rw [e1, show r - 144 - BitVec.ofNat 64 K + BitVec.ofNat 64 K = r - 144 by bv_omega,
    show r - 144 + 8#64 = r - 136 by bv_omega, show r - 136 + 16#64 = r - 120 by bv_omega,
    show r - 120 + 32#64 = r - 88 by bv_omega, show r - 88 + 4#64 = r - 84 by bv_omega,
    show r - 84 + 4#64 = r - 80 by bv_omega]

/-- The frame at entry, contents unknown. -/
theorem entry_mem {m : Mem 64} (L : Loc) {X : Mem 64 → Prop} (hK : L.K < 2 ^ 60)
    (h : m =⋆ RetCell L.ra L.r ⋆ (Reserve (144 + L.K) L.r ⋆ X)) :
    ∃ va vz vc b, m =⋆ Fr L.r va vz vc b ⋆ Up L X := by
  rw [reserve_split _ _ hK] at h
  have e : (RetCell L.ra L.r ⋆ ((Reserve L.K (L.r - 144) ⋆ (Owned 8 (L.r - 144) ⋆
      (Owned 16 (L.r - 136) ⋆ (Owned 32 (L.r - 120) ⋆ (Owned 4 (L.r - 88) ⋆
      (Owned 4 (L.r - 84) ⋆ Owned 80 (L.r - 80))))))) ⋆ X)) =
      (Owned (8 * 2) (L.r - 136) ⋆ (Owned (8 * 4) (L.r - 120) ⋆ (Owned 4 (L.r - 88) ⋆
        (Owned 4 (L.r - 84) ⋆ (Owned (8 * 10) (L.r - 80) ⋆ Up L X))))) := by
    unfold Up; ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨va, hva⟩ := CellsAt.of_owned 8 _ 2 m1 (by omega) h1
  obtain ⟨m3, m4, hu3, hd3, h3, h4⟩ := h2
  obtain ⟨vz, hvz⟩ := CellsAt.of_owned 8 _ 4 m3 (by omega) h3
  obtain ⟨m5, m6, hu5, hd5, h5, h6⟩ := h4
  obtain ⟨m7, m8, hu7, hd7, h7, h8⟩ := h6
  obtain ⟨b, hb⟩ := cell_of_owned h7
  obtain ⟨m9, m10, hu9, hd9, h9, h10⟩ := h8
  obtain ⟨vc, hvc⟩ := CellsAt.of_owned 8 _ 10 m9 (by omega) h9
  refine ⟨va, vz, vc, b, ?_⟩
  have hall : m =⋆ CellsAt 8 (L.r - 136) va 2 ⋆ (CellsAt 8 (L.r - 120) vz 4 ⋆ (Owned 4 (L.r - 88) ⋆
      (cell 4 (L.r - 84) b ⋆ (CellsAt 8 (L.r - 80) vc 10 ⋆ Up L X)))) :=
    ⟨m1, m2, hu, hd, hva, m3, m4, hu3, hd3, hvz, m5, m6, hu5, hd5, h5, m7, m8, hu7, hd7, hb,
      m9, m10, hu9, hd9, hvc, h10⟩
  have e2 : (CellsAt 8 (L.r - 136) va 2 ⋆ (CellsAt 8 (L.r - 120) vz 4 ⋆ (Owned 4 (L.r - 88) ⋆
      (cell 4 (L.r - 84) b ⋆ (CellsAt 8 (L.r - 80) vc 10 ⋆ Up L X))))) =
      Fr L.r va vz vc b ⋆ Up L X := by unfold Fr; ac_rfl
  rw [e2] at hall; exact hall

/-- The saved registers in the frame's slots `vc 4 .. vc 9`. -/
def SavedVc (t : MachineData) (vc : Nat → Int) : Prop :=
  vc 4 = t.regs.rbx.toBitVec.toInt ∧ vc 5 = t.regs.rbp.toBitVec.toInt ∧
  vc 6 = t.regs.r12.toBitVec.toInt ∧ vc 7 = t.regs.r13.toBitVec.toInt ∧
  vc 8 = t.regs.r14.toBitVec.toInt ∧ vc 9 = t.regs.r15.toBitVec.toInt

theorem vc_load {m : Mem 64} {r : BitVec 64} {va vz vc : Nat → Int} {b : Int} {W : Mem 64 → Prop}
    (h : m =⋆ Fr r va vz vc b ⋆ W) {i : Nat} (hi : i < 10) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vc i)).At (cellAddr 8 (r - 80) i)) ⋆ F := by
  unfold Fr at h
  rw [sep_assoc] at h
  exact CellsAt.load h hi

theorem vc_store {m : Mem 64} {r : BitVec 64} {va vz vc : Nat → Int} {b : Int} {W : Mem 64 → Prop}
    (h : m =⋆ Fr r va vz vc b ⋆ W) {i : Nat} (hi : i < 10) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 80) i) (v : Int) :
    m.storeInt a 8 v =⋆ Fr r va vz (upd vc i v) b ⋆ W := by
  subst ha
  unfold Fr at h ⊢
  rw [sep_assoc] at h ⊢
  exact CellsAt.store h hi v

/-! ### Stores into the frame `Mm` -/

theorem mm_vc_store {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z) {i : Nat}
    (hi : i < 10) {a : BitVec 64} (ha : a = cellAddr 8 (L.r - 80) i) (v : Int) :
    m.storeInt a 8 v =⋆ Mm L va vz (upd vc i v) b ov nb Z :=
  vc_store h hi ha v

theorem mm_b_store {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z)
    {a : BitVec 64} (ha : a = L.r - 84) (v : Int) :
    m.storeInt a 4 v =⋆ Mm L va vz vc v ov nb Z := by
  subst ha
  have e : ∀ b, Mm L va vz vc b ov nb Z = cell 4 (L.r - 84) b ⋆ (CellsAt 8 (L.r - 80) vc 10 ⋆
      (CellsAt 8 (L.r - 120) vz 4 ⋆ (CellsAt 8 (L.r - 136) va 2 ⋆ (Owned 4 (L.r - 88) ⋆
        Up L (Xs L ov nb Z))))) := by
    intro b; unfold Mm Fr; ac_rfl
  rw [e] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v

theorem mm_vz_store {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z) {i : Nat}
    (hi : i < 4) {a : BitVec 64} (ha : a = cellAddr 8 (L.r - 120) i) (v : Int) :
    m.storeInt a 8 v =⋆ Mm L va (upd vz i v) vc b ov nb Z := by
  subst ha
  have e : ∀ vz, Mm L va vz vc b ov nb Z = CellsAt 8 (L.r - 120) vz 4 ⋆ (CellsAt 8 (L.r - 80) vc 10 ⋆
      (cell 4 (L.r - 84) b ⋆ (CellsAt 8 (L.r - 136) va 2 ⋆ (Owned 4 (L.r - 88) ⋆
        Up L (Xs L ov nb Z))))) := by
    intro vz; unfold Mm Fr; ac_rfl
  rw [e] at h ⊢
  exact CellsAt.store h hi v

theorem mm_va_store {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z) {i : Nat}
    (hi : i < 2) {a : BitVec 64} (ha : a = cellAddr 8 (L.r - 136) i) (v : Int) :
    m.storeInt a 8 v =⋆ Mm L (upd va i v) vz vc b ov nb Z := by
  subst ha
  have e : ∀ va, Mm L va vz vc b ov nb Z = CellsAt 8 (L.r - 136) va 2 ⋆ (CellsAt 8 (L.r - 80) vc 10 ⋆
      (cell 4 (L.r - 84) b ⋆ (CellsAt 8 (L.r - 120) vz 4 ⋆ (Owned 4 (L.r - 88) ⋆
        Up L (Xs L ov nb Z))))) := by
    intro va; unfold Mm Fr; ac_rfl
  rw [e] at h ⊢
  exact CellsAt.store h hi v

theorem mm_nb_store {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z)
    (f : NaugraphF) {a : BitVec 64} (ha : a = naugraphR.addr f) (v : Int) :
    m.storeInt a (naugraphR.width f) v =⋆ Mm L va vz vc b ov (setF nb f v) Z := by
  subst ha
  have e : ∀ nb, Mm L va vz vc b ov nb Z = naugraphR.At nb ⋆ (Fr L.r va vz vc b ⋆
      (RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 144) ⋆ (Owned 8 (L.r - 144) ⋆
        (DArgs L.r L.M L.n L.pc ⋆ (optR.At ov ⋆ (CellsAt 8 L.g (words L.gw) (L.M * L.n) ⋆ Z))))))) := by
    intro nb; unfold Mm Up Xs; ac_rfl
  rw [e] at h ⊢
  exact naugraphR.store h f v

theorem mm_nb_store' {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z)
    (f : NaugraphF) {a : BitVec 64} (ha : a = naugraphR.addr f) {k : Nat}
    (hk : naugraphR.width f = k) {v w : Int} (hv : v = w) :
    m.storeInt a k v =⋆ Mm L va vz vc b ov (setF nb f w) Z := by
  subst hk hv; exact mm_nb_store h f ha v

theorem mm_ov_store {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z)
    (f : OptF) {a : BitVec 64} (ha : a = optR.addr f) (v : Int) :
    m.storeInt a (optR.width f) v =⋆ Mm L va vz vc b (setF ov f v) nb Z := by
  subst ha
  have e : ∀ ov, Mm L va vz vc b ov nb Z = optR.At ov ⋆ (Fr L.r va vz vc b ⋆
      (RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 144) ⋆ (Owned 8 (L.r - 144) ⋆
        (DArgs L.r L.M L.n L.pc ⋆ (naugraphR.At nb ⋆ (CellsAt 8 L.g (words L.gw) (L.M * L.n) ⋆ Z))))))) := by
    intro ov; unfold Mm Up Xs; ac_rfl
  rw [e] at h ⊢
  exact optR.store h f v

/-- `Mm` but its slot at `r - 144` (where `densenauty` puts `nauty()`'s return address). -/
def MmC (L : Loc) (va vz vc : Nat → Int) (b : Int) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  Fr L.r va vz vc b ⋆ (RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 144) ⋆ Xs L ov nb Z))

theorem mm_owned144 {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Mm L va vz vc b ov nb Z) :
    m =⋆ Owned 8 (L.r - 144) ⋆ MmC L va vz vc b ov nb Z := by
  have e : Mm L va vz vc b ov nb Z = Owned 8 (L.r - 144) ⋆ MmC L va vz vc b ov nb Z := by
    unfold Mm MmC Up; ac_rfl
  rw [← e]; exact h

/-- `densenauty`'s own frame while `nauty()` runs: the saved registers, the `1000 m` spill,
the alignment word, the return address and the stack arguments. -/
def NFr (L : Loc) (vc : Nat → Int) (b : Int) : Mem 64 → Prop :=
  CellsAt 8 (L.r - 80) vc 10 ⋆ (cell 4 (L.r - 84) b ⋆ (Owned 4 (L.r - 88) ⋆
    (RetCell L.ra L.r ⋆ DArgs L.r L.M L.n L.pc)))

theorem cells2 (a : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 a vs 2 = cell 8 a (vs 0) ⋆ cell 8 (a + 8) (vs 1) := by
  show (emp ⋆ cell 8 (cellAddr 8 a 0) (vs 0)) ⋆ cell 8 (cellAddr 8 a 1) (vs 1) = _
  rw [emp_sep, show cellAddr 8 a 0 = a by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 1 = a + 8 by simp only [cellAddr]; bv_omega]

theorem cells4 (a : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 a vs 4 = cell 8 a (vs 0) ⋆ (cell 8 (a + 8) (vs 1) ⋆ (cell 8 (a + 16) (vs 2) ⋆
      cell 8 (a + 24) (vs 3))) := by
  show (((emp ⋆ cell 8 (cellAddr 8 a 0) (vs 0)) ⋆ cell 8 (cellAddr 8 a 1) (vs 1)) ⋆
    cell 8 (cellAddr 8 a 2) (vs 2)) ⋆ cell 8 (cellAddr 8 a 3) (vs 3) = _
  rw [emp_sep, show cellAddr 8 a 0 = a by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 1 = a + 8 by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 2 = a + 16 by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 3 = a + 24 by simp only [cellAddr]; bv_omega]
  simp only [sep_assoc]

/-- The six pushed slots are `nauty()`'s stack arguments. -/
theorem nargs_mem {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} {sb ws : BitVec 64} {v0 v1 v2 : BitVec 64}
    (h : m =⋆ MmC L va vz vc b ov nb Z) (h0 : va 0 = ptr sb) (h1 : va 1 = ptr ws)
    (hz0 : vz 0 = v0.toInt) (hv0 : v0.setWidth 32 = BitVec.ofInt 32 ((2 * wsPairs * L.M : Nat) : Int))
    (hz1 : vz 1 = v1.toInt) (hv1 : v1.setWidth 32 = BitVec.ofInt 32 (L.M : Int))
    (hz2 : vz 2 = v2.toInt) (hv2 : v2.setWidth 32 = BitVec.ofInt 32 (L.n : Int))
    (hz3 : vz 3 = ptr L.pc) :
    m =⋆ NautyArgs (L.r - 144) sb ws L.pc L.M L.n ⋆ (Reserve L.K (L.r - 144) ⋆
      (optR.At ov ⋆ (naugraphR.At nb ⋆ (CellsAt 8 L.g (words L.gw) (L.M * L.n) ⋆
        (Z ⋆ NFr L vc b))))) := by
  unfold MmC Fr Xs at h
  rw [cells2, cells4, h0, h1, hz0, hz1, hz2, hz3] at h
  have hA : ∀ m', (cell 8 (L.r - 136) (ptr sb) ⋆ (cell 8 (L.r - 136 + 8) (ptr ws) ⋆
      (cell 8 (L.r - 120) v0.toInt ⋆ (cell 8 (L.r - 120 + 8) v1.toInt ⋆
        (cell 8 (L.r - 120 + 16) v2.toInt ⋆ cell 8 (L.r - 120 + 24) (ptr L.pc)))))) m' →
      NautyArgs (L.r - 144) sb ws L.pc L.M L.n m' := by
    intro m' hm'
    unfold NautyArgs ArgPtr
    rw [show L.r - 144 + 8 = L.r - 136 by bv_omega, show L.r - 144 + 16 = L.r - 136 + 8 by bv_omega,
      show L.r - 144 + 24 = L.r - 120 by bv_omega, show L.r - 144 + 32 = L.r - 120 + 8 by bv_omega,
      show L.r - 144 + 40 = L.r - 120 + 16 by bv_omega, show L.r - 144 + 48 = L.r - 120 + 24 by bv_omega]
    refine sep_mono (fun _ h => h) (fun _ h => ?_) hm'
    refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => ⟨v0, hv0, h⟩) (fun _ h => ?_) h
    refine sep_mono (fun _ h => ⟨v1, hv1, h⟩) (fun _ h => ?_) h
    exact sep_mono (fun _ h => ⟨v2, hv2, h⟩) (fun _ h => h) h
  have e : (CellsAt 8 (L.r - 80) vc 10 ⋆ (cell 4 (L.r - 84) b ⋆
      ((cell 8 (L.r - 120) v0.toInt ⋆ (cell 8 (L.r - 120 + 8) v1.toInt ⋆
        (cell 8 (L.r - 120 + 16) v2.toInt ⋆ cell 8 (L.r - 120 + 24) (ptr L.pc)))) ⋆
      ((cell 8 (L.r - 136) (ptr sb) ⋆ cell 8 (L.r - 136 + 8) (ptr ws)) ⋆ Owned 4 (L.r - 88))))) ⋆
      (RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 144) ⋆ (DArgs L.r L.M L.n L.pc ⋆ (optR.At ov ⋆
        (naugraphR.At nb ⋆ (CellsAt 8 L.g (words L.gw) (L.M * L.n) ⋆ Z)))))) =
      (cell 8 (L.r - 136) (ptr sb) ⋆ (cell 8 (L.r - 136 + 8) (ptr ws) ⋆
        (cell 8 (L.r - 120) v0.toInt ⋆ (cell 8 (L.r - 120 + 8) v1.toInt ⋆
          (cell 8 (L.r - 120 + 16) v2.toInt ⋆ cell 8 (L.r - 120 + 24) (ptr L.pc)))))) ⋆
      (Reserve L.K (L.r - 144) ⋆ (optR.At ov ⋆ (naugraphR.At nb ⋆
        (CellsAt 8 L.g (words L.gw) (L.M * L.n) ⋆ (Z ⋆ NFr L vc b))))) := by
    unfold NFr; ac_rfl
  rw [e] at h
  exact sep_mono hA (fun _ h => h) h

theorem optR_store' {m : Mem 64} {ov : OptF → Int} {F : Mem 64 → Prop} (h : m =⋆ optR.At ov ⋆ F)
    (f : OptF) {a : BitVec 64} (ha : a = optR.addr f) {k : Nat} (hk : optR.width f = k)
    {v w : Int} (hv : v = w) : m.storeInt a k v =⋆ optR.At (setF ov f w) ⋆ F := by
  subst ha hk hv; exact optR.store h f v

/-! ### Giving the frame back -/

theorem cell_owned {k : Nat} {a : BitVec 64} {v : Int} {m : Mem 64} (h : cell k a v m) :
    Owned k a m := ⟨_, Int.toBytes_length _ _, h⟩

theorem argInt_owned {a : BitVec 64} {x : Int} {m : Mem 64} (h : ArgInt a x m) : Owned 8 a m := by
  obtain ⟨v, -, h⟩ := h; exact cell_owned h

theorem nautyArgs_owned {r sb ws pc : BitVec 64} {M n : Nat} {m : Mem 64}
    (h : NautyArgs (r - 144) sb ws pc M n m) : (Owned 16 (r - 136) ⋆ Owned 32 (r - 120)) m := by
  have e16 : Owned 16 (r - 136) = Owned 8 (r - 144 + 8) ⋆ Owned 8 (r - 144 + 16) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega),
      show r - 136 = r - 144 + 8 by bv_omega, show r - 144 + 8 + BitVec.ofNat 64 8 = r - 144 + 16 by bv_omega]
  have e32 : Owned 32 (r - 120) = Owned 8 (r - 144 + 24) ⋆ (Owned 8 (r - 144 + 32) ⋆
      (Owned 8 (r - 144 + 40) ⋆ Owned 8 (r - 144 + 48))) := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 8 _ (by omega),
      show r - 120 = r - 144 + 24 by bv_omega, show r - 144 + 24 + BitVec.ofNat 64 8 = r - 144 + 32 by bv_omega,
      show r - 144 + 32 + BitVec.ofNat 64 8 = r - 144 + 40 by bv_omega,
      show r - 144 + 40 + BitVec.ofNat 64 8 = r - 144 + 48 by bv_omega]
  rw [e16, e32, sep_assoc]
  unfold NautyArgs ArgPtr at h
  refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => argInt_owned h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => argInt_owned h) (fun _ h => ?_) h
  exact sep_mono (fun _ h => argInt_owned h) (fun _ h => cell_owned h) h

/-- `densenauty`'s frame, `nauty()`'s arguments and stack are `Owned` again at the `ret`. -/
theorem fin_mem {m : Mem 64} {L : Loc} {vc : Nat → Int} {b : Int} {sb ws : BitVec 64}
    {X : Mem 64 → Prop} (hK : L.K < 2 ^ 60)
    (h : m =⋆ RetCell L.ra L.r ⋆ (CellsAt 8 (L.r - 80) vc 10 ⋆ (cell 4 (L.r - 84) b ⋆
      (Owned 4 (L.r - 88) ⋆ (NautyArgs (L.r - 144) sb ws L.pc L.M L.n ⋆
        (Owned 8 (L.r - 144) ⋆ (Reserve L.K (L.r - 144) ⋆ X))))))) :
    m =⋆ Owned 8 L.r ⋆ (Reserve (144 + L.K) L.r ⋆ X) := by
  rw [reserve_split L.r L.K hK]
  have h2 : m =⋆ Owned 8 L.r ⋆ (Owned 80 (L.r - 80) ⋆ (Owned 4 (L.r - 84) ⋆ (Owned 4 (L.r - 88) ⋆
      ((Owned 16 (L.r - 136) ⋆ Owned 32 (L.r - 120)) ⋆ (Owned 8 (L.r - 144) ⋆
        (Reserve L.K (L.r - 144) ⋆ X)))))) := by
    refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => CellsAt.owned 8 _ vc 10 _ (by omega) h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    exact sep_mono (fun _ h => nautyArgs_owned h) (fun _ h => h) h
  have e : (Owned 8 L.r ⋆ (Owned 80 (L.r - 80) ⋆ (Owned 4 (L.r - 84) ⋆ (Owned 4 (L.r - 88) ⋆
      ((Owned 16 (L.r - 136) ⋆ Owned 32 (L.r - 120)) ⋆ (Owned 8 (L.r - 144) ⋆
        (Reserve L.K (L.r - 144) ⋆ X))))))) =
      Owned 8 L.r ⋆ ((Reserve L.K (L.r - 144) ⋆ (Owned 8 (L.r - 144) ⋆ (Owned 16 (L.r - 136) ⋆
        (Owned 32 (L.r - 120) ⋆ (Owned 4 (L.r - 88) ⋆ (Owned 4 (L.r - 84) ⋆
          Owned 80 (L.r - 80))))))) ⋆ X) := by ac_rfl
  rw [← e]; exact h2

/-! ### The frame around the `nauty_zalloc` call -/

/-- Everything of `Mm` but the four cells at `r - 120`, the workspace being `Q`'s. -/
def ZF (L : Loc) (va vc : Nat → Int) (b : Int) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Q : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (L.r - 80) vc 10 ⋆ (cell 4 (L.r - 84) b ⋆ (CellsAt 8 (L.r - 136) va 2 ⋆
    (Owned 4 (L.r - 88) ⋆ Up L (Xs L ov nb Q))))

theorem zpre_mem {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Q : Mem 64 → Prop} {ra : Int64}
    (h : m =⋆ Mm L va (upd vz 3 ra.toBitVec.toInt) vc b ov nb (Heap ⋆ Q)) :
    m =⋆ RetCell ra (L.r - 96) ⋆ (Reserve 24 (L.r - 96) ⋆ (Heap ⋆ ZF L va vc b ov nb Q)) := by
  have e1 : CellsAt 8 (L.r - 120) (upd vz 3 ra.toBitVec.toInt) 4 =
      CellsAt 8 (L.r - 120) vz 3 ⋆ cell 8 (L.r - 96) ra.toBitVec.toInt := by
    show CellsAt 8 _ (upd vz 3 ra.toBitVec.toInt) 3 ⋆
      cell 8 (cellAddr 8 (L.r - 120) 3) (upd vz 3 ra.toBitVec.toInt 3) = _
    rw [CellsAt.congr (ws := vz) (fun i hi => by simp [upd]; omega),
      show cellAddr 8 (L.r - 120) 3 = L.r - 96 by simp only [cellAddr]; bv_omega]
    simp [upd]
  unfold Mm Fr at h
  rw [e1] at h
  have e2 : (CellsAt 8 (L.r - 80) vc 10 ⋆ (cell 4 (L.r - 84) b ⋆
      ((CellsAt 8 (L.r - 120) vz 3 ⋆ cell 8 (L.r - 96) ra.toBitVec.toInt) ⋆
        (CellsAt 8 (L.r - 136) va 2 ⋆ (Owned 4 (L.r - 88)))))) ⋆ Up L (Xs L ov nb (Heap ⋆ Q)) =
      CellsAt 8 (L.r - 120) vz 3 ⋆ (cell 8 (L.r - 96) ra.toBitVec.toInt ⋆
        (Heap ⋆ ZF L va vc b ov nb Q)) := by
    unfold ZF Up Xs; ac_rfl
  rw [e2] at h
  have h3 := CellsAt.owned_sep (by omega) h
  have e3 : Reserve 24 (L.r - 96) = Owned (8 * 3) (L.r - 120) := by
    rw [Reserve, show L.r - 96 - BitVec.ofNat 64 24 = L.r - 120 by bv_omega]
  rw [e3, sep_comm_l]
  exact h3

theorem zpost_mem {m : Mem 64} {L : Loc} {va vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Q W : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (L.r - 96) ⋆ (Reserve 24 (L.r - 96) ⋆ (Heap ⋆ (W ⋆ ZF L va vc b ov nb Q)))) :
    ∃ vz, m =⋆ Mm L va vz vc b ov nb (Heap ⋆ (W ⋆ Q)) := by
  have e3 : Reserve 24 (L.r - 96) = Owned 24 (L.r - 120) := by
    rw [Reserve, show L.r - 96 - BitVec.ofNat 64 24 = L.r - 120 by bv_omega]
  have hs := Owned.split 24 8 (L.r - 120) (by omega)
  rw [show L.r - 120 + BitVec.ofNat 64 24 = L.r - 96 by bv_omega] at hs
  rw [e3, ← sep_assoc, sep_comm (Owned 8 _) (Owned 24 _), ← hs] at h
  have h4 : m =⋆ (fun m' => ∃ vz, CellsAt 8 (L.r - 120) vz 4 m') ⋆
      (Heap ⋆ (W ⋆ ZF L va vc b ov nb Q)) :=
    sep_mono (fun m' h' => CellsAt.of_owned 8 _ 4 m' (by omega) h') (fun _ h => h) h
  obtain ⟨vz, h5⟩ := Track4.IO.sep_ex.1 h4
  refine ⟨vz, ?_⟩
  have e : (CellsAt 8 (L.r - 120) vz 4 ⋆ (Heap ⋆ (W ⋆ ZF L va vc b ov nb Q))) =
      Mm L va vz vc b ov nb (Heap ⋆ (W ⋆ Q)) := by
    unfold Mm Fr ZF Up Xs; ac_rfl
  rw [← e]; exact h5
theorem dsp0 : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := by decide
theorem dsp4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := by decide
theorem dsp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem dsp16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide
theorem dsp96 : BitVec.ofInt 64 (Int64.toInt 96) = 96#64 := by decide
theorem dsp104 : BitVec.ofInt 64 (Int64.toInt 104) = 104#64 := by decide
theorem dsp112 : BitVec.ofInt 64 (Int64.toInt 112) = 112#64 := by decide

theorem ofInt0 : BitVec.ofInt 64 0 = 0#64 := rfl

/-- Normalise a stack address and close it. -/
syntax "saddr" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| saddr [$ts,*]) => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat_u64,
      ofInt0, BitVec.add_zero, dsp0, dsp4, dsp8, dsp16, dsp96, dsp104, dsp112, $ts,*]; bv_omega))

syntax "mfocus" term : tactic
macro_rules
  | `(tactic| mfocus $h) =>
    `(tactic| (have h' := $h; unfold Mm Fr Up Xs DArgs at h'; refine ⟨?F, ?h⟩; case h => ecancel))

theorem argN_focus {m : Mem 64} {L : Loc} {va vz vc : Nat → Int} {b : Int} {ov : OptF → Int}
    {nb : NaugraphF → Int} {Z : Mem 64 → Prop} (h : m =⋆ Fr L.r va vz vc b ⋆ Up L (Xs L ov nb Z)) :
    ∃ F, m =⋆ ArgInt (L.r + 16) L.n ⋆ F := by
  unfold Fr Up Xs DArgs at h
  refine ⟨?F, ?h⟩
  case h => ecancel

/-- The frame is set up: `rsp = r - 88`, the memory, the saved registers in their slots. -/
structure Base (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 88
  df : s.df = false
  rom : s.rom = t.rom
  mem : ∃ va vz vc b, SavedVc t vc ∧ s.dmem =⋆ Mm L va vz vc b ov nb Z

section Entry
attribute [local instance] chunk053_layout

set_option maxHeartbeats 4000000 in
theorem entry_seg1 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (pl pp po sb : BitVec 64)
    (hcall : SysV.Call (144 + L.K) (Xs L ov nb Z) L.ra t) (hr : t.regs.rsp.toBitVec = L.r)
    (hK : L.K < 2 ^ 60) (hov_disp : ov .dispatch = ptr dispA) (hov_dig : ov .digraph = 0)
    (hr8 : t.regs.r8.toBitVec = optA) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = chunk053.toExecutable.addrOf 10 ∧ Base t L ov nb Z st.data ∧
        st.data.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 L.n ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsi = t.regs.rsi ∧
        st.data.regs.rdx = t.regs.rdx ∧ st.data.regs.rcx = t.regs.rcx ∧
        st.data.regs.r8 = t.regs.r8 ∧ st.data.regs.r9 = t.regs.r9)
      ⟨t, chunk053.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  rw [hr] at hmem
  obtain ⟨va, vz, vc0, b, hm0⟩ := entry_mem L hK hmem
  obtain ⟨F9, hF9⟩ := vc_load hm0 (i := 9) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF9 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a9
  have ha9 : a9 = cellAddr 8 (L.r - 80) 9 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a9; subst ha9
  have hm1 := vc_store hm0 (i := 9) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  obtain ⟨F8, hF8⟩ := vc_load hm1 (i := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF8 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a8
  have ha8 : a8 = cellAddr 8 (L.r - 80) 8 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a8; subst ha8
  have hm2 := vc_store hm1 (i := 8) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  obtain ⟨F7, hF7⟩ := vc_load hm2 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a7
  have ha7 : a7 = cellAddr 8 (L.r - 80) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a7; subst ha7
  have hm3 := vc_store hm2 (i := 7) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  obtain ⟨F6, hF6⟩ := vc_load hm3 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (L.r - 80) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a6; subst ha6
  have hm4 := vc_store hm3 (i := 6) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  obtain ⟨F5, hF5⟩ := vc_load hm4 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (L.r - 80) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a5; subst ha5
  have hm5 := vc_store hm4 (i := 5) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  obtain ⟨F4, hF4⟩ := vc_load hm5 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (L.r - 80) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a4; subst ha4
  have hm6 := vc_store hm5 (i := 4) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  have hmA : dm6 =⋆ Mm L va vz (upd (upd (upd (upd (upd (upd vc0 9 t.regs.r15.toBitVec.toInt) 8
      t.regs.r14.toBitVec.toInt) 7 t.regs.r13.toBitVec.toInt) 6 t.regs.r12.toBitVec.toInt) 5
      t.regs.rbp.toBitVec.toInt) 4 t.regs.rbx.toBitVec.toInt) b ov nb Z := hm6
  have hsav : SavedVc t (upd (upd (upd (upd (upd (upd vc0 9 t.regs.r15.toBitVec.toInt) 8
      t.regs.r14.toBitVec.toInt) 7 t.regs.r13.toBitVec.toInt) 6 t.regs.r12.toBitVec.toInt) 5
      t.regs.rbp.toBitVec.toInt) 4 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedVc, upd]
  generalize upd (upd (upd (upd (upd (upd vc0 9 t.regs.r15.toBitVec.toInt) 8
      t.regs.r14.toBitVec.toInt) 7 t.regs.r13.toBitVec.toInt) 6 t.regs.r12.toBitVec.toInt) 5
      t.regs.rbp.toBitVec.toInt) 4 t.regs.rbx.toBitVec.toInt = vc at hsav hmA
  clear hm0 hm1 hm2 hm3 hm4 hm5 hm6 hF4 hF5 hF6 hF7 hF8 hF9
  obtain ⟨Fn, hFn⟩ : ∃ F, dm6 =⋆ ArgInt (L.r + 16) L.n ⋆ F := by mfocus hmA
  obtain ⟨bsn, Fn', hbsn, hvn, hn'⟩ := StackInt.load hFn
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hn' (by saddr [hr])
  case h_len => exact hbsn
  kstep 0
  tactic =>
  rename_i vsp _
  have hvsp : vsp = L.r - 88 := by saddr [hr]
  clear_value vsp; subst hvsp
  obtain ⟨Fo, hFo⟩ : ∃ F, dm6 =⋆ optR.At ov ⋆ F := by mfocus hmA
  have hdsp := optR.load hFo .dispatch
  rw [hov_disp] at hdsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hdsp (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hr8, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero]
      rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i stc
  have hz : stc.zf = true := by
    simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]
    decide
  clear_value stc
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ⟨rfl, hdf, rfl, ⟨va, vz, vc, b, hsav, hmA⟩⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bsn))).setWidth 32 = _
  rw [sw32_64, hvn]; rfl

/-- What the loop test and the allocation keep: the frame, `n`, `digraph = 0` in `ebp`, the
arguments in their callee-saved homes. -/
structure Mid (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) : Prop where
  base : Base t L ov nb Z s
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 L.n
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12 = t.regs.r8
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx
  rcx : s.regs.rcx = t.regs.rcx
  r9 : s.regs.r9 = t.regs.r9

theorem dig0 : BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (0 : Int)))) = 0#64 := by
  decide

set_option maxHeartbeats 4000000 in
/-- `mov 0x4(%r8), %ebp` (`digraph = 0`), the argument moves, `test %ebp; jne` (not taken),
`test %ebx; jle` (not taken, `n > 0`). -/
theorem entry_seg2 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) (hb : Base t L ov nb Z s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 L.n)
    (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi) (hdx : s.regs.rdx = t.regs.rdx)
    (hcx : s.regs.rcx = t.regs.rcx) (h8 : s.regs.r8 = t.regs.r8) (h9 : s.regs.r9 = t.regs.r9)
    (hr8 : t.regs.r8.toBitVec = optA) (hov_dig : ov .digraph = 0) (hn0 : 0 < L.n) (hn : L.n < 2 ^ 31) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = chunk053.toExecutable.addrOf 19 ∧ Mid t L ov nb Z st.data)
      ⟨s, chunk053.toExecutable.addrOf 10⟩ := by
  obtain ⟨va, vz, vc, b, hsav, hmA⟩ := hb.mem
  obtain ⟨Fo, hFo⟩ : ∃ F, s.dmem =⋆ optR.At ov ⋆ F := by mfocus hmA
  have hdg := optR.load hFo .digraph
  rw [hov_dig] at hdg
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hdg (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, h8, hr8, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp4]
      rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [show optR.width OptF.digraph = 4 from rfl, dig0]
  sym =>
  kstep 6
  tactic =>
  rename_i vt _
  have hvt : vt = 0#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero]
  clear_value vt; subst hvt
  simp only [show (!(0#32 == BitVec.zero 32)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vt2 _
  have hvt2 : vt2 = BitVec.ofNat 32 L.n := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, BitVec.and_self, hrbx]
  clear_value vt2; subst hvt2
  have hz : (BitVec.ofNat 32 L.n == BitVec.zero 32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 L.n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.IO.ite_False']
  sym =>
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, ⟨hb.rsp, hb.df, hb.rom, hb.mem⟩, hrbx, rfl, by rw [← h8], by rw [← hdi],
    by rw [← hsi], by rw [← hdx], hcx, h9⟩

theorem Mid.kept {t : MachineData} {L : Loc} {ov : OptF → Int} {nb : NaugraphF → Int}
    {Z : Mem 64 → Prop} {s d : MachineData} (h : Mid t L ov nb Z s) (hk : Kept s d) :
    Mid t L ov nb Z d := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hk
  obtain ⟨⟨b1, b2, b3, b4⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨⟨by rw [e4]; exact b1, by rw [e3]; exact b2, by rw [e2]; exact b3, by rw [e1]; exact b4⟩,
    by rw [e5]; exact h1, by rw [e6]; exact h2, by rw [e7]; exact h3, by rw [e8]; exact h4,
    by rw [e9]; exact h5, by rw [e10]; exact h6, by rw [e11]; exact h7, by rw [e12]; exact h8⟩

theorem bitAt0 : (-9223372036854775808 : Int64).toBitVec = bitAt (0 % 64) := by decide

set_option maxHeartbeats 4000000 in
/-- The loop set-up: `m` from the stack, row stride `8 m`, `bit[0]`; `m = 1` enters `L40974a`,
otherwise `L40987b`. -/
theorem entry_seg3 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) (hm : Mid t L ov nb Z s)
    (hg : t.regs.rdi.toBitVec = L.g) (hM0 : 0 < L.M) (hM : L.M < 2 ^ 31) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => Mid t L ov nb Z st.data ∧ st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * L.M) ∧
        st.data.regs.rax.toBitVec = bitAt (0 % 64) ∧
        ((st.pc = chunk053.toExecutable.addrOf 36 ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧
          st.data.regs.r10.toBitVec = cellAddr 8 L.g (L.M * 0)) ∨
         (st.pc = chunk053.toExecutable.addrOf 120 ∧ st.data.regs.rdx.toBitVec = BitVec.ofNat 64 0 ∧
          st.data.regs.r8.toBitVec = cellAddr 8 L.g (L.M * 0))))
      ⟨s, chunk053.toExecutable.addrOf 19⟩ := by
  obtain ⟨va, vz, vc, b, hsav, hmA⟩ := hm.base.mem
  have hrsp := hm.base.rsp
  obtain ⟨Fm, hFm⟩ : ∃ F, s.dmem =⋆ ArgInt (L.r + 8) L.M ⋆ F := by mfocus hmA
  obtain ⟨bsm, Fm', hbsm, hvm, hm'⟩ := StackInt.load hFm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm' (by saddr [hrsp])
  case h_len => exact hbsm
  kstep 0
  tactic =>
  have hvM : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes bsm)) = BitVec.ofNat 64 L.M := by
    rw [hvm, BitVec.ofInt_natCast]
    exact sext_small hM
  rw [hvM]
  sym =>
  kstep 4
  tactic =>
  rename_i vx _ cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true })
  clear_value cnt vx; subst hcnt hvx
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT]
  have hsh : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 L.M).toNat).toNat <<< 3 =
      BitVec.ofNat 64 (8 * L.M) := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show L.M < 2 ^ 64 by omega)]; omega
  rw [hsh]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm' (by saddr [hrsp])
  case h_len => exact hbsm
  kstep 0
  tactic =>
  rename_i stc
  have hz : stc.zf = decide (L.M = 1) := by
    simp (config := { zetaDelta := true }) only [hvm, BitVec.ofInt_natCast, cond_z32]
    by_cases h : L.M = 1
    · simp [h]
    · have : BitVec.ofNat 32 L.M ≠ BitVec.ofNat 32 1 := fun e => h (by
        have := congrArg BitVec.toNat e; simp at this; omega)
      simp [h]
      exact this
  clear_value stc
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h1 : L.M = 1
  · simp only [h1, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    have hr13 := hm.r13
    exact .done _ ⟨hm.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      (show (9223372036854775808#64 : BitVec 64) = bitAt 0 by decide), Or.inl ⟨rfl, rfl, by
        show s.regs.r13.toBitVec = _
        rw [hr13, hg, cellAddr]; simp⟩⟩
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 4
    tactic =>
    rename_i vx _
    have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
    clear_value vx; subst hvx
    sym =>
    kstep 1
    tactic =>
    have hr13 := hm.r13
    exact .done _ ⟨hm.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      (show (9223372036854775808#64 : BitVec 64) = bitAt 0 by decide), Or.inr ⟨rfl, rfl, by
        show s.regs.r13.toBitVec = _
        rw [hr13, hg, cellAddr]; simp⟩⟩

set_option maxRecDepth 100000 in
theorem rip47 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk053.toExecutable.addrOf 47).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 158751)) = naugraphR.addr .dnworkSz := by
  rw [Track4.IO.rip_addr]; decide

set_option maxRecDepth 100000 in
theorem rip58 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk053.toExecutable.addrOf 58).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 158705)) = naugraphR.addr .dnworkSz := by
  rw [Track4.IO.rip_addr]; decide

set_option maxRecDepth 100000 in
theorem rip63 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk053.toExecutable.addrOf 63).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 158689)) = naugraphR.addr .dnwork := by
  rw [Track4.IO.rip_addr]; decide

/-- At `nauty_zalloc(8000 m)`'s entry, inside `densenauty`. -/
structure ZPre (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 96
  df : s.df = false
  rom : s.rom = t.rom
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * (1000 * L.M))
  mem : ∃ va vz vc, SavedVc t vc ∧ vc 0 = t.regs.rcx.toBitVec.toInt ∧
    vc 1 = t.regs.r9.toBitVec.toInt ∧
    s.dmem =⋆ Mm L va (upd vz 3 (chunk053.toExecutable.addrOf 59).toBitVec.toInt) vc
      ((1000 * L.M : Nat) : Int) ov (setF nb .dnworkSz ((1000 * L.M : Nat) : Int)) Z
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 L.n
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12 = t.regs.r8
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

set_option maxHeartbeats 4000000 in
/-- `L409762`: `dnwork_sz = 0 < 1000 m`, so the workspace is allocated (`free` is not called):
`nauty_zalloc(8000 m)`, with `1000 m`, `orbits` and `stats` spilled. -/
theorem alloc_seg (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (s : MachineData) (hm : Mid t L ov nb Z s)
    (hnb : nb .dnworkSz = 0) (hM0 : 0 < L.M) (hM : L.M ≤ 1024) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = chunk053.toExecutable.addrOf 59 + -30596 ∧ ZPre t L ov nb Z st.data)
      ⟨s, chunk053.toExecutable.addrOf 44⟩ := by
  obtain ⟨va, vz, vc, b, hsav, hmA⟩ := hm.base.mem
  have hrsp := hm.base.rsp
  obtain ⟨Fm, hFm⟩ : ∃ F, s.dmem =⋆ ArgInt (L.r + 8) L.M ⋆ F := by mfocus hmA
  obtain ⟨bsm, Fm', hbsm, hvm, hm'⟩ := StackInt.load hFm
  obtain ⟨Fn, hFn⟩ : ∃ F, s.dmem =⋆ naugraphR.At nb ⋆ F := by mfocus hmA
  have hsz := naugraphR.load hFn .dnworkSz
  rw [hnb] at hsz
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hm' (by saddr [hrsp])
  case h_len => exact hbsm
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hsz (by simp (config := { zetaDelta := true }) only [address_size]; exact rip47.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vi _ _ _ _ _
  have hvi : vi = BitVec.ofNat 32 (1000 * L.M) := by
    simp (config := { zetaDelta := true }) only [hvm, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  clear_value vi; subst hvi
  simp only [show naugraphR.width NaugraphF.dnworkSz = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 2
  tactic =>
  rename_i vax stc
  have hvax : vax = BitVec.ofNat 64 (1000 * L.M) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw32_64, BitVec.sub_zero]
    exact sext_small (j := 1000 * L.M) (by omega)
  have hcf : stc.cf = false ∧ stc.zf = false := by
    simp (config := { zetaDelta := true }) only [hvax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw32_64, sext_small (j := 1000 * L.M) (by omega)]
    refine ⟨by simp [BitVec.unsigned], ?_⟩
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  clear_value vax stc; subst hvax
  sym =>
  kstep 1
  tactic =>
  simp only [hcf.1, hcf.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only
  clear_value vt; subst hvt
  simp only [show (!(0#64 == BitVec.zero 64)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hm0 : s.dmem =⋆ Mm L va vz vc b ov nb Z := hmA
  obtain ⟨F1, hF1⟩ := vc_load hm0 (i := 1) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ Mm L va vz (upd vc 1 s.regs.r9.toBitVec.toInt) b ov nb Z := by
    rw [← hA1]; exact mm_vc_store hm0 (i := 1) (by omega) (by saddr [hrsp]) _
  clear hA1
  obtain ⟨F0, hF0⟩ := vc_load hm1 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 : dm2 =⋆ Mm L va vz (upd (upd vc 1 s.regs.r9.toBitVec.toInt) 0 s.regs.rcx.toBitVec.toInt)
      b ov nb Z := by
    rw [← hA2]; exact mm_vc_store hm1 (i := 0) (by omega) (by saddr [hrsp]) _
  clear hA2
  obtain ⟨Fb, hFb⟩ : ∃ F, dm2 =⋆ cell 4 (L.r - 84) b ⋆ F := by mfocus hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFb (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have h1000 : ((1000 * L.M : Nat) : Int) < 2 ^ 31 := by omega
  have hm3 : dm3 =⋆ Mm L va vz (upd (upd vc 1 s.regs.r9.toBitVec.toInt) 0 s.regs.rcx.toBitVec.toInt)
      ((1000 * L.M : Nat) : Int) ov nb Z := by
    rw [← hA3]
    have hv : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
        (BitVec.ofNat 32 (1000 * L.M))).toNat).toNat).toInt = ((1000 * L.M : Nat) : Int) := by
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32_64]
      exact toInt_ofNat32 (by omega)
    rw [hv]; exact mm_b_store hm2 (by saddr [hrsp]) _
  clear hA3
  obtain ⟨Fn3, hFn3⟩ : ∃ F, dm3 =⋆ naugraphR.At nb ⋆ F := by mfocus hm3
  have hsz3 := naugraphR.load hFn3 .dnworkSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hsz3 (by simp (config := { zetaDelta := true }) only [address_size]; exact rip58.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 : dm4 =⋆ Mm L va vz (upd (upd vc 1 s.regs.r9.toBitVec.toInt) 0 s.regs.rcx.toBitVec.toInt)
      ((1000 * L.M : Nat) : Int) ov (setF nb .dnworkSz ((1000 * L.M : Nat) : Int)) Z := by
    rw [← hA4]
    refine mm_nb_store' hm3 .dnworkSz
      (by simp (config := { zetaDelta := true }) only [address_size]; exact rip58) rfl ?_
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32_64,
      sext_small (j := 1000 * L.M) (by omega)]
    exact Track4.toInt_ofNat64 (by omega)
  clear hA4
  obtain ⟨Fz, hFz⟩ : ∃ F, dm4 =⋆ CellsAt 8 (L.r - 120) vz 4 ⋆ F := by mfocus hm4
  obtain ⟨Fz3, hFz3⟩ := CellsAt.load hFz (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFz3 (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA5 : Mem.storeInt dm4 _ 8 _ = dm5
  rename_i ars
  have hars : ars = cellAddr 8 (L.r - 120) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value ars; subst hars
  have hm5 := hA5 ▸ mm_vz_store hm4 (i := 3) (by omega) rfl
    (chunk053.toExecutable.addrOf 59).toBitVec.toInt
  clear hA5
  refine .done _ ⟨rfl, ?_, hm.base.df, hm.base.rom, ?_, ⟨va, vz, _, ?_, ?_, ?_, hm5⟩,
    hm.rbx, hm.rbp, hm.r12, hm.r13, hm.r14, hm.r15⟩
  · show (cellAddr 8 (L.r - 120) 3) = _; simp only [cellAddr]; bv_omega
  · simp only [address_size, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32_64,
      sext_small (j := 1000 * L.M) (by omega)]
    rw [Track4.toInt_ofNat64 (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt]
    omega
  · obtain ⟨h4, h5, h6, h7, h8, h9⟩ := hsav
    exact ⟨h4, h5, h6, h7, h8, h9⟩
  · simp [upd, hm.rcx]
  · simp [upd, hm.r9]

/-- Back from `nauty_zalloc`: the block `p` of `8000 m` zero bytes is `Z`'s. -/
structure APost (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (p : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 88
  df : s.df = false
  rom : s.rom = t.rom
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 p
  p0 : 0 < p
  p47 : p + 8 * (1000 * L.M) ≤ 2 ^ 47
  mem : ∃ va vz vc, SavedVc t vc ∧ vc 0 = t.regs.rcx.toBitVec.toInt ∧
    vc 1 = t.regs.r9.toBitVec.toInt ∧
    s.dmem =⋆ Mm L va vz vc ((1000 * L.M : Nat) : Int) ov
      (setF nb .dnworkSz ((1000 * L.M : Nat) : Int)) Z
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 L.n
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12 = t.regs.r8
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

/-- At `nauty()`'s entry, called from `densenauty`. -/
structure NPre (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (p : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 144
  df : s.df = false
  rom : s.rom = t.rom
  rdi : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec
  rsi : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec
  rdx : s.regs.rdx.toBitVec = t.regs.rdx.toBitVec
  rcx : s.regs.rcx.toBitVec = 0
  r8 : s.regs.r8.toBitVec = t.regs.rcx.toBitVec
  r9 : s.regs.r9.toBitVec = t.regs.r8.toBitVec
  mem : ∃ vc, SavedVc t vc ∧
    s.dmem =⋆ RetCell (chunk053.toExecutable.addrOf 80) (L.r - 144) ⋆
      (NautyArgs (L.r - 144) t.regs.r9.toBitVec (BitVec.ofNat 64 p) L.pc L.M L.n ⋆
        (Reserve L.K (L.r - 144) ⋆ (optR.At ov ⋆
          (naugraphR.At (setF (setF nb .dnworkSz ((1000 * L.M : Nat) : Int)) .dnwork (p : Int)) ⋆
            (CellsAt 8 L.g (words L.gw) (L.M * L.n) ⋆ (Z ⋆ NFr L vc ((1000 * L.M : Nat) : Int)))))))
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 L.n
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12 = t.regs.r8
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

set_option maxHeartbeats 4000000 in
/-- `0x4097a7`..: `dnwork = p` (not `NULL`, so `alloc_error` is not called), then `nauty()`'s
arguments are pushed and it is called. -/
theorem call_seg (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NaugraphF → Int)
    (Z : Mem 64 → Prop) (p : Nat) (s : MachineData) (ha : APost t L ov nb Z p s)
    (hM : L.M ≤ 1024) (hsb : t.regs.r9.toBitVec.toNat < 2 ^ 63) (hpc : L.pc.toNat < 2 ^ 63) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = chunk053.toExecutable.addrOf 80 + -23110 ∧ NPre t L ov nb Z p st.data)
      ⟨s, chunk053.toExecutable.addrOf 59⟩ := by
  obtain ⟨va, vz, vc, hsav, hv0, hv1, hm0⟩ := ha.mem
  have hrsp := ha.rsp
  obtain ⟨Fb, hFb⟩ : ∃ F, s.dmem =⋆ cell 4 (L.r - 84) ((1000 * L.M : Nat) : Int) ⋆ F := by mfocus hm0
  obtain ⟨F0, hF0⟩ := vc_load hm0 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFb (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i vt _
  have hp64 : p < 2 ^ 64 := by have := ha.p47; omega
  have hzf : (vt == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [ha.rax]
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt hp64] at this; have := ha.p0; omega
  clear_value vt
  obtain ⟨Fn1, hFn1⟩ : ∃ F, s.dmem =⋆ naugraphR.At (setF nb .dnworkSz ((1000 * L.M : Nat) : Int)) ⋆ F := by
    mfocus hm0
  have hw1 := naugraphR.load hFn1 .dnwork
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hw1 (by simp (config := { zetaDelta := true }) only [address_size]; exact rip63.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ Mm L va vz vc ((1000 * L.M : Nat) : Int) ov
      (setF (setF nb .dnworkSz ((1000 * L.M : Nat) : Int)) .dnwork (p : Int)) Z := by
    rw [← hA1]
    refine mm_nb_store' hm0 .dnwork
      (by simp (config := { zetaDelta := true }) only [address_size]; exact rip63) rfl ?_
    rw [ha.rax]; exact Track4.toInt_ofNat64 (by have := ha.p47; omega)
  clear hA1
  obtain ⟨F1, hF1⟩ := vc_load hm1 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [hzf, Bool.false_eq_true, ↓reduceIte, ofInt_ofBytes_toBytes 64 8 rfl, hv0, hv1,
    BitVec.ofInt_toInt]
  obtain ⟨Fp, hFp⟩ : ∃ F, dm1 =⋆ ArgPtr (L.r + 24) L.pc ⋆ F := by mfocus hm1
  unfold ArgPtr cell at hFp
  obtain ⟨Fz, hFz⟩ : ∃ F, dm1 =⋆ CellsAt 8 (L.r - 120) vz 4 ⋆ F := by mfocus hm1
  obtain ⟨Fz3, hFz3⟩ := CellsAt.load hFz (i := 3) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hFp (by saddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at_eq hFz3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r1
  have hr1 : r1 = cellAddr 8 (L.r - 120) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value r1; subst hr1
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := hA2 ▸ mm_vz_store hm1 (i := 3) (by omega) rfl
    (BitVec.ofInt 64 (L.pc.toNat : Int)).toInt
  clear hA2
  -- 67..70: `r8 = orbits`, `rdi = g`, `rcx = 0`, `push rbx` (`n`)
  obtain ⟨Fz2, hFz2⟩ : ∃ F, dm2 =⋆ CellsAt 8 (L.r - 120) (upd vz 3 (BitVec.ofInt 64 (L.pc.toNat : Int)).toInt) 4 ⋆ F := by
    mfocus hm2
  obtain ⟨Fz2', hFz2'⟩ := CellsAt.load hFz2 (i := 2) (by omega)
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq hFz2' (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vx _ r2
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  have hr2 : r2 = cellAddr 8 (L.r - 120) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r2; subst hr2
  generalize hA3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := hA3 ▸ mm_vz_store hm2 (i := 2) (by omega) rfl s.regs.rbx.toBitVec.toInt
  clear hA3
  -- 71/72: `esi = m`, `push rsi`
  obtain ⟨Fm, hFm⟩ : ∃ F, dm3 =⋆ ArgInt (L.r + 8) L.M ⋆ F := by mfocus hm3
  obtain ⟨bsm, Fm', hbsm, hvm, hm'⟩ := StackInt.load hFm
  generalize hg3 : upd (upd vz 3 (BitVec.ofInt 64 (L.pc.toNat : Int)).toInt) 2 s.regs.rbx.toBitVec.toInt = vz3 at hm3
  obtain ⟨Fz1, hFz1⟩ : ∃ F, dm3 =⋆ CellsAt 8 (L.r - 120) vz3 4 ⋆ F := by mfocus hm3
  obtain ⟨Fz1', hFz1'⟩ := CellsAt.load hFz1 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm' (by simp (config := { zetaDelta := true }) only [cellAddr, address_size,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt0,
      BitVec.add_zero, dsp112]; bv_omega)
  case h_len => exact hbsm
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFz1' (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r3
  have hr3 : r3 = cellAddr 8 (L.r - 120) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r3; subst hr3
  generalize hA4 : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 := hA4 ▸ mm_vz_store hm3 (i := 1) (by omega) rfl _
  clear hA4
  -- 73/74: `rsi = lab`, `push rdx` (`worksize`)
  generalize hg4 : upd vz3 1 _ = vz4 at hm4
  obtain ⟨Fz0, hFz0⟩ : ∃ F, dm4 =⋆ CellsAt 8 (L.r - 120) vz4 4 ⋆ F := by mfocus hm4
  obtain ⟨Fz0', hFz0'⟩ := CellsAt.load hFz0 (i := 0) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hFz0' (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r4
  have hr4 : r4 = cellAddr 8 (L.r - 120) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r4; subst hr4
  generalize hA5 : Mem.storeInt dm4 _ 8 _ = dm5
  have hm5 := hA5 ▸ mm_vz_store hm4 (i := 0) (by omega) rfl _
  clear hA5
  generalize hg5 : upd vz4 0 _ = vz5 at hm5
  -- 75..77: `rdx = ptn`, `push rax` (`ws`), `push r9` (`stats`)
  obtain ⟨Fa, hFa⟩ : ∃ F, dm5 =⋆ CellsAt 8 (L.r - 136) va 2 ⋆ F := by mfocus hm5
  obtain ⟨Fa1, hFa1⟩ := CellsAt.load hFa (i := 1) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hFa1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r5
  have hr5 : r5 = cellAddr 8 (L.r - 136) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r5; subst hr5
  generalize hA6 : Mem.storeInt dm5 _ 8 _ = dm6
  have hm6 := hA6 ▸ mm_va_store hm5 (i := 1) (by omega) rfl _
  clear hA6
  generalize hg6 : upd va 1 _ = va6 at hm6
  obtain ⟨Fa', hFa'⟩ : ∃ F, dm6 =⋆ CellsAt 8 (L.r - 136) va6 2 ⋆ F := by mfocus hm6
  obtain ⟨Fa0, hFa0⟩ := CellsAt.load hFa' (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFa0 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r6
  have hr6 : r6 = cellAddr 8 (L.r - 136) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r6; subst hr6
  generalize hA7 : Mem.storeInt dm6 _ 8 _ = dm7
  have hm7 := hA7 ▸ mm_va_store hm6 (i := 0) (by omega) rfl _
  clear hA7
  generalize hg7 : upd va6 0 _ = va7 at hm7
  -- 78/79: `r9 = options`, `call nauty`
  obtain ⟨bsr, hbsr, hmr⟩ := Owned.elim (mm_owned144 hm7)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hmr (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact hbsr
  kstep 0
  tactic =>
  rename_i r7
  have hr7 : r7 = L.r - 144 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r7; subst hr7
  subst hg3 hg4 hg5 hg6 hg7
  have hp63 : p < 2 ^ 63 := by have := ha.p47; omega
  have hm8 := sep_mono (fun _ h => h) (fun _ h => nargs_mem h (sb := t.regs.r9.toBitVec)
      (ws := BitVec.ofNat 64 p) (by simp [upd, ptr]; exact BitVec.toInt_eq_toNat_of_lt (by omega))
      (by simp [upd, ptr, ha.rax, Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)];
          exact Track4.toInt_ofNat64 hp63)
      (by simp [upd]; rfl)
      (by rw [ofBytes_toBytes]; simp only [Int.take]; apply BitVec.eq_of_toNat_eq; simp; omega)
      (by simp [upd]; rfl)
      (by rw [← hvm]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega)
      (by simp [upd]; rfl) (by rw [ha.rbx, BitVec.ofInt_natCast])
      (by simp [upd, ptr]; rw [BitVec.toInt_eq_toNat_of_lt (by omega)]))
    (Mem.storeInt_sep _ 8 _ _ dm7 ⟨hmr, hbsr⟩ (chunk053.toExecutable.addrOf 80).toBitVec.toInt)
  refine .done _ ⟨rfl, rfl, ha.df, ha.rom, by simp [ha.r13], by simp [ha.r14], by simp [ha.r15], rfl,
    rfl, by simp [ha.r12], ⟨vc, hsav, hm8⟩, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩

set_option maxHeartbeats 4000000 in
/-- `0x4097f6`..: `options->digraph = 0` again, the frame is popped, `ret`. -/
theorem ret_seg (t : MachineData) (L : Loc) (ov : OptF → Int) (vc : Nat → Int) (b : Int)
    (W : Mem 64 → Prop) (s : MachineData) (hrsp : s.regs.rsp.toBitVec = L.r - 136)
    (hdf : s.df = false) (hr12 : s.regs.r12.toBitVec = optA) (hrbp : s.regs.rbp.toBitVec = 0)
    (hsav : SavedVc t vc) (hmem : s.dmem =⋆ optR.At ov ⋆ (NFr L vc b ⋆ W)) :
    Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = L.ra ∧ st.data.regs.rsp.toBitVec = L.r + 8 ∧ st.data.df = false ∧
        SysV.SavedRegs t st.data ∧ st.data.rom = s.rom ∧
        st.data.dmem =⋆ optR.At (setF ov .digraph 0) ⋆ (NFr L vc b ⋆ W))
      ⟨s, chunk053.toExecutable.addrOf 80⟩ := by
  have hdg := optR.load hmem .digraph
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hdg (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hr12, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp4]
      rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ optR.At (setF ov .digraph 0) ⋆ (NFr L vc b ⋆ W) := by
    rw [← hA]
    refine optR_store' hmem .digraph (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hr12, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp4, address_size]
      rfl) rfl ?_
    have : s.regs.rbp.toNat = 0 := by
      rw [← UInt64.toNat_toBitVec, hrbp]; rfl
    rw [this]; rfl
  clear hA
  obtain ⟨Fc, hFc⟩ : ∃ F, dm1 =⋆ CellsAt 8 (L.r - 80) vc 10 ⋆ F := by
    have h' := hm1; unfold NFr at h'; refine ⟨?F, ?h⟩; case h => ecancel
  obtain ⟨F4, hF4⟩ := CellsAt.load hFc (i := 4) (by omega)
  obtain ⟨F5, hF5⟩ := CellsAt.load hFc (i := 5) (by omega)
  obtain ⟨F6, hF6⟩ := CellsAt.load hFc (i := 6) (by omega)
  obtain ⟨F7, hF7⟩ := CellsAt.load hFc (i := 7) (by omega)
  obtain ⟨F8, hF8⟩ := CellsAt.load hFc (i := 8) (by omega)
  obtain ⟨F9, hF9⟩ := CellsAt.load hFc (i := 9) (by omega)
  obtain ⟨Fr, hFr⟩ : ∃ F, dm1 =⋆ RetCell L.ra L.r ⋆ F := ⟨_, by
    have e : (optR.At (setF ov .digraph 0) ⋆ (NFr L vc b ⋆ W)) = RetCell L.ra L.r ⋆
        (optR.At (setF ov .digraph 0) ⋆ (CellsAt 8 (L.r - 80) vc 10 ⋆ (cell 4 (L.r - 84) b ⋆
          (Owned 4 (L.r - 88) ⋆ (DArgs L.r L.M L.n L.pc ⋆ W))))) := by
      unfold NFr; ac_rfl
    rw [← e]; exact hm1⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF9 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i rr
  have hrr : rr = L.r := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value rr; subst hrr
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := hsav
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, h4, h5, h6, h7, h8, h9, BitVec.ofInt_toInt]
  exact .done _ ⟨rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hm1⟩

end Entry

/-! ## The `.rodata` constants `nauty()` reads are in the image's read-only memory -/

section RoData
open Std Std.ExtHashMap

theorem inRom_d000 {o n : Nat} (h : o + n ≤ 4096) :
    InRom denseImage.romMem (BitVec.ofNat 64 (0x40d000 + o)) n := by
  intro i hi
  rw [Track4.Fn.dense_romMem]
  have ha : BitVec.ofNat 64 (0x40d000 + o) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 0x40d000 + BitVec.ofNat 64 (o + i) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hl := densePiece_d000_length
  have hg := get?_At_idx (densePiece_d000 ++ (densePiece_e000 ++ densePiece_f000))
    (BitVec.ofNat 64 0x40d000) (o + i) (by omega)
    (by simp [hl, densePiece_e000_length, densePiece_f000_length])
  rw [ha, mem_iff_isSome_getElem?, Mem.storeBytes, ← get?_eq_getElem?, get?_eq_getElem?, union_eq,
    getElem?_union, ← get?_eq_getElem?, hg]
  rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  simp

theorem dense_nautyRoA_inRom : InRom denseImage.romMem nautyRoA 64 :=
  inRom_d000 (o := 0x30) (by omega)

theorem dense_nautyOneA_inRom : InRom denseImage.romMem nautyOneA 8 :=
  inRom_d000 (o := 0x948) (by omega)

end RoData

/-! ## Read-only tables across the process -/

section ProcTT
open Track4.Search Track4.NautyTop Track4.IO

/-- The read-only tables `nauty()` and its callees read stay readable. -/
def TT (s : MachineData) : Prop :=
  Tabs s ∧ RomInv denseImage.romMem nautyRoA 64 s ∧ RomInv denseImage.romMem nautyOneA 8 s

theorem eventually_tt {P : Proc → Prop} {σ : Proc} (h : Eventually (Proc.step denseImage) P σ)
    (hs : TT σ.m.data) : Eventually (Proc.step denseImage) (fun σ' => P σ' ∧ TT σ'.m.data) σ := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hs
  have := eventually_romInv dense_nautyOneA_inRom (eventually_romInv dense_nautyRoA_inRom
    (eventually_romInv dense_revMask_inRom (eventually_romInv dense_naugraphBit_inRom
      (eventually_romInv dense_nautilBit_inRom (eventually_romInv dense_nautyBit_inRom h h1) h2) h3)
      h4) h5) h6
  exact eventually_weaken _ _ _ _ (fun _ ⟨⟨⟨⟨⟨⟨hp, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ =>
    ⟨hp, ⟨a1, a2, a3, a4⟩, a5, a6⟩) this

theorem lift_tt {Q : MachineState → Prop} {P : Proc → Prop} {m : MachineState} {os : OS}
    (h : Eventually (step1 denseImage.exe) Q m) (ht : TT m.data)
    (hQ : ∀ m', Q m' → TT m'.data → Eventually (Proc.step denseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨m, os, none⟩ := by
  have h1 := eventually_tt (P := fun σ => σ = ⟨σ.m, os, none⟩ ∧ Q σ.m)
    (lift h (fun m' hm' => .done _ ⟨rfl, hm'⟩)) ht
  exact eventually_trans _ _ _ _ h1 (fun σ ⟨⟨he, hq⟩, htt⟩ => by rw [he]; exact hQ _ hq htt)

theorem ProcSpec.tt {entry ra : Int64} {Pre : OS → MachineData → Prop}
    {Post : OS → MachineData → OS → MachineData → Prop}
    (h : ProcSpec denseImage entry ra Pre Post) :
    ProcSpec denseImage entry ra (fun os t => Pre os t ∧ TT t)
      (fun os t os' s => Post os t os' s ∧ TT s) := by
  rintro os t ⟨hpre, h1, h5, h6⟩
  have := ProcSpec.romInv (ProcSpec.romInv (ProcSpec.tabs h) dense_nautyRoA_inRom)
    dense_nautyOneA_inRom os t ⟨⟨⟨hpre, h1⟩, h5⟩, h6⟩
  exact eventually_weaken _ _ _ _ (fun _ ⟨a, b, ⟨⟨c, d⟩, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩) this

end ProcTT

/-! ## `densenauty`'s contract -/

section Contract
open Track4.Search Track4.NautyTop Track4.IO

/-- `densenauty`'s entry in the dense image (chunk 53, `0x4096d0`). -/
noncomputable def denseDensenauty : Int64 := denseProg.toExecutable.addrOf 9341

/-- The caller's arrays and the output after the graph (as `nautyContract` has them). -/
def DnTail {n k : Nat} (G : Hex.GraphIso.Colored n k) (pl pp po pc sb : BitVec 64) (M : Nat)
    (out : List (Nat × List UInt8)) (O : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 4 pl (arrInt (Hex.GraphIso.Nauty.initialPartition G).1) n ⋆
  (CellsAt 4 pp (arrInt (harnessPtn n (Hex.GraphIso.Nauty.initialPartition G).2)) n ⋆
  ((fun m => ∃ v, CellsAt 4 po v n m) ⋆
  ((fun m => ∃ cw : Nat → BitVec 64, CellsAt 8 pc (words cw) (M * n) m) ⋆
  (Owned 88 sb ⋆ (OutState out O ⋆ R)))))

/-- The memory at `densenauty`'s entry, above the return address at `r`: the stack arguments
`m`, `n`, `h = canong`; the options; the dispatch vector; `stdout`; the statics of nauty.c,
nautil.c and naugraph.c as a fresh image has them; the graph; the caller's arrays. -/
def DnMem {n k : Nat} (G : Hex.GraphIso.Colored n k) (r g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po pc sb : BitVec 64) (M : Nat) (outf : Int) (out : List (Nat × List UInt8))
    (O : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  DArgs r M n pc ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
    (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NaugraphAt 0 0 ⋆
    (GraphAt g M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆ DnTail G pl pp po pc sb M out O (Heap ⋆ R))))))))

/-- `densenauty(g, lab, ptn, orbits, options, stats, m, n, h)`'s precondition, as the harness's
`main` calls it. -/
def DnPre {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) : Prop :=
  SysV.Call (144 + nautyStack n) (DnMem G t.regs.rsp.toBitVec g gw pl pp po pc sb M outf os.out O R)
    ra t ∧
  t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
  t.regs.rcx.toBitVec = po ∧ t.regs.r8.toBitVec = optA ∧ t.regs.r9.toBitVec = sb ∧ TT t ∧
  0 < n ∧ n ≤ 64 * M ∧ M ≤ 1024 ∧
  g.toNat + 8 * (M * n) ≤ 2 ^ 47 ∧ pl.toNat + 4 * n ≤ 2 ^ 47 ∧ pp.toNat + 4 * n ≤ 2 ^ 47 ∧
  po.toNat + 4 * n ≤ 2 ^ 47 ∧ pc ≠ 0 ∧ pc.toNat + 8 * (M * n) ≤ 2 ^ 47 ∧ sb.toNat + 88 ≤ 2 ^ 47

/-- The root node's result. -/
abbrev rootRes {n k : Nat} (G : Hex.GraphIso.Colored n k) :=
  hexNode true (ctxOf G) 1 (rootCells G) (rootSt G)

/-- What `nauty()` leaves after `stdout`: the graph, the canonical labelling, the orbits, the
canonical graph, the statistics, the generators written. -/
def DnOut {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl po sb pc : BitVec 64) (M : Nat) (out : List (Nat × List UInt8)) (O : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  GraphAt g M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆
  (CellsAt 4 pl (arrInt (rootRes G).2.canonlab) n ⋆
  (CellsAt 4 po (arrInt (rootRes G).2.orbits) n ⋆
  (CanongAt pc M (Hex.GraphIso.Nauty.updatecan ⟨Hex.GraphIso.Nauty.rowsOf G⟩ (rootRes G).2.canong
    (rootRes G).2.canonlab (rootRes G).2.samerows) n ⋆
  (StatsAt sb (rootRes G).2 false ⋆
  (OutState out (O ++ decimalLines (emWords (ctxOf G) true 1 (rootCells G) (rootSt G))) ⋆ R)))))

/-- `densenauty`'s postcondition: `nauty()`'s, its own frame given back. -/
def DnPost {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (os' : OS) (s : MachineData) : Prop :=
  os'.stdin = os.stdin ∧
  SysV.Ret (144 + nautyStack n)
    (DArgs t.regs.rsp.toBitVec M n pc ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      DnOut G g gw pl po sb pc M os'.out O (Heap ⋆ (Junk ⋆ R)))))) ra t s ∧
  TT s

theorem sep_cast {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (e : P = Q) : Q m := e ▸ h

theorem sep_pure {φ : Prop} {P R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ (fun m' => φ ∧ P m') ⋆ R) ↔ φ ∧ m =⋆ P ⋆ R := by
  constructor
  · rintro ⟨a, b, hu, hd, ⟨hφ, hp⟩, hb⟩; exact ⟨hφ, a, b, hu, hd, hp, hb⟩
  · rintro ⟨hφ, a, b, hu, hd, hp, hb⟩; exact ⟨a, b, hu, hd, ⟨hφ, hp⟩, hb⟩

/-- naugraph.c's dynamic arrays besides the workspace. -/
def DynB (nb : NaugraphF → Int) : Mem 64 → Prop :=
  DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
    DynBlock 8 (nb .worksetSz) (nb .workset)

/-- What `densenauty` passes through to `nauty()` untouched (its `Z` is `Heap ⋆ QQ nb T`). -/
def QQ (nb : NaugraphF → Int) (T : Mem 64 → Prop) : Mem 64 → Prop :=
  DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (DynB nb ⋆ T))))

theorem pre_conv {n k : Nat} {G : Hex.GraphIso.Colored n k} {m : Mem 64} {r g : BitVec 64}
    {gw : Nat → BitVec 64} {pl pp po pc sb : BitVec 64} {M : Nat} {outf : Int}
    {out : List (Nat × List UInt8)} {O : List UInt8} {R : Mem 64 → Prop} {ra : Int64} {d : Nat}
    (h : m =⋆ RetCell ra r ⋆ (Reserve d r ⋆ DnMem G r g gw pl pp po pc sb M outf out O R)) :
    ∃ fr nb, nb .dnworkSz = 0 ∧ nb .dnwork = 0 ∧
      (∀ v < n, SetRep (fun w => gw (M * v + w)) M (Hex.GraphIso.Nauty.rowsOf G)[v]!) ∧
      m =⋆ RetCell ra r ⋆ (Reserve d r ⋆ (DArgs r M n pc ⋆ (optR.At (optVals outf fr) ⋆
        (naugraphR.At nb ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
          (Heap ⋆ QQ nb (DnTail G pl pp po pc sb M out O R))))))) := by
  unfold DnMem at h
  have h0 := sep_cast h (Q := GraphAt g M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆ (OptsAt outf ⋆
    (NaugraphAt 0 0 ⋆ (RetCell ra r ⋆ (Reserve d r ⋆ (DArgs r M n pc ⋆ (DispAt ⋆
      (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆
        DnTail G pl pp po pc sb M out O (Heap ⋆ R))))))))))) (by ac_rfl)
  unfold GraphAt at h0
  obtain ⟨hrep, h1⟩ := sep_pure.1 h0
  rw [sep_comm_l] at h1
  unfold OptsAt at h1
  obtain ⟨fr, h2⟩ := Track4.IO.sep_ex.1 h1
  rw [sep_comm_l (CellsAt 8 g (words gw) (M * n)) (NaugraphAt 0 0),
    sep_comm_l (optR.At (optVals outf fr)) (NaugraphAt 0 0)] at h2
  unfold NaugraphAt at h2
  obtain ⟨nb, h3⟩ := Track4.IO.sep_ex.1 h2
  obtain ⟨hs, h4⟩ := sep_pure.1 h3
  obtain ⟨hw, h5⟩ := sep_pure.1 h4
  refine ⟨fr, nb, hs, hw, hrep, sep_cast h5 ?_⟩
  unfold QQ DynB DnTail; ac_rfl

theorem sep_intro3 {A A' B B' C C' X : Mem 64 → Prop} {m : Mem 64} (ha : ∀ m, A m → A' m)
    (hb : ∀ m, B m → B' m) (hc : ∀ m, C m → C' m) (h : m =⋆ A ⋆ (B ⋆ (C ⋆ X))) :
    m =⋆ A' ⋆ (B' ⋆ (C' ⋆ X)) :=
  sep_mono ha (fun _ h => sep_mono hb (fun _ h => sep_mono hc (fun _ h => h) h) h) h

/-- At the `nauty()` call: its contract's memory. -/
theorem npre_conv {n k : Nat} {G : Hex.GraphIso.Colored n k} {m : Mem 64} {r g : BitVec 64}
    {gw : Nat → BitVec 64} {pl pp po pc sb : BitVec 64} {M : Nat} {outf : Int} {fr : OptF → Int}
    {out : List (Nat × List UInt8)} {O : List UInt8} {R NF : Mem 64 → Prop} {ra : Int64} {K : Nat}
    {nb : NaugraphF → Int} {p : Nat} (hp : p < 2 ^ 64)
    (hrep : ∀ v < n, SetRep (fun w => gw (M * v + w)) M (Hex.GraphIso.Nauty.rowsOf G)[v]!)
    (h : m =⋆ RetCell ra (r - 144) ⋆ (NautyArgs (r - 144) sb (BitVec.ofNat 64 p) pc M n ⋆
      (Reserve K (r - 144) ⋆ (optR.At (optVals outf fr) ⋆
        (naugraphR.At (setF (setF nb .dnworkSz ((1000 * M : Nat) : Int)) .dnwork (p : Int)) ⋆
          (CellsAt 8 g (words gw) (M * n) ⋆ ((Heap ⋆ (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆
            QQ nb (DnTail G pl pp po pc sb M out O R))) ⋆ NF))))))) :
    m =⋆ RetCell ra (r - 144) ⋆ (Reserve K (r - 144) ⋆
      (NautyArgs (r - 144) sb (BitVec.ofNat 64 p) pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆
        (Owned 8 stdoutA ⋆ (NautyIn (1000 * M) (BitVec.ofNat 64 p) ⋆
          (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆
            (GraphAt g M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆
              DnTail G pl pp po pc sb M out O (Heap ⋆ (NF ⋆ R)))))))))) := by
  have hNG : ∀ m', (naugraphR.At (setF (setF nb .dnworkSz ((1000 * M : Nat) : Int)) .dnwork (p : Int)) ⋆
      DynB nb) m' → NaugraphAt ((1000 * M : Nat) : Int) (ptr (BitVec.ofNat 64 p)) m' := by
    intro m' hm'
    refine ⟨setF (setF nb .dnworkSz ((1000 * M : Nat) : Int)) .dnwork (p : Int), by simp [setF], by simp [setF, ptr, Nat.mod_eq_of_lt hp], sep_cast hm' ?_⟩
    simp only [DynB, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  have h1 := sep_cast h (Q := (naugraphR.At (setF (setF nb .dnworkSz ((1000 * M : Nat) : Int))
      .dnwork (p : Int)) ⋆ DynB nb) ⋆ (optR.At (optVals outf fr) ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (RetCell ra (r - 144) ⋆ (Reserve K (r - 144) ⋆ (NautyArgs (r - 144) sb (BitVec.ofNat 64 p) pc M n ⋆
      (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆
        (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆
          DnTail G pl pp po pc sb M out O (Heap ⋆ (NF ⋆ R))))))))))))) (by
    unfold QQ DnTail; ac_rfl)
  have h2 := sep_intro3 (A' := NaugraphAt ((1000 * M : Nat) : Int) (ptr (BitVec.ofNat 64 p)))
    (B' := OptsAt outf) (C' := GraphAt g M gw (Hex.GraphIso.Nauty.rowsOf G)) hNG
    (fun _ h => ⟨fr, h⟩) (fun _ h => ⟨hrep, h⟩) h1
  exact sep_cast h2 (by unfold NautyIn; ac_rfl)

/-- Back from `nauty()`: the options block in front, for the `digraph` store. -/
theorem npost_conv {n k : Nat} {G : Hex.GraphIso.Colored n k} {m : Mem 64} {L : Loc}
    {vc : Nat → Int} {b : Int} {gw : Nat → BitVec 64} {pl po sb ws : BitVec 64} {outf : Int}
    {out : List (Nat × List UInt8)} {O : List UInt8} {R : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (L.r - 144) ⋆ (Reserve L.K (L.r - 144) ⋆
      (NautyArgs (L.r - 144) sb ws L.pc L.M L.n ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
        DnOut G L.g gw pl po sb L.pc L.M out O (Heap ⋆ (Junk ⋆ (NFr L vc b ⋆ R))))))))) :
    ∃ fr, m =⋆ optR.At (optVals outf fr) ⋆ (NFr L vc b ⋆ (Owned 8 (L.r - 144) ⋆
      (Reserve L.K (L.r - 144) ⋆ (NautyArgs (L.r - 144) sb ws L.pc L.M L.n ⋆ (DispAt ⋆
        (Owned 8 stdoutA ⋆ DnOut G L.g gw pl po sb L.pc L.M out O (Heap ⋆ (Junk ⋆ R)))))))) := by
  have h1 := sep_cast h (Q := OptsAt outf ⋆ (NFr L vc b ⋆ (Owned 8 (L.r - 144) ⋆
      (Reserve L.K (L.r - 144) ⋆ (NautyArgs (L.r - 144) sb ws L.pc L.M L.n ⋆ (DispAt ⋆
        (Owned 8 stdoutA ⋆ DnOut G L.g gw pl po sb L.pc L.M out O (Heap ⋆ (Junk ⋆ R))))))))) (by
    unfold DnOut; ac_rfl)
  unfold OptsAt at h1
  exact Track4.IO.sep_ex.1 h1

theorem optVals_digraph (outf : Int) (fr : OptF → Int) :
    setF (optVals outf fr) .digraph 0 = optVals outf fr := by
  funext f; cases f <;> rfl

/-- At `densenauty`'s `ret`. -/
theorem fin_conv {n k : Nat} {G : Hex.GraphIso.Colored n k} {m : Mem 64} {L : Loc}
    {vc : Nat → Int} {b : Int} {gw : Nat → BitVec 64} {pl po sb ws : BitVec 64} {outf : Int}
    {fr : OptF → Int} {out : List (Nat × List UInt8)} {O : List UInt8} {R : Mem 64 → Prop}
    (hK : L.K < 2 ^ 60) (hn : L.n = n)
    (h : m =⋆ optR.At (setF (optVals outf fr) .digraph 0) ⋆ (NFr L vc b ⋆ (Owned 8 (L.r - 144) ⋆
      (Reserve L.K (L.r - 144) ⋆ (NautyArgs (L.r - 144) sb ws L.pc L.M L.n ⋆ (DispAt ⋆
        (Owned 8 stdoutA ⋆ DnOut G L.g gw pl po sb L.pc L.M out O (Heap ⋆ (Junk ⋆ R))))))))) :
    m =⋆ Owned 8 L.r ⋆ (Reserve (144 + L.K) L.r ⋆ (DArgs L.r L.M n L.pc ⋆ (OptsAt outf ⋆
      (DispAt ⋆ (Owned 8 stdoutA ⋆ DnOut G L.g gw pl po sb L.pc L.M out O (Heap ⋆ (Junk ⋆ R))))))) := by
  rw [optVals_digraph] at h
  have h1 : m =⋆ OptsAt outf ⋆ _ := sep_mono (fun _ h => ⟨fr, h⟩) (fun _ h => h) h
  subst hn
  refine fin_mem (vc := vc) (b := b) (sb := sb) (ws := ws) hK (sep_cast h1 ?_)
  unfold NFr; ac_rfl

end Contract

/-! ## Composition -/

section Compose
open Track4.Search Track4.NautyTop Track4.IO
attribute [local instance] chunk053_layout

set_option maxRecDepth 100000 in
theorem zalloc_target53 : chunk053.toExecutable.addrOf 59 + -30596 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem nauty_target53 : chunk053.toExecutable.addrOf 80 + -23110 = denseNauty := by
  rw [denseNauty, ← chunk025_addrOf' 0 (by decide)]; decide

theorem entry53 : chunk053.toExecutable.addrOf 0 = denseDensenauty := by
  rw [denseDensenauty]; exact chunk053_addrOf' 0 (by decide)

theorem run053 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (h : Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf k⟩)
    (ht : TT s)
    (hQ : ∀ m, Q m → TT m.data → Eventually (Proc.step denseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk053.toExecutable.addrOf k⟩, os, none⟩ :=
  lift_tt (by rw [denseImage_exe]; exact chunk053_eventually' h) ht hQ

/-- `densenauty`'s locations. -/
def LL (t : MachineData) (ra : Int64) (M n : Nat) (pc g : BitVec 64) (gw : Nat → BitVec 64) : Loc :=
  ⟨t.regs.rsp.toBitVec, nautyStack n, ra, M, n, pc, g, gw⟩

/-- What `densenauty`'s run must reach. -/
def PP {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (σ : Proc) : Prop :=
  σ.exit = none ∧ σ.m.pc = ra ∧ DnPost G g gw pl pp po sb pc M outf O R ra os t σ.os σ.m.data

theorem nautyStack_lt {n : Nat} (h : n ≤ 65536) : nautyStack n < 2 ^ 60 := by
  simp only [nautyStack, nodeStack, nodeK, Dispatch.dispatchDepth]; omega

set_option maxHeartbeats 4000000 in
/-- Back from `nauty()`: `densenauty` returns. -/
theorem after_nauty {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc ws : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (s : MachineData) (os2 : OS) (vc : Nat → Int)
    (hn : n ≤ 65536) (hsav : SavedVc t vc) (hstdin : os2.stdin = os.stdin)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136) (hdf : s.df = false)
    (hr12 : s.regs.r12.toBitVec = optA) (hrbp : s.regs.rbp.toBitVec = 0) (htt : TT s)
    (hmem : s.dmem =⋆ Owned 8 ((LL t ra M n pc g gw).r - 144) ⋆
      (Reserve (LL t ra M n pc g gw).K ((LL t ra M n pc g gw).r - 144) ⋆
      (NautyArgs ((LL t ra M n pc g gw).r - 144) sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆
        (Owned 8 stdoutA ⋆ DnOut G g gw pl po sb pc M os2.out O (Heap ⋆ (Junk ⋆
          (NFr (LL t ra M n pc g gw) vc ((1000 * M : Nat) : Int) ⋆ R))))))))) :
    Eventually (Proc.step denseImage) (PP G g gw pl pp po sb pc M outf O R ra os t)
      ⟨⟨s, chunk053.toExecutable.addrOf 80⟩, os2, none⟩ := by
  obtain ⟨fr', hm⟩ := npost_conv (L := LL t ra M n pc g gw) hmem
  refine run053 (ret_seg t (LL t ra M n pc g gw) (optVals outf fr') vc _ _ s hrsp hdf hr12 hrbp hsav hm)
    htt (fun ⟨d, pc'⟩ ⟨hpc, hrsp', hdf', hsv, _, hm'⟩ htt' => ?_)
  simp only at hpc
  subst hpc
  exact .done _ ⟨rfl, rfl, hstdin, ⟨hrsp', hdf', hsv, fin_conv (nautyStack_lt hn) rfl hm'⟩, htt'⟩

set_option maxHeartbeats 4000000 in
/-- At `nauty()`'s entry: its contract, then `after_nauty`. -/
theorem at_nauty {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (fr : OptF → Int) (nb : NaugraphF → Int) (p : Nat)
    (d : MachineData)
    (hnauty : ∀ ws capD R' ra', nautyContract G g gw pl pp po sb pc ws capD M outf O R' ra')
    (hN : NPre t (LL t ra M n pc g gw) (optVals outf fr) nb
      (Heap ⋆ (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆ QQ nb (DnTail G pl pp po pc sb M os.out O R)))
      p d) (htt : TT d)
    (hrep : ∀ v < n, SetRep (fun w => gw (M * v + w)) M (Hex.GraphIso.Nauty.rowsOf G)[v]!)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hg : t.regs.rdi.toBitVec = g) (hpl : t.regs.rsi.toBitVec = pl) (hpp : t.regs.rdx.toBitVec = pp)
    (hpo : t.regs.rcx.toBitVec = po) (hr8 : t.regs.r8.toBitVec = optA) (hr9 : t.regs.r9.toBitVec = sb)
    (hn0 : 0 < n) (hnM : n ≤ 64 * M) (hM : M ≤ 1024)
    (hgb : g.toNat + 8 * (M * n) ≤ 2 ^ 47) (hplb : pl.toNat + 4 * n ≤ 2 ^ 47)
    (hppb : pp.toNat + 4 * n ≤ 2 ^ 47) (hpob : po.toNat + 4 * n ≤ 2 ^ 47) (hpc0 : pc ≠ 0)
    (hpcb : pc.toNat + 8 * (M * n) ≤ 2 ^ 47) (hp : p + 8 * (1000 * M) ≤ 2 ^ 47) :
    Eventually (Proc.step denseImage) (PP G g gw pl pp po sb pc M outf O R ra os t)
      ⟨⟨d, denseNauty⟩, os, none⟩ := by
  obtain ⟨vc, hsav, hm⟩ := hN.mem
  rw [hr9] at hm
  have hm2 := npre_conv (G := G) (by omega) hrep hm
  have hrsp := hN.rsp
  have hpn : (BitVec.ofNat 64 p).toNat = p := by simp; omega
  refine ProcSpec.call (ProcSpec.tt (hnauty (BitVec.ofNat 64 p) (1000 * M)
      (NFr (LL t ra M n pc g gw) vc ((1000 * M : Nat) : Int) ⋆ R) (chunk053.toExecutable.addrOf 80)))
    ⟨⟨⟨?_, hN.df, ?_⟩, hN.rdi.trans hg, hN.rsi.trans hpl, hN.rdx.trans hpp, hN.rcx,
      hN.r8.trans hpo, hN.r9.trans hr8, htt.1, htt.2.1, htt.2.2, hn0, hnM, hM,
      by simp only [wsPairs]; omega, hgb, hplb, hppb, hpob, hpc0, hpcb, by rw [hpn]; omega⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; simp only [LL]; bv_omega
  · rw [hrsp]; exact hm2
  · rintro os2 s2 ⟨⟨hstdin, ⟨hrsp2, hdf2, ⟨hbx, hbp, h12, h13, h14, h15⟩, hm2'⟩, -⟩, htt2⟩
    rw [hrsp] at hm2' hrsp2
    exact after_nauty G g gw pl pp po sb pc (BitVec.ofNat 64 p) M outf O R ra os t s2 os2 vc
      (by omega) hsav hstdin (by rw [hrsp2]; simp only [LL]; bv_omega) hdf2
      (by rw [h12, hN.r12, hr8]) (by rw [hbp, hN.rbp]) htt2 hm2'

/-- The facts the composition carries from `densenauty`'s precondition. -/
structure Facts {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc : BitVec 64) (M : Nat) (t : MachineData) : Prop where
  rep : ∀ v < n, SetRep (fun w => gw (M * v + w)) M (Hex.GraphIso.Nauty.rowsOf G)[v]!
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  rdi : t.regs.rdi.toBitVec = g
  rsi : t.regs.rsi.toBitVec = pl
  rdx : t.regs.rdx.toBitVec = pp
  rcx : t.regs.rcx.toBitVec = po
  r8 : t.regs.r8.toBitVec = optA
  r9 : t.regs.r9.toBitVec = sb
  n0 : 0 < n
  nM : n ≤ 64 * M
  M1 : M ≤ 1024
  gb : g.toNat + 8 * (M * n) ≤ 2 ^ 47
  plb : pl.toNat + 4 * n ≤ 2 ^ 47
  ppb : pp.toNat + 4 * n ≤ 2 ^ 47
  pob : po.toNat + 4 * n ≤ 2 ^ 47
  pc0 : pc ≠ 0
  pcb : pc.toNat + 8 * (M * n) ≤ 2 ^ 47
  sbb : sb.toNat + 88 ≤ 2 ^ 47
  rom : t.rom = denseImage.romMem

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc`: `call_seg`, then `at_nauty`. -/
theorem after_zalloc {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (fr : OptF → Int) (nb : NaugraphF → Int) (p : Nat)
    (s : MachineData)
    (hnauty : ∀ ws capD R' ra', nautyContract G g gw pl pp po sb pc ws capD M outf O R' ra')
    (hF : Facts G g gw pl pp po sb pc M t)
    (hA : APost t (LL t ra M n pc g gw) (optVals outf fr) nb
      (Heap ⋆ (Zeros (8 * (1000 * M)) (BitVec.ofNat 64 p) ⋆ QQ nb (DnTail G pl pp po pc sb M os.out O R)))
      p s) (htt : TT s) :
    Eventually (Proc.step denseImage) (PP G g gw pl pp po sb pc M outf O R ra os t)
      ⟨⟨s, chunk053.toExecutable.addrOf 59⟩, os, none⟩ := by
  refine run053 (call_seg t _ _ _ _ p s hA hF.M1 (by rw [hF.r9]; have := hF.sbb; omega)
    (by have := hF.pcb; simp only [LL]; omega)) htt (fun ⟨d, pc'⟩ ⟨hpc, hN⟩ htt' => ?_)
  simp only at hpc
  subst hpc
  rw [nauty_target53]
  exact at_nauty G g gw pl pp po sb pc M outf O R ra os t fr nb p d hnauty hN htt' hF.rep hF.al
    hF.rdi hF.rsi hF.rdx hF.rcx hF.r8 hF.r9 hF.n0 hF.nM hF.M1 hF.gb hF.plb hF.ppb hF.pob hF.pc0
    hF.pcb hA.p47

set_option maxHeartbeats 4000000 in
/-- At `nauty_zalloc(8000 m)`: its contract, then `after_zalloc`. -/
theorem at_zalloc {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (fr : OptF → Int) (nb : NaugraphF → Int)
    (d : MachineData)
    (hnauty : ∀ ws capD R' ra', nautyContract G g gw pl pp po sb pc ws capD M outf O R' ra')
    (hF : Facts G g gw pl pp po sb pc M t)
    (hz : ZPre t (LL t ra M n pc g gw) (optVals outf fr) nb
      (Heap ⋆ QQ nb (DnTail G pl pp po pc sb M os.out O R)) d) (htt : TT d) :
    Eventually (Proc.step denseImage) (PP G g gw pl pp po sb pc M outf O R ra os t)
      ⟨⟨d, denseNautyZalloc⟩, os, none⟩ := by
  obtain ⟨va, vz, vc, hsav, hv0, hv1, hm⟩ := hz.mem
  have hrsp := hz.rsp
  have hM := hF.M1
  refine ProcSpec.call (ProcSpec.tt (dense_nauty_zalloc_spec (8 * (1000 * M))
      (ZF (LL t ra M n pc g gw) va vc ((1000 * M : Nat) : Int) (optVals outf fr)
        (setF nb .dnworkSz ((1000 * M : Nat) : Int)) (QQ nb (DnTail G pl pp po pc sb M os.out O R)))
      (chunk053.toExecutable.addrOf 59)))
    ⟨⟨⟨?_, hz.df, ?_⟩, ?_, by omega⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    have := hF.al
    rw [hrsp]; simp only [LL]; bv_omega
  · rw [hrsp]; exact zpre_mem hm
  · show d.regs.rdi.toBitVec.toNat = _
    rw [hz.rdi]; simp only [LL, BitVec.toNat_ofNat]; omega
  · rintro os' s' ⟨⟨rfl, p, hrax, -, hp0, hp, hrsp', hdf', ⟨hbx, hbp, h12, h13, h14, h15⟩, hm'⟩, htt'⟩
    rw [hrsp] at hm' hrsp'
    obtain ⟨vz', hm''⟩ := zpost_mem hm'
    refine after_zalloc G g gw pl pp po sb pc M outf O R ra os' t fr nb p s' hnauty hF
      ⟨by rw [hrsp']; bv_omega, hdf', by rw [htt'.1.1.1, hF.rom], hrax, hp0, hp,
        ⟨va, vz', vc, hsav, hv0, hv1, hm''⟩, by rw [hbx]; exact hz.rbx, by rw [hbp]; exact hz.rbp,
        by rw [h12]; exact hz.r12, by rw [h13]; exact hz.r13, by rw [h14]; exact hz.r14,
        by rw [h15]; exact hz.r15⟩ htt'

theorem noLoops_of {n k : Nat} {G : Hex.GraphIso.Colored n k} {M : Nat} {gw : Nat → BitVec 64}
    (h : ∀ v < n, SetRep (fun w => gw (M * v + w)) M (Hex.GraphIso.Nauty.rowsOf G)[v]!) :
    NoLoops n M gw := by
  intro i hi
  obtain ⟨hn, hr⟩ := h i hi
  have := hr i (by omega)
  unfold NautyVerified.Spec.SetwordsMem at this
  rw [this]; exact Hex.GraphIso.Nauty.rowsOf_loopless G i hi

set_option maxHeartbeats 4000000 in
/-- **`densenauty`** (chunk 53, `0x4096d0`) meets its contract, given `nauty()`'s.
`dispatch` is `dispatch_graph`, so the `fwrite`/`exit` at `0x4098b0`/`0x4098ba` is not reached;
`G` has no loops, so `digraph` stays `FALSE`; `nauty_zalloc` returns a block, so `alloc_error`
at `0x409895` is not reached. -/
theorem dense_densenauty_spec {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp po sb pc : BitVec 64) (M : Nat) (outf : Int) (O : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64)
    (hnauty : ∀ ws capD R' ra', nautyContract G g gw pl pp po sb pc ws capD M outf O R' ra') :
    ProcSpec denseImage denseDensenauty ra (DnPre G g gw pl pp po sb pc M outf O R ra)
      (DnPost G g gw pl pp po sb pc M outf O R ra) := by
  rintro os t ⟨⟨hal, hdf, hmem⟩, hg, hpl, hpp, hpo, hr8, hr9, htt, hn0, hnM, hM, hgb, hplb, hppb,
    hpob, hpc0, hpcb, hsbb⟩
  obtain ⟨fr, nb, hs0, hw0, hrep, hm⟩ := pre_conv hmem
  have hF : Facts G g gw pl pp po sb pc M t := ⟨hrep, hal, hg, hpl, hpp, hpo, hr8, hr9, hn0, hnM, hM,
    hgb, hplb, hppb, hpob, hpc0, hpcb, hsbb, htt.1.1.1⟩
  have hn31 : n < 2 ^ 31 := by omega
  have hM0 : 0 < M := by omega
  have hK := nautyStack_lt (n := n) (by omega)
  have hcall : SysV.Call (144 + (LL t ra M n pc g gw).K)
      (Xs (LL t ra M n pc g gw) (optVals outf fr) nb (Heap ⋆ QQ nb (DnTail G pl pp po pc sb M os.out O R)))
      (LL t ra M n pc g gw).ra t := ⟨hal, hdf, hm⟩
  have hE := eventually_trans _ _ _ _ (entry_seg1 t (LL t ra M n pc g gw) _ _ _ pl pp po sb hcall rfl hK
    rfl rfl hr8) fun ⟨d, pc'⟩ ⟨hpc, hb, hbx, hdi, hsi, hdx, hcx, h8, h9⟩ => by
      simp only at hpc
      subst hpc
      exact eventually_trans _ _ _ _ (entry_seg2 t _ _ _ _ d hb hbx hdi hsi hdx hcx h8 h9 hr8 rfl hn0 hn31)
        fun ⟨d', pc''⟩ ⟨hpc', hmid⟩ => by
          simp only at hpc'
          subst hpc'
          exact entry_seg3 t _ _ _ _ d' hmid hg hM0 (by simp only [LL]; omega)
  rw [← entry53]
  refine run053 hE htt (fun ⟨d, pc'⟩ ⟨hmid, hrdi, hrax, hcase⟩ htt1 => ?_)
  obtain ⟨va, vz, vc, b, hsav, hmA⟩ := hmid.base.mem
  obtain ⟨F, hF0⟩ : ∃ F, d.dmem =⋆ CellsAt 8 g (words gw) (M * n) ⋆ F := by mfocus hmA
  have hnl : NoLoops n M gw := noLoops_of hrep
  have hrom := htt1.1.2.2.1.1
  have habs := htt1.1.2.2.1.2
  have hcont : ∀ d', Kept d d' → Eventually (step1 chunk053.toExecutable)
      (fun st => st.pc = chunk053.toExecutable.addrOf 59 + -30596 ∧
        ZPre t (LL t ra M n pc g gw) (optVals outf fr) nb
          (Heap ⋆ QQ nb (DnTail G pl pp po pc sb M os.out O R)) st.data)
      ⟨d', chunk053.toExecutable.addrOf 44⟩ := fun d' hk =>
    alloc_seg t _ _ _ _ d' (hmid.kept hk) hs0 hM0 hM
  have hfin : ∀ m, (m.pc = chunk053.toExecutable.addrOf 59 + -30596 ∧
      ZPre t (LL t ra M n pc g gw) (optVals outf fr) nb
        (Heap ⋆ QQ nb (DnTail G pl pp po pc sb M os.out O R)) m.data) → TT m.data →
      Eventually (Proc.step denseImage) (PP G g gw pl pp po sb pc M outf O R ra os t) ⟨m, os, none⟩ := by
    rintro ⟨d2, pc2⟩ ⟨hpc2, hz⟩ htt2
    simp only at hpc2
    subst hpc2
    rw [zalloc_target53]
    exact at_zalloc G g gw pl pp po sb pc M outf O R ra os t fr nb d2 hnauty hF hz htt2
  rcases hcase with ⟨hpc, hr8', hr10'⟩ | ⟨hpc, hrdx', hr8'⟩
  · simp only at hpc
    subst hpc
    exact run053 (eventually_trans _ _ _ _ (loop1 d g gw M F hF0 hrom habs hmid.rbx hnl hn31 hnM
      (n - 0) 0 d rfl hn0 (Kept.refl d) hr8' hr10' hrdi hrax)
      fun ⟨d', pc''⟩ ⟨hpc', hk⟩ => by simp only at hpc'; subst hpc'; exact hcont d' hk) htt1 hfin
  · simp only at hpc
    subst hpc
    exact run053 (eventually_trans _ _ _ _ (loop2 d g gw M F hF0 hrom habs hmid.rbx hnl hn31 hnM
      (n - 0) 0 d rfl hn0 (Kept.refl d) hrdx' hr8' hrdi hrax)
      fun ⟨d', pc''⟩ ⟨hpc', hk⟩ => by simp only at hpc'; subst hpc'; exact hcont d' hk) htt1 hfin

end Compose

end Track4.Fn.Harness.DN

