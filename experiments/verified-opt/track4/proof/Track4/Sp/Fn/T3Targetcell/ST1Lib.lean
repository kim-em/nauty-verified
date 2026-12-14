import Track4.Sp.Fn.T3Targetcell.Segs
import Track4.Fn.T3Targetcell.SegHLib
import Track4.Fn.T3Refine.Guard

/-!
# Helpers for `t3s_targetcell`'s short segments (agent ST1)

Congruence lemmas for `AtE`, `At`, `MapE`, `MapC`, and the stack-word loads, as the dense
iteration's `SegHLib` (agent KA).
-/

namespace Track3.SpTargetcell.ST1

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (cell8_split ofInt_ofBytes_toBytes ofInt32_toInt)

/-- `AtE` only depends on `rsp`, `df`, `rom`, memory and the callee-saved registers. -/
theorem _root_.Track3.SpTargetcell.AtE.st1_congr {t : MachineData} {P : TP} {s : St}
    {fr : Nat → Int} {d d' : MachineData}
    (h : AtE t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df)
    (hrom : d'.rom = d.rom) (hm : d'.dmem = d.dmem) (h1 : d'.regs.rbx = d.regs.rbx)
    (h2 : d'.regs.rbp = d.regs.rbp) (h3 : d'.regs.r12 = d.regs.r12)
    (h4 : d'.regs.r13 = d.regs.r13) (h5 : d'.regs.r14 = d.regs.r14)
    (h6 : d'.regs.r15 = d.regs.r15) : AtE t P s fr d' := by
  obtain ⟨a1, a2, a3, a4, s1, s2, s3, s4, s5, s6⟩ := h
  exact ⟨hr ▸ a1, hdf ▸ a2, hrom ▸ a3, hm ▸ a4,
    h1.trans s1, h2.trans s2, h3.trans s3, h4.trans s4, h5.trans s5, h6.trans s6⟩

/-- `MapE` only depends on `rdi rsi rdx rcx r8 rax`. -/
theorem _root_.Track3.SpTargetcell.MapE.st1_congr {P : TP} {d d' : MachineData} (h : MapE P d)
    (h1 : d'.regs.rdi = d.regs.rdi) (h2 : d'.regs.rsi = d.regs.rsi)
    (h3 : d'.regs.rdx = d.regs.rdx) (h4 : d'.regs.rcx = d.regs.rcx)
    (h5 : d'.regs.r8 = d.regs.r8) (h6 : d'.regs.rax = d.regs.rax) : MapE P d' :=
  ⟨h1 ▸ h.rdi, h2 ▸ h.rsi, h3 ▸ h.rdx, h4 ▸ h.rcx, h5 ▸ h.r8, h6 ▸ h.rax⟩

/-- `At` only depends on `rsp`, `df`, `rom` and memory. -/
theorem _root_.Track3.SpTargetcell.At.st1_congr {t : MachineData} {P : TP} {s : St}
    {fr : Nat → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df)
    (hrom : d'.rom = d.rom) (hm : d'.dmem = d.dmem) : At t P s fr d' :=
  ⟨hr ▸ h.rsp, hdf ▸ h.df, hrom ▸ h.rom, hm ▸ h.mem, h.fix⟩

/-- `MapC` only depends on `rdi rcx r8 r9 r10 r12 r13 r14 r15`. -/
theorem _root_.Track3.SpTargetcell.MapC.st1_congr {P : TP} {nnt i : Nat} {mx : Int} {best : Nat}
    {d d' : MachineData} (h : MapC P nnt i mx best d)
    (h1 : d'.regs.rdi = d.regs.rdi) (h2 : d'.regs.rcx = d.regs.rcx)
    (h3 : d'.regs.r8 = d.regs.r8) (h4 : d'.regs.r9 = d.regs.r9)
    (h5 : d'.regs.r10 = d.regs.r10) (h6 : d'.regs.r12 = d.regs.r12)
    (h7 : d'.regs.r13 = d.regs.r13) (h8 : d'.regs.r14 = d.regs.r14)
    (h9 : d'.regs.r15 = d.regs.r15) : MapC P nnt i mx best d' :=
  ⟨h1 ▸ h.rdi, h2 ▸ h.rcx, h3 ▸ h.r8, h4 ▸ h.r9, h5 ▸ h.r10, h6 ▸ h.r12, h7 ▸ h.r13,
    h8 ▸ h.r14, h9 ▸ h.r15⟩

/-- The low 4 bytes of the stack word of `hint` (`movslq 8(%rsp)`). -/
theorem vH_load {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 P.vH.toInt).At (P.r + 8#64)) ⋆ F := by
  have := args_get h
  simp only [ArgCells] at this
  rw [cell8_split (P.r + 8#64)] at this
  simp only [sep_assoc] at this
  exact ⟨_, this⟩

/-- `movslq 8(%rsp), %r9` is `hint`. -/
theorem hint_val {P : TP} (hP : Fx P) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 P.vH.toInt))) =
      BitVec.ofInt 64 P.hint := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, ofInt32_toInt, hP.vH]
  apply BitVec.eq_of_toInt_eq
  have h1 := hP.hintge; have h2 := hP.hintlt; have h3 := hP.nlt
  rw [Track3.Refine.toInt_sx32 (by omega) (by omega), BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

theorem sn_w1_load {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.w1)).At 0x4343f8#64) ⋆ F := by
  have := sn_get h
  simp only [SnPtrs, sep_assoc, sep_comm_l _ (cell 8 0x4343f8#64 (ptrI P.w1))] at this
  exact ⟨_, this⟩

theorem sn_w2_load {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.w2)).At 0x4343e8#64) ⋆ F := by
  have := sn_get h
  simp only [SnPtrs, sep_assoc, sep_comm_l _ (cell 8 0x4343e8#64 (ptrI P.w2))] at this
  exact ⟨_, this⟩

theorem sn_w3_load {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.w3)).At 0x4343d8#64) ⋆ F := by
  have := sn_get h
  simp only [SnPtrs, sep_assoc, sep_comm_l _ (cell 8 0x4343d8#64 (ptrI P.w3))] at this
  exact ⟨_, this⟩

theorem sn_w4_load {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.w4)).At 0x4343c8#64) ⋆ F := by
  have := sn_get h
  simp only [SnPtrs, sep_assoc, sep_comm_l _ (cell 8 0x4343c8#64 (ptrI P.w4))] at this
  exact ⟨_, this⟩

theorem ptr_val (p : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (p.toNat : Int))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `movslq` of a 32-bit `int` as a 64-bit `ofInt`. -/
theorem sx_ofInt {y : Int} (h1 : -2^31 ≤ y) (h2 : y < 2^31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 y))) = BitVec.ofInt 64 y := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [Track3.Refine.toInt_sx32 h1 h2, Track3.Targetcell.KA.toInt_ofInt64_small (by omega) (by omega)]

/-- `movq %rcx, %rax; shrq $1, %rax` value: `n / 2`. -/
theorem shr_ofNat (n : Nat) (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).ushiftRight 1 = BitVec.ofNat 64 (n / 2) := by
  show (BitVec.ofNat 64 n) >>> 1 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega), Nat.pow_one]

/-- A storeable naming of the memory after a store (as `T3Refine.State.gen_body`). -/
theorem st1_gen_body {q : Program} [Kraken.WellFormedLayout q] {Q : MachineState → Prop}
    {P : TP} {s : St} {fr : Nat → Int} (d : MachineData) (pc : Int64)
    (hP : d.dmem =⋆ Body P s fr)
    (h : ∀ m : Mem 64, (m =⋆ Body P s fr) →
      Eventually (step1 q.toExecutable) Q ⟨{ d with dmem := m }, pc⟩) :
    Eventually (step1 q.toExecutable) Q ⟨d, pc⟩ := h _ hP

end Track3.SpTargetcell.ST1
