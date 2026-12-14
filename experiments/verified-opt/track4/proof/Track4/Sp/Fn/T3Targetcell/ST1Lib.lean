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

end Track3.SpTargetcell.ST1
