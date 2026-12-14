import Track4.Sp.Fn.Nauty.FrontC

/-!
# `nauty()`: indices 582 to the `firstpathnode0` call (index 598)

The argument registers, `stats->errstatus = 0`, `workspace = fmptr = ws`,
`worktop = ws + 8 worksize`, `needshortprune = 0`, `invarsuclevel = NAUTY_INFINITY`,
`invsuccesses = invapplics = 0`, and the call.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem sx_small32 (k : Nat) (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 582 to 590: `rsi = ws`, `rcx = worksize`, `edx = 1`, `rdi = lab`,
`stats->errstatus = 0`, `r8 = &tcnode0`, `rax = ws + 8 worksize`, `ecx = numcells`. -/
theorem fc582 (s : MachineData) (fv : FrF → Int) (T : StatsF → Int) (Q : Mem 64 → Prop)
    (sp sb ws : BitVec 64) (M nc : Nat)
    (hm : s.dmem =⋆ (frR (sp - 136)).At fv ⋆ ((statsR sb).At T ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hl30 : BitVec.ofInt 64 (fv .l30) = ws)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (2 * wsPairs * M))
    (hr13 : s.regs.r13.toBitVec = sb)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 nc) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 590 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.rsi.toBitVec = ws ∧
      st.data.regs.rax.toBitVec = ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M)) ∧
      st.data.regs.rdx.toBitVec = 1#64 ∧ st.data.regs.rdi = s.regs.rbp ∧
      st.data.regs.r8.toBitVec = 0x4341d0#64 ∧
      st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 nc ∧
      (st.data.dmem =⋆ (frR (sp - 136)).At fv ⋆ ((statsR sb).At (setF T .errstatus 0) ⋆ Q)))
      ⟨s, A 582⟩ := by
  have hl := frame_load hm .l30
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show FrF.width .l30 = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hl30]
  have ecx : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rcx.toNat) = BitVec.ofNat 64 (1000 * M) := by
    have : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 (1000 * M) := by
      rw [← hrcx]; apply BitVec.eq_of_toNat_eq; simp
    rw [this]
    exact sx_small32 _ (by omega)
  sym =>
  kstep 3
  tactic =>
  simp only [ecx]
  have hs := (statsR sb).load (sep_swap hm) .errstatus
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hs (by simp only [statsR, StatsF.off]; naddrs hr13)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hm1 := fb_st .errstatus (sep_swap hm) hd1 (by simp only [StatsF.off]; naddrs hr13) rfl
  clear hd1
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Int.mul_one, ofInt_disp_zero]
  have eL : BitVec.ofInt 64 ((BitVec.ofNat 64 (1000 * M)).toInt * ((8 : Nat) : Int)) =
      BitVec.ofNat 64 (8 * (1000 * M)) := by
    rw [toInt_ofNat64 (by omega), ← Int.natCast_mul, BitVec.ofInt_natCast, Nat.mul_comm]
  simp only [eL]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    sep_swap hm1⟩
  show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r12.toNat)) = _
  rw [← hr12]; apply BitVec.eq_of_toNat_eq; simp

/-- nauty.c's statics after indices 590 to 597. -/
abbrev fcB (B : NautyF → Int) (ws wt : BitVec 64) : NautyF → Int :=
  setF (setF (setF (setF (setF (setF (setF B .workspace ws.toInt) .fmptr ws.toInt) .worktop wt.toInt)
    .needshortprune 0) .invarsuclevel 2000000002) .invsuccesses 0) .invapplics 0

set_option maxHeartbeats 1000000 in
/-- Indices 590 to 598: the static stores. -/
theorem fc590 (s : MachineData) (B : NautyF → Int) (W : Mem 64 → Prop) (ws wt : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At B ⋆ W) (hrsi : s.regs.rsi.toBitVec = ws)
    (hrax : s.regs.rax.toBitVec = wt) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 598 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.rsi = s.regs.rbx ∧ st.data.regs.rdi = s.regs.rdi ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
      (st.data.dmem =⋆ nautyR.At (fcB B ws wt) ⋆ W)) ⟨s, A 590⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm .workspace) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hm1 := nr_st .workspace hm hd1 (by aval) rfl
  clear hd1
  rw [hrsi] at hm1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm1 .fmptr) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hm2 := nr_st .fmptr hm1 hd2 (by aval) rfl
  clear hd2
  rw [hrsi] at hm2
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm2 .worktop) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hm3 := nr_st .worktop hm2 hd3 (by aval) rfl
  clear hd3
  rw [hrax] at hm3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm3 .needshortprune) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ _ _ = dm4
  have hm4 := nr_st .needshortprune hm3 hd4 (by aval) rfl
  clear hd4
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm4 .invarsuclevel) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd5 : Mem.storeInt dm4 _ _ _ = dm5
  have hm5 := nr_st .invarsuclevel hm4 hd5 (by aval) rfl
  clear hd5
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm5 .invsuccesses) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd6 : Mem.storeInt dm5 _ _ _ = dm6
  have hm6 := nr_st .invsuccesses hm5 hd6 (by aval) rfl
  clear hd6
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm6 .invapplics) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd7 : Mem.storeInt dm6 _ _ _ = dm7
  have hm7 := nr_st .invapplics hm6 hd7 (by aval) rfl
  clear hd7
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hm7⟩

set_option maxHeartbeats 1000000 in
/-- Index 598: the call `firstpathnode0(lab, ptn, 1, numcells, &tcnode0)`. -/
theorem fc598 (s : MachineData) (W : Mem 64 → Prop) (sp : BitVec 64)
    (hm : s.dmem =⋆ Owned 8 (sp - 144) ⋆ W) (hsp : s.regs.rsp.toBitVec = sp - 136) :
    Eventually (step1 chunk025.toExecutable) (fun st =>
      st.pc = Track4.Sp.NautyState.sparseFirstpathnode0 ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdi = s.regs.rdi ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8 = s.regs.r8 ∧
      (st.data.dmem =⋆ RetCell (A 599) (sp - 144) ⋆ W)) ⟨s, A 598⟩ := by
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ (A 599).toBitVec.toInt
  refine .done _ ⟨by rw [Track4.Sp.Search.entry_firstpathnode0]; aval, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hst⟩

end

end Track4.Sp.Fn.NautyBody
