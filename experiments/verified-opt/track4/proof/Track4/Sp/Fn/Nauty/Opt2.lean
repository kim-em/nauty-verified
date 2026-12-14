import Track4.Sp.Fn.Nauty.OptLem

/-!
# `nauty()`: indices 348 to 744

`firsttc = p` (not `NULL`, so `alloc_error` at `0x404e75`/`0x404e7a` is not reached), then
`m > alloc_m = 0`: the `tcnode` list at `tcnode0.next = NULL` is empty (the loop
`0x404390`..`0x4043bb` with its two `free` calls runs zero times), `tcnode0.next = NULL`,
`alloc_m = m`.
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

/-- nauty.c's statics after the option copies of indices 348 to 366. -/
def e2aB (b : NautyF → Int) (sb po : BitVec 64) : NautyF → Int :=
  setF (setF (setF (setF (setF (setF (setF (setF b .stats sb.toInt) .writeautoms 0) .orbits po.toInt)
    .domarkers 0) .getcanon 1) .cartesian 0) .digraph 0) .doschreier 0

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- **Indices 348 to 366**: the option copies up to `doschreier`, which is `0`, so the
`schreier_check` call (`0x404a28`..`0x404a3a`) is not reached. -/
theorem e2a (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (outf : Int)
    (fr : OptF → Int) (Q : Mem 64 → Prop) (sp sb po : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hr14 : s.regs.r14.toBitVec = optA)
    (hr12 : s.regs.r12.toBitVec = sb) (hl28 : fv .l28 = ptr po) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 366 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.rax.toBitVec.setWidth 32 = 0#32 ∧
      (st.data.dmem =⋆ nautyR.At (e2aB b sb po) ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q))))
      ⟨s, A 348⟩ := by
  have ho1 := optR.load (pull3 hm) .writeautoms
  rw [show optVals outf fr OptF.writeautoms = 0 from rfl] at ho1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq ho1 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hl := frame_load (sep_swap hm) .l28
  rw [hl28] at hl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h1 := nautyR.load hm .stats
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .stats hm hd1 (by aval) rfl
  clear hd1
  have ho2 := optR.load (pull3 hn1) .getcanon
  rw [show optVals outf fr OptF.getcanon = 1 from rfl] at ho2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho2 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h2 := nautyR.load hn1 .writeautoms
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .writeautoms hn1 hd2 (by aval) rfl
  clear hd2
  have ho3 := optR.load (pull3 hn2) .writemarkers
  rw [show optVals outf fr OptF.writemarkers = 0 from rfl] at ho3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho3 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 := nautyR.load hn2 .orbits
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hn3 := nr_st .orbits hn2 hd3 (by aval) rfl
  clear hd3
  have ho4 := optR.load (pull3 hn3) .digraph
  rw [show optVals outf fr OptF.digraph = 0 from rfl] at ho4
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho4 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h4 := nautyR.load hn3 .domarkers
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ _ _ = dm4
  have hn4 := nr_st .domarkers hn3 hd4 (by aval) rfl
  clear hd4
  have ho5 := optR.load (pull3 hn4) .cartesian
  rw [show optVals outf fr OptF.cartesian = 0 from rfl] at ho5
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho5 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h5 := nautyR.load hn4 .getcanon
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd5 : Mem.storeInt dm4 _ _ _ = dm5
  have hn5 := nr_st .getcanon hn4 hd5 (by aval) rfl
  clear hd5
  have h6 := nautyR.load hn5 .cartesian
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd6 : Mem.storeInt dm5 _ _ _ = dm6
  have hn6 := nr_st .cartesian hn5 hd6 (by aval) rfl
  clear hd6
  have ho6 := optR.load (pull3 hn6) .schreier
  rw [show optVals outf fr OptF.schreier = 0 from rfl] at ho6
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho6 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h7 := nautyR.load hn6 .digraph
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h7 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd7 : Mem.storeInt dm6 _ _ _ = dm7
  have hn7 := nr_st .digraph hn6 hd7 (by aval) rfl
  clear hd7
  have h8 := nautyR.load hn7 .doschreier
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h8 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd8 : Mem.storeInt dm7 _ _ _ = dm8
  have hn8 := nr_st .doschreier hn7 hd8 (by aval) rfl
  clear hd8
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#32 := by
    simp (config := { zetaDelta := true }) only [vt]
    decide
  clear_value vt; subst hvt
  simp only [show ((0#32) == BitVec.zero 32) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  rw [hr12, opt_st32 .writeautoms 0 rfl (by decide) (by decide),
    opt_st32 .writemarkers 0 rfl (by decide) (by decide),
    opt_st32 .getcanon 1 rfl (by decide) (by decide), opt_st32 .cartesian 0 rfl (by decide) (by decide),
    opt_st32 .digraph 0 rfl (by decide) (by decide), opt_st32 .schreier 0 rfl (by decide) (by decide),
    opt_st64 .l28 po rfl] at hn8
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by dsimp only; decide, hn8⟩
