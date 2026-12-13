import Track4.Sp.Fn.Nauty.Dyn3

/-!
# `nauty()`: indices 321 to 348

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

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- **Indices 321 to 348.** -/
theorem e1 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (M p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl38 : fv .l38 = M) (hz : b .allocM = 0)
    (htc : b .tc0next = 0) (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 348 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF (setF b .firsttc p) .tc0next 0) .allocM M) ⋆
        ((frR (sp - 136)).At fv ⋆ Q))) ⟨s, A 321⟩ := by
  have h1 := nautyR.load hm .firsttc
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .firsttc hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, UInt64.toNat, hrax]
  clear_value vt; subst hvt
  have hpz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h
    have := congrArg BitVec.toNat h; simp at this; omega
  simp only [hpz, Bool.false_eq_true, ↓reduceIte]
  have hf := sep_swap hn1
  have hl := frame_load hf .l38
  rw [hl38] at hl
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h2 := nautyR.load hn1 .allocM
  rw [setF_ne _ _ (by decide), hz] at h2
  rw [show FrF.width .l38 = 4 from rfl, lo32_val M (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hc : ((st.sf != st.of) || st.zf) = false := by
    simp (config := { zetaDelta := true }) only [st, v]
    rw [cond_le32, show BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.allocM) 0))
      = 0#32 by decide]
    have e : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat).toInt = M := by
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), toInt_ofNat32 (by omega)]
    rw [e]; simp; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have h3 := nautyR.load hn1 .tc0next
  rw [setF_ne _ _ (by decide), htc] at h3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.tc0next) 0)) = 0#64
    by decide]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .tc0next hn1 hd2 (by aval) rfl
  clear hd2
  have hl2 := frame_load (sep_swap hn2) .l38
  rw [hl38] at hl2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl2 (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h4 := nautyR.load hn2 .allocM
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hn3 := nr_st .allocM hn2 hd3 (by aval) rfl
  clear hd3
  have e : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32
      (Int.ofBytes (Int.toBytes FrF.l38.width (M : Int))))).toNat).toNat).toInt = M := by
    rw [show FrF.width .l38 = 4 from rfl, lo32_val M (by omega)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), toInt_ofNat32 (by omega)]
  rw [e] at hn3
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hn3⟩
