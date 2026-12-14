import Track4.Sp.Fn.Doref.Slots

/-!
# `doref`: `(*refproc)(g, lab, ptn, level, numcells, invar, active, code, M, n)`

`L4074e5` (index 61) to the indirect `call *0xc8(%rsp)` (`0x40756e`): the six register arguments
and the four stack arguments `active`, `code`, `m`, `n`, then the call through the stack argument
`refproc` (`r + 32`).

* `seg_ref`: up to `refproc`'s entry, with the return address `refRet` at `r - 176`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState

section Ref
attribute [local instance] chunk042_layout

/-- At `refproc`'s entry, from `doref`'s body state `s` at `L4074e5`: the register arguments
(`g`, `lab`, `ptn`, `level`, `numcells`, `invar` from the locals and `r14`, `r13`, the stack
argument), the return address `refRet` and the stack arguments `active`, `code`, `m`, `n` in the
slots `vs' 0 … vs' 4`. -/
def RefAt (P : DP) (s : MachineData) (vs ws : Nat → Int) (X : Mem 64 → Prop)
    (st : MachineState) : Prop :=
  st.pc = Int64.ofBitVec (BitVec.ofInt 64 P.rp) ∧ st.data.regs.rsp.toBitVec = P.r - 176 ∧
  st.data.df = s.df ∧ st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
  st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
  st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (vs 8) ∧
  st.data.regs.rsi.toBitVec = BitVec.ofInt 64 (vs 6) ∧
  st.data.regs.rdx.toBitVec = s.regs.r14.toBitVec ∧
  st.data.regs.rcx.toBitVec.setWidth 32 = s.regs.r13.toBitVec.setWidth 32 ∧
  st.data.regs.r8.toBitVec = BitVec.ofInt 64 (vs 7) ∧ st.data.regs.r9.toBitVec = P.pcnt ∧
  ∃ vs' : Nat → Int, (∀ i, 5 ≤ i → vs' i = vs i) ∧ vs' 0 = refRet.toBitVec.toInt ∧
    vs' 1 = s.regs.r15.toBitVec.toInt ∧ vs' 2 = (BitVec.ofInt 64 (ptr P.pcode)).toInt ∧
    (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 P.M ∧ vs' 3 = c.toInt) ∧
    (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 P.n ∧ vs' 4 = c.toInt) ∧
    (st.data.dmem =⋆ Body P vs' ws X)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`L4074e5` to `refproc`'s entry.** -/
theorem seg_ref (P : DP) (s : MachineData) (vs ws : Nat → Int) (X : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = P.r - 136) (hm : s.dmem =⋆ Body P vs ws X) :
    Eventually (step1 chunk042.toExecutable) (RefAt P s vs ws X)
      ⟨s, chunk042.toExecutable.addrOf 61⟩ := by
  obtain ⟨bn, Fn, hbn, hbnv, hn'⟩ := int_slot hm 15 (P.r + 88) P.n (by decide) rfl
  obtain ⟨F4, h4⟩ := vs_load hm (i := 4) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at hn' (by daddr)
  case h_len => exact hbn
  kstep 3
  case h_mem => tactic => exact sep_at h4 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (P.r - 176) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value a4; subst ha4
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨v4, hm1, hv4⟩ : ∃ v4, (dm1 =⋆ Body P (upd vs 4 v4) ws X) ∧
      v4 = (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bn))).toInt :=
    ⟨_, by rw [← hA]; exact vs_store hm (i := 4) (by omega) _,
      by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  clear hA h4 F4
  -- `mov 0xe0(%rsp), %eax; push %rax` (`m`)
  obtain ⟨bM, FM, hbM, hbMv, hM'⟩ := int_slot hm1 14 (P.r + 80) P.M (by decide) rfl
  obtain ⟨F3, h3⟩ := vs_load hm1 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at hM' (by daddr)
  case h_len => exact hbM
  kstep 1
  case h_mem => tactic => exact sep_at h3 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (P.r - 176) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  generalize hA : Mem.storeInt dm1 _ 8 _ = dm2
  obtain ⟨v3, hm2, hv3⟩ : ∃ v3, (dm2 =⋆ Body P (upd (upd vs 4 v4) 3 v3) ws X) ∧
      v3 = (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bM))).toInt :=
    ⟨_, by rw [← hA]; exact vs_store hm1 (i := 3) (by omega) _,
      by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  clear hA h3 F3 hM' FM
  -- `push 0xb0(%rsp)` (`code`)
  have hcode := cell_slot hm2 8 (P.r + 24) (ptr P.pcode) (by decide) rfl
  obtain ⟨F2, h2⟩ := vs_load hm2 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at hcode (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic => exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (P.r - 176) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  generalize hA : Mem.storeInt dm2 _ 8 _ = dm3
  obtain ⟨v2, hm3, hv2⟩ : ∃ v2, (dm3 =⋆ Body P (upd (upd (upd vs 4 v4) 3 v3) 2 v2) ws X) ∧
      v2 = (BitVec.ofInt 64 (ptr P.pcode)).toInt :=
    ⟨_, by rw [← hA]; exact vs_store hm2 (i := 2) (by omega) _, by rw [ofInt_bytes8]⟩
  clear hA h2 F2 hcode
  -- `push %r15` (`active`)
  obtain ⟨F1, h1⟩ := vs_load hm3 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at h1 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (P.r - 176) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  generalize hA : Mem.storeInt dm3 _ 8 _ = dm4
  obtain ⟨v1, hm4, hv1⟩ : ∃ v1,
      (dm4 =⋆ Body P (upd (upd (upd (upd vs 4 v4) 3 v3) 2 v2) 1 v1) ws X) ∧
      v1 = s.regs.r15.toBitVec.toInt :=
    ⟨_, by rw [← hA]; exact vs_store hm3 (i := 1) (by omega) _,
      by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_u64]⟩
  clear hA h1 F1
  -- the register arguments and `call *0xc8(%rsp)`
  obtain ⟨F7, h7⟩ := vs_load hm4 (i := 7) (by omega)
  have hcnt := cell_slot hm4 6 (P.r + 8) (ptr P.pcnt) (by decide) rfl
  obtain ⟨F6, h6⟩ := vs_load hm4 (i := 6) (by omega)
  obtain ⟨F8, h8⟩ := vs_load hm4 (i := 8) (by omega)
  have hrp := cell_slot hm4 9 (P.r + 32) P.rp (by decide) rfl
  obtain ⟨F0, h0⟩ := vs_load hm4 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at h7 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at hcnt (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at h6 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at h8 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic => exact sep_at hrp (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic => exact sep_at h0 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = cellAddr 8 (P.r - 176) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a0; subst ha0
  refine .done _ ⟨by
      show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 P.rp))) = _
      rw [ofInt_bytes8], by simp only [cellAddr]; bv_omega, rfl, rfl, rfl, rfl, rfl,
    rfl, by simp [upd, ofInt_bytes8], by simp [upd, ofInt_bytes8], rfl, ?_, ?_, ?_, _, ?_, ?_, ?_,
    ?_, ?_, ?_, vs_store hm4 (i := 0) (by omega) _⟩
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r13.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, ofNat32_toNat]
  · simp only [upd, ofInt_bytes8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.pcnt.toNat : Int))) = _
    rw [ofInt_bytes8, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro i hi
    have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 := by omega
    simp [upd, this]
  · simp [upd]
  · simp [upd, hv1]
  · simp [upd, hv2]
  · exact ⟨BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bM)), by rw [setWidth_setWidth32, hbMv], by simp [upd, hv3]⟩
  · exact ⟨BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bn)), by rw [setWidth_setWidth32, hbnv], by simp [upd, hv4]⟩

end Ref

end Track4.Sp.Fn.Doref
