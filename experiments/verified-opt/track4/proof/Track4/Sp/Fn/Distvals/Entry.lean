import Track4.Sp.Fn.Distvals.Frame

/-!
# `distvals`: the prologue and the exit

`pro1_spec` (the pushes, index 0 to 11), `pro2_spec` (the loads of `work4_sz`, `g->v`, `g->d`,
`g->e`, `work4` and `cmp %rdx, %rax; jbe`, taken since `n ≤ work4_sz`: the `DYNALLOC1`
reallocation at indices 18-27, 115-120 and 141-143 is not reached), `pro3_spec` (`test %ebp, %ebp;
jle`, not taken since `n > 0`: index 121 is not reached), `exit_spec` (index 106 to the `ret`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk059_layout

set_option maxRecDepth 100000 in
theorem c59a12 : chunk059.toExecutable.addrOf 12 = 0x40a891 := by decide
set_option maxRecDepth 100000 in
/-- `cmp b, a; jbe`: `a ≤ b` unsigned. -/
theorem be_cond' (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned || a - b == BitVec.zero 64) =
      decide (a.toNat ≤ b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat ≤ b.toNat
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : a.toNat = b.toNat
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

theorem dsp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem dsp24 : BitVec.ofInt 64 (Int64.toInt 24) = 24#64 := by decide
theorem dsp32 : BitVec.ofInt 64 (Int64.toInt 32) = 32#64 := by decide
set_option maxRecDepth 100000 in
theorem c59a16 : chunk059.toExecutable.addrOf 16 = 0x40a8a4 := by decide

/-- The registers at index 11. -/
structure S11 (r sg pd : BitVec 64) (n v0 : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = r - 72
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  rbx : s.regs.rbx.toBitVec = pd
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 v0
  rdi : s.regs.rdi.toBitVec = sg

/-- The registers at index 31 (after the `n ≤ work4_sz` and `n > 0` tests). -/
structure S31 (r sg pd : BitVec 64) (L : SgLoc) (n v0 : Nat) (q : Int) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = r - 72
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  rbx : s.regs.rbx.toBitVec = pd
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 v0
  r13 : s.regs.r13.toBitVec = L.v
  r14 : s.regs.r14.toBitVec = L.d
  r12 : s.regs.r12.toBitVec = L.e
  r9 : s.regs.r9.toBitVec = BitVec.ofInt 64 q

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pro1_spec (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop)
    (Q : MachineState → Prop) (vs0 : Nat → Int) (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra (DX G sg L pd D dcap qSz q Qm R))
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0)
    (hrdx : t.regs.rdx.toBitVec = pd) (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hv0 : v0 < n) (hn : n < 2 ^ 30)
    (K : ∀ vs (s : MachineData), SavedOk t vs → S11 t.regs.rsp.toBitVec sg pd n v0 s →
      (s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (DX G sg L pd D dcap qSz q Qm R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 11⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨t, chunk059.toExecutable.addrOf 0⟩ := by
  obtain ⟨F5, hF5⟩ := slot_load hm0 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have hm1 := slot_store hm0 (i := 5) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hF5 F5
  obtain ⟨F4, hF4⟩ := slot_load hm1 (i := 4) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hm2 := slot_store hm1 (i := 4) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear hF4 F4
  obtain ⟨F3, hF3⟩ := slot_load hm2 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hm3 := slot_store hm2 (i := 3) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear hF3 F3
  obtain ⟨F2, hF2⟩ := slot_load hm3 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hm4 := slot_store hm3 (i := 2) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  clear hF2 F2
  obtain ⟨F1, hF1⟩ := slot_load hm4 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  have hm5 := slot_store hm4 (i := 1) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  clear hF1 F1
  obtain ⟨F0, hF0⟩ := slot_load hm5 (i := 0) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a0; subst ha0
  have hm6 := slot_store hm5 (i := 0) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  clear hF0 F0
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd vs0 5 t.regs.r15.toBitVec.toInt) 4
      t.regs.r14.toBitVec.toInt) 3 t.regs.r13.toBitVec.toInt) 2 t.regs.r12.toBitVec.toInt) 1
      t.regs.rbp.toBitVec.toInt) 0 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 5 t.regs.r15.toBitVec.toInt) 4
      t.regs.r14.toBitVec.toInt) 3 t.regs.r13.toBitVec.toInt) 2 t.regs.r12.toBitVec.toInt) 1
      t.regs.rbp.toBitVec.toInt) 0 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  sym =>
  kstep 2
  tactic =>
  have e1 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.rcx.toNat) = BitVec.ofNat 64 n := by
    rw [ofNat32_toNat, hrcx, signExtend_ofNat32' (by omega)]
  have e2 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.rsi.toNat) = BitVec.ofNat 64 v0 := by
    rw [ofNat32_toNat, hrsi, signExtend_ofNat32' (by omega)]
  refine K vs1 _ hsav ⟨hdf, ?_, ?_, ?_, ?_, ?_, ?_⟩ hm6
  · simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  · simp (config := { zetaDelta := true }) only [e1]
  · simp (config := { zetaDelta := true }) only [e1, ofNat_toNat_bv]
  · simp (config := { zetaDelta := true }) only [hrdx]
  · simp (config := { zetaDelta := true }) only [e2]
  · simp (config := { zetaDelta := true }) only [hrdi]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 11: the loads of `work4_sz`, `g->v`, `g->d`, `g->e`, `work4`; `n ≤ work4_sz` (`jbe`
taken, so the reallocation at index 18 is not reached), `n > 0` (`jle` not taken). -/
theorem pro2_spec (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (s : MachineData) (hS : S11 r sg pd n v0 s)
    (hm6 : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd D dcap qSz q Qm R))
    (hn : n < 2 ^ 30) (hn0 : 0 < n) (hnq : (n : Int) ≤ qSz) (hq0 : 0 ≤ qSz) (hq : qSz < 2 ^ 47)
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 28⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 11⟩ := by
  obtain ⟨hdf, hrsp, hrax, hrbp, hrbx, hr15, hrdi⟩ := hS
  obtain ⟨Fa, hFa⟩ := w4sz_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFa ?_
    simp only [address_size, rip_addr, c59a12]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFa Fa
  obtain ⟨Fb, hFb⟩ := sgv_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFb ?_
    kaddr; rw [dsp8, hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFb Fb
  obtain ⟨Fb, hFb⟩ := sgd_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFb ?_
    kaddr; rw [dsp24, hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFb Fb
  obtain ⟨Fb, hFb⟩ := sge_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFb ?_
    kaddr; rw [dsp32, hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFb Fb
  obtain ⟨Fa, hFa⟩ := w4_load hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFa ?_
    simp only [address_size, rip_addr, c59a16]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFa Fa
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 n - BitVec.ofInt 64 qSz := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, hrax]
  clear_value vt; subst hvt
  have hbe := be_cond' (BitVec.ofNat 64 n) (BitVec.ofInt 64 qSz)
  have hle : (BitVec.ofNat 64 n).toNat ≤ (BitVec.ofInt 64 qSz).toNat := by
    have hq' : (BitVec.ofInt 64 qSz).toNat = qSz.toNat := by
      rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hq0 (by simp; omega)]
    have h3 : n ≤ qSz.toNat := (Int.le_toNat hq0).mpr hnq
    rw [BitVec.toNat_ofNat, hq', Nat.mod_eq_of_lt (by omega)]
    exact h3
  sym =>
  kstep 1
  tactic =>
  simp only [ofNat_toNat_bv, hrax, hbe, decide_eq_true hle, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  refine K _ ⟨hdf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ rfl
  all_goals simp (config := { zetaDelta := true }) only [hrsp, hrbp, hrbx, hr15]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 28: `test %ebp, %ebp; jle` not taken (`n > 0`). -/
theorem pro3_spec (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hn : n < 2 ^ 30) (hn0 : 0 < n)
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 31⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 28⟩ := by
  have hrbp := hS.rbp
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  sym =>
  kstep 2
  tactic =>
  rename_i vb _
  have hvb : vb = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.and_self, hrbp]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  clear_value vb; subst hvb
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  exact K _ ⟨hS.df, hS.rsp, hS.rbp, hS.rbx, hS.r15, hS.r13, hS.r14, hS.r12, hS.r9⟩ rfl
/-- Returned to `ra` (104 bytes of stack). -/
def DvDone (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret distvalsD X ra t st.data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `add $0x18, %rsp`, the six `pop`s and `ret` (index 106). -/
theorem exit_spec (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (vs : Nat → Int)
    (hsl : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72) (hdf : s.df = false)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 chunk059.toExecutable) (DvDone t X ra)
      ⟨s, chunk059.toExecutable.addrOf 106⟩ := by
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 0) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨F9, h9⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h9 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

end Track4.Sp.Fn.Distvals
