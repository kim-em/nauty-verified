import Track4.Sp.Fn.IsautomSgBase

/-!
# `isautom_sg`: the segments of chunk 53

Each lemma runs a straight piece of `isautom_sg` (chunk 53, its own layout at `0x409a80`) under
`step1`, from a register/memory description to the next stop (a call, the loop head, a return).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk053_layout

/-- The saved registers in the frame's slots 9..14. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 9 = t.regs.rbx.toBitVec.toInt ∧ vs 10 = t.regs.rbp.toBitVec.toInt ∧
  vs 11 = t.regs.r12.toBitVec.toInt ∧ vs 12 = t.regs.r13.toBitVec.toInt ∧
  vs 13 = t.regs.r14.toBitVec.toInt ∧ vs 14 = t.regs.r15.toBitVec.toInt

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 9)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 10)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 11)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 12)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 13)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 14)))) = t.regs.r15 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h
  rw [h4, h5, h6, h7, h8, h9]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩

/-- Returned to `ra` (152 bytes of stack) with `eax` the boolean `res`. -/
def IsoDone (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (res : Bool)
    (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 152 X ra t st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = (if res then 1#32 else 0#32)

section Exits
variable (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (vs : Nat → Int)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `add $0x48, %rsp; mov $1, %eax`, the six `pop`s and `ret` (index 113). -/
theorem exit1_spec (hsl : SavedOk t vs) (res : Bool) (hres : res = true) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 chunk053.toExecutable) (IsoDone t X ra res)
      ⟨s, chunk053.toExecutable.addrOf 113⟩ := by
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 9) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 10) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 11) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 12) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 13) (by omega)
  obtain ⟨F9, h9⟩ := slot_load hmem (i := 14) (by omega)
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
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · subst hres; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `add $0x48, %rsp; xor %eax, %eax`, the six `pop`s and `ret` (index 93). -/
theorem exit0_spec (hsl : SavedOk t vs) (res : Bool) (hres : res = false) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 chunk053.toExecutable) (IsoDone t X ra res)
      ⟨s, chunk053.toExecutable.addrOf 93⟩ := by
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 9) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 10) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 11) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 12) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 13) (by omega)
  obtain ⟨F9, h9⟩ := slot_load hmem (i := 14) (by omega)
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
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · subst hres; simp (config := { zetaDelta := true })

end Exits


/-! ## The prologue -/

/-- At index 11, after the pushes and `sub $0x48, %rsp`. -/
structure P11 (t : MachineData) (sg pp : BitVec 64) (n : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rdi : s.regs.rdi.toBitVec = sg
  rbp : s.regs.rbp.toBitVec = pp
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = 0#64

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The six pushes, `movslq %r8d, %r15`, `mov %edx, %r12d`, `mov %rsi, %rbp`, `mov %r15, %rbx`,
`sub $0x48, %rsp`. -/
theorem pro1_spec (t : MachineData) (ra : Int64) (X : Mem 64 → Prop) (sg pp : BitVec 64) (n : Nat)
    (Q : MachineState → Prop) (vs0 : Nat → Int) (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra X)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 30)
    (K : ∀ vs (s : MachineData), SavedOk t vs → P11 t sg pp n s →
      (s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) →
      Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 11⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨t, chunk053.toExecutable.addrOf 0⟩ := by
  obtain ⟨F14, hF14⟩ := slot_load hm0 (i := 14) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF14 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a14
  have ha14 : a14 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 14 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a14; subst ha14
  have hm1 := slot_store hm0 (i := 14) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hF14 F14
  obtain ⟨F13, hF13⟩ := slot_load hm1 (i := 13) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF13 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a13
  have ha13 : a13 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 13 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a13; subst ha13
  have hm2 := slot_store hm1 (i := 13) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear hF13 F13
  obtain ⟨F12, hF12⟩ := slot_load hm2 (i := 12) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF12 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a12
  have ha12 : a12 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 12 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a12; subst ha12
  have hm3 := slot_store hm2 (i := 12) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear hF12 F12
  obtain ⟨F11, hF11⟩ := slot_load hm3 (i := 11) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF11 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a11
  have ha11 : a11 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 11 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a11; subst ha11
  have hm4 := slot_store hm3 (i := 11) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  clear hF11 F11
  obtain ⟨F10, hF10⟩ := slot_load hm4 (i := 10) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF10 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a10
  have ha10 : a10 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 10 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a10; subst ha10
  have hm5 := slot_store hm4 (i := 10) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  clear hF10 F10
  obtain ⟨F9, hF9⟩ := slot_load hm5 (i := 9) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF9 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a9
  have ha9 : a9 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 9 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a9; subst ha9
  have hm6 := slot_store hm5 (i := 9) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  clear hF9 F9
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd vs0 14 t.regs.r15.toBitVec.toInt) 13
      t.regs.r14.toBitVec.toInt) 12 t.regs.r13.toBitVec.toInt) 11 t.regs.r12.toBitVec.toInt) 10
      t.regs.rbp.toBitVec.toInt) 9 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 14 t.regs.r15.toBitVec.toInt) 13
      t.regs.r14.toBitVec.toInt) 12 t.regs.r13.toBitVec.toInt) 11 t.regs.r12.toBitVec.toInt) 10
      t.regs.rbp.toBitVec.toInt) 9 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  sym =>
  kstep 2
  tactic =>
  have h15 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.r8.toNat) = BitVec.ofNat 64 n := by
    rw [ofNat32_toNat, hr8, signExtend_ofNat32' (by omega)]
  refine K vs1 _ hsav ⟨hdf, ?_, hrdi, hrsi, h15, ?_, ?_⟩ hm6
  · simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  · simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, h15]
  · simp (config := { zetaDelta := true }) only [ofNat32_toNat, hrdx]; rfl


set_option maxRecDepth 100000 in
theorem c53a12 : chunk053.toExecutable.addrOf 12 = 0x409aa1 := by decide
set_option maxRecDepth 100000 in
theorem c53a16 : chunk053.toExecutable.addrOf 16 = 0x409ab4 := by decide

theorem dsp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem dsp16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide
theorem dsp24 : BitVec.ofInt 64 (Int64.toInt 24) = 24#64 := by decide
theorem dsp32 : BitVec.ofInt 64 (Int64.toInt 32) = 32#64 := by decide
theorem dsp40 : BitVec.ofInt 64 (Int64.toInt 40) = 40#64 := by decide
theorem dsp48 : BitVec.ofInt 64 (Int64.toInt 48) = 48#64 := by decide
theorem dsp56 : BitVec.ofInt 64 (Int64.toInt 56) = 56#64 := by decide

/-- Normalise an address. -/
macro "saddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
  ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, dsp8, dsp16, dsp24, dsp32, dsp40, dsp48, dsp56,
  cellAddr]))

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

theorem beq_zero_ofNat {c : Nat} (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c == BitVec.zero 64) = decide (c = 0) := by
  by_cases h : c = 0
  · subst h; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this; simp at this; omega

theorem ptr_bv (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, ofNat_toNat_bv]

/-- The registers from index 20 on (before `vmark1` is reloaded). -/
structure PR (t : MachineData) (pp : BitVec 64) (n : Nat) (L : SgLoc) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rbp : s.regs.rbp.toBitVec = pp
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = 0#64
  r14 : s.regs.r14.toBitVec = L.v
  r10 : s.regs.r10.toBitVec = L.d
  rcx : s.regs.rcx.toBitVec = L.e

section Pro2
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 11: load `vmark1_sz`, `g->v`, `g->d`, `g->e`, `vmark1`; `preparemarks1(n)`'s test. -/
theorem pro2_spec (Q : MachineState → Prop) (b : NausparseF → Int) (MK ST : Mem 64 → Prop)
    (vs : Nat → Int) (s : MachineData) (hP : P11 t sg pp n s)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (IsoX G sg L pp perm b MK ST Z))
    (hcap : 0 ≤ b .vmark1Sz) (hcap' : b .vmark1Sz < 2 ^ 63) (hn : n < 2 ^ 30)
    (K34 : ∀ s', PR t pp n L s' → s'.regs.r9.toBitVec = BitVec.ofNat 64 (b .vmark1Sz).toNat →
      n ≤ (b .vmark1Sz).toNat → s'.dmem = s.dmem →
      Eventually (step1 chunk053.toExecutable) Q ⟨s', chunk053.toExecutable.addrOf 34⟩)
    (K20 : ∀ s', PR t pp n L s' → (b .vmark1Sz).toNat < n → s'.dmem = s.dmem →
      Eventually (step1 chunk053.toExecutable) Q ⟨s', chunk053.toExecutable.addrOf 20⟩)
    (KF : ∀ s', PR t pp n L s' → (b .vmark1Sz).toNat < n → s'.dmem = s.dmem →
      Eventually (step1 chunk053.toExecutable) Q ⟨s', chunk053.toExecutable.addrOf 143⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 11⟩ := by
  obtain ⟨F0, h0⟩ := ns_load hmem .vmark1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp only [address_size, rip_addr, c53a12]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0 F0
  obtain ⟨F1, h1⟩ := sgv_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    saddr; rw [hP.rdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  obtain ⟨F2, h2⟩ := sgd_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    saddr; rw [hP.rdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h2 F2
  obtain ⟨F3, h3⟩ := sge_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    saddr; rw [hP.rdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  obtain ⟨F4, h4⟩ := ns_load hmem .vmark1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    simp only [address_size, rip_addr, c53a16]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h4 F4
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 1
  tactic =>
  have hcapn : BitVec.ofInt 64 (b .vmark1Sz) = BitVec.ofNat 64 (b .vmark1Sz).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 n - BitVec.ofNat 64 (b .vmark1Sz).toNat := by
    simp (config := { zetaDelta := true }) only [hP.r15, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn]
  clear_value vt; subst hvt
  have hcn : (BitVec.ofNat 64 (b .vmark1Sz).toNat).toNat = (b .vmark1Sz).toNat := by
    rw [BitVec.toNat_ofNat]; omega
  have hnn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hP.r15, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn, be_cond', hnn, hcn]
  by_cases hle : n ≤ (b .vmark1Sz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K34 _ ⟨hP.df, hP.rsp, hP.rbp, hP.r15, hP.rbx, hP.r12, ptr_bv _, ptr_bv _, ptr_bv _⟩ rfl
      hle rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    sym =>
    kstep 1
    tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 64 (b .vmark1Sz).toNat := by
      simp (config := { zetaDelta := true }) only [BitVec.and_self, ofNat_toNat_bv,
        Nat.shiftRight_zero]
    clear_value vt; subst hvt
    sym =>
    kstep 1
    tactic =>
    rw [beq_zero_ofNat (by omega)]
    by_cases hz : (b .vmark1Sz).toNat = 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      exact K20 _ ⟨hP.df, hP.rsp, hP.rbp, hP.r15, hP.rbx, hP.r12, ptr_bv _, ptr_bv _, ptr_bv _⟩
        (by omega) rfl
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      exact KF _ ⟨hP.df, hP.rsp, hP.rbp, hP.r15, hP.rbx, hP.r12, ptr_bv _, ptr_bv _, ptr_bv _⟩
        (by omega) rfl

end Pro2

/-! ## `preparemarks1(n)`'s reallocation -/

/-- The registers kept across the calls of the reallocation. -/
structure ZR (t : MachineData) (pp : BitVec 64) (n : Nat) (L : SgLoc) (d : Nat)
    (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 d
  rbp : s.regs.rbp.toBitVec = pp
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = 0#64
  r14 : s.regs.r14.toBitVec = L.v

set_option maxRecDepth 100000 in
theorem c53a25 : chunk053.toExecutable.addrOf 25 = 0x409ad7 := by decide

section Realloc
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop)

/-- At the call to `nauty_zalloc(2 n)`. -/
def ZCall (b : NausparseF → Int) (MK ST : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 26 + -31340 ∧ ∃ vs, SavedOk t vs ∧
    vs 1 = L.d.toInt ∧ vs 2 = L.e.toInt ∧ ZR t pp n L 128 st.data ∧ st.data.regs.rdi.toNat = 2 * n ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk053.toExecutable.addrOf 26) vs ra
      (IsoX G sg L pp perm (setF b .vmark1Sz n) MK ST Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409ac2: lea (%r15,%r15), %rdi`, spill `e`, `d`, `vmark1_sz = n`, `call nauty_zalloc`. -/
theorem za_spec (b : NausparseF → Int) (MK ST : Mem 64 → Prop) (vs : Nat → Int)
    (hsv : SavedOk t vs) (s : MachineData) (hR : PR t pp n L s) (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (IsoX G sg L pp perm b MK ST Z)) :
    Eventually (step1 chunk053.toExecutable) (ZCall t ra G sg L pp perm Z b MK ST)
      ⟨s, chunk053.toExecutable.addrOf 20⟩ := by
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := slot_store hmem (i := 2) (by omega) (a := s.regs.rsp.toBitVec + 16#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.rcx.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 16#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h2 F2 hmem
  obtain ⟨F1, h1⟩ := slot_load hm1 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm2 := slot_store hm1 (i := 1) (by omega) (a := s.regs.rsp.toBitVec + 8#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.r10.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 8#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear h1 F1 hm1
  obtain ⟨F3, h3⟩ := ns_load hm2 .vmark1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr, c53a25]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm3 := ns_store hm2 .vmark1Sz s.regs.r15.toBitVec.toInt
  rw [storeInt_congr (a' := nausparseR.addr .vmark1Sz) _ _ (by
    simp only [address_size, rip_addr, c53a25]; decide)]
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear h3 F3 hm2
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm3)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 128 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hm3 (chunk053.toExecutable.addrOf 26)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  rw [hR.r15, toInt_ofNat64 (by omega)] at hm4
  refine .done _ ⟨rfl, _, ?_, ?_, ?_, ⟨hR.df, ?_, hR.rbp, hR.r15, hR.rbx, hR.r12, hR.r14⟩, ?_, hm4⟩
  · obtain ⟨h9, h10, h11, h12, h13, h14⟩ := hsv
    exact ⟨by simp [upd, h9], by simp [upd, h10], by simp [upd, h11], by simp [upd, h12],
      by simp [upd, h13], by simp [upd, h14]⟩
  · simp [upd, hR.r10]
  · simp [upd, hR.rcx]
  · show t.regs.rsp.toBitVec - 128 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128; rfl
  · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, hR.r15,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero]
    show (BitVec.ofNat 64 n + BitVec.ofInt 64 ((BitVec.ofNat 64 n).toInt * ((1 : Nat) : Int))).toNat = 2 * n
    rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- At the call to `free(vmark1)`. -/
def FCall (b : NausparseF → Int) (MK ST : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 147 + -32263 ∧ ∃ vs, SavedOk t vs ∧
    vs 1 = L.d.toInt ∧ vs 2 = L.e.toInt ∧ ZR t pp n L 128 st.data ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk053.toExecutable.addrOf 147) vs ra
      (IsoX G sg L pp perm b MK ST Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409c68`: spill `e`, `d`, `call free`. -/
theorem fcall_spec (b : NausparseF → Int) (MK ST : Mem 64 → Prop) (vs : Nat → Int)
    (hsv : SavedOk t vs) (s : MachineData) (hR : PR t pp n L s)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (IsoX G sg L pp perm b MK ST Z)) :
    Eventually (step1 chunk053.toExecutable) (FCall t ra G sg L pp perm Z b MK ST)
      ⟨s, chunk053.toExecutable.addrOf 143⟩ := by
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm1 := slot_store hmem (i := 2) (by omega) (a := s.regs.rsp.toBitVec + 16#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.rcx.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 16#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear h2 F2 hmem
  obtain ⟨F1, h1⟩ := slot_load hm1 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm2 := slot_store hm1 (i := 1) (by omega) (a := s.regs.rsp.toBitVec + 8#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.r10.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 8#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear h1 F1 hm1
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm2)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 128 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hm2 (chunk053.toExecutable.addrOf 147)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  refine .done _ ⟨rfl, _, ?_, ?_, ?_, ⟨hR.df, ?_, hR.rbp, hR.r15, hR.rbx, hR.r12, hR.r14⟩, hm4⟩
  · obtain ⟨h9, h10, h11, h12, h13, h14⟩ := hsv
    exact ⟨by simp [upd, h9], by simp [upd, h10], by simp [upd, h11], by simp [upd, h12],
      by simp [upd, h13], by simp [upd, h14]⟩
  · simp [upd, hR.r10]
  · simp [upd, hR.rcx]
  · show t.regs.rsp.toBitVec - 128 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free`: reload `e`, `d`; `jmp L409ac2`, then `za_spec`. -/
theorem fb_spec (b : NausparseF → Int) (MK ST : Mem 64 → Prop) (vs : Nat → Int)
    (hsv : SavedOk t vs) (h1 : vs 1 = L.d.toInt) (h2 : vs 2 = L.e.toInt) (s : MachineData)
    (hR : ZR t pp n L 120 s) (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (IsoX G sg L pp perm b MK ST Z)) :
    Eventually (step1 chunk053.toExecutable) (ZCall t ra G sg L pp perm Z b MK ST)
      ⟨s, chunk053.toExecutable.addrOf 147⟩ := by
  obtain ⟨F2, h2'⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F1, h1'⟩ := slot_load hmem (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rw [h1, h2, ofInt_ofBytes_toBytes 64 8 rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt,
    BitVec.ofInt_toInt]
  exact za_spec t ra G sg L pp perm Z b MK ST vs hsv _
    ⟨hR.df, by simp only [hR.rsp]; rfl, hR.rbp, hR.r15, hR.rbx, hR.r12, hR.r14, rfl, rfl⟩ hn hmem

set_option maxRecDepth 100000 in
theorem c53a30 : chunk053.toExecutable.addrOf 30 = 0x409af0 := by decide
set_option maxRecDepth 100000 in
theorem c53a34 : chunk053.toExecutable.addrOf 34 = 0x409b05 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` with `p`: reload `d`, `e`; `vmark1 = p` (not `NULL`: no
`alloc_error`); `vmark1_val = 32000`; `r9 = n`. -/
theorem zb_spec (Q : MachineState → Prop) (b : NausparseF → Int) (ST0 : Int) (vs : Nat → Int)
    (hsv : SavedOk t vs) (h1 : vs 1 = L.d.toInt) (h2 : vs 2 = L.e.toInt) (s : MachineData)
    (hR : ZR t pp n L 120 s) (hn : n < 2 ^ 30) (p : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p + 2 * n ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (IsoX G sg L pp perm b
      (CellsAt 2 (BitVec.ofNat 64 p) (fun _ => 0) n) (cell 2 vmark1ValA ST0) Z))
    (K : ∀ s', PR t pp n L s' → s'.regs.r9.toBitVec = BitVec.ofNat 64 n →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (IsoX G sg L pp perm (setF b .vmark1 (p : Int))
        (CellsAt 2 (BitVec.ofNat 64 p) (fun _ => 0) n) (cell 2 vmark1ValA 32000) Z)) →
      Eventually (step1 chunk053.toExecutable) Q ⟨s', chunk053.toExecutable.addrOf 34⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 26⟩ := by
  obtain ⟨F2, h2'⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F1, h1'⟩ := slot_load hmem (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  clear h1' h2' F1 F2
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [hrax, BitVec.and_self, ofNat_toNat_bv,
      Nat.shiftRight_zero, ofNat_toNat_u64]
  clear_value vt; subst hvt
  obtain ⟨F3, h3⟩ := ns_load hmem .vmark1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr, c53a30]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm3 := ns_store hmem .vmark1 s.regs.rax.toBitVec.toInt
  rw [storeInt_congr (a' := nausparseR.addr .vmark1) _ _ (by
    simp only [address_size, rip_addr, c53a30]; decide)]
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear h3 F3 hmem
  rw [hrax, toInt_ofNat64 (by omega)] at hm3
  sym =>
  kstep 1
  tactic =>
  rw [beq_zero_ofNat (by omega)]
  simp only [show p ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  obtain ⟨F4, h4⟩ := st_load hm3
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    simp only [address_size, rip_addr, c53a34]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm4 := st_store hm3 32000
  rw [storeInt_congr (a' := vmark1ValA) _ _ (by
    simp only [address_size, rip_addr, c53a34]; decide)]
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  clear h4 F4 hm3
  rw [h1, h2, ofInt_ofBytes_toBytes 64 8 rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt,
    BitVec.ofInt_toInt]
  exact K _ ⟨hR.df, by simp only [hR.rsp]; rfl, hR.rbp, hR.r15, hR.rbx, hR.r12, hR.r14, rfl, rfl⟩
    hR.r15 hm4

end Realloc

/-! ## The loop over `i` -/

/-- The registers at the loop head for row `c`, with stamp `st` in `%dx`. -/
structure HRegs (t : MachineData) (pp : BitVec 64) (n : Nat) (L : SgLoc) (mp : BitVec 64)
    (c st : Nat) (val0 : Int) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rbp : s.regs.rbp.toBitVec = pp
  r10 : s.regs.r10.toBitVec = L.d
  rcx : s.regs.rcx.toBitVec = L.e
  r9 : s.regs.r9.toBitVec = L.v
  rdi : s.regs.rdi.toBitVec = mp
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 st
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c
  r15 : s.regs.r15.toBitVec.setWidth 8 = 0#8
  flag : s.regs.rsi.toBitVec.setWidth 8 = 0#8 → (st : Int) = val0

/-- The marks: stamp in `[1, 32000]`, every mark in `[0, st]`. -/
structure MOk (cap st : Nat) (mk : Nat → Int) : Prop where
  st1 : 1 ≤ st
  st2 : st ≤ 32000
  bd : ∀ i < cap, 0 ≤ mk i ∧ mk i ≤ st

open Hex.GraphIso.Nauty.Sparse (RowOk Image isautom_rows) in
/-- The rows below `c` that `perm` moves pass. -/
def RowsOk {n : Nat} (G : Hex.SparseGraph n) (perm : Array Nat) (c : Nat) : Prop :=
  ∀ v < c, perm[v]! ≠ v → RowOk (.ofGraph G) perm v

section Loop
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)

/-- The final memory: some stamp and marks with `MarksAt`'s bounds. -/
def XF : Mem 64 → Prop := fun m => ∃ (val : Nat) (mk : Nat → Int),
  MOk (b .vmark1Sz).toNat val mk ∧
    IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
      (cell 2 vmark1ValA val) Z m

/-- The facts the loop keeps about the statics and the frame slots. -/
structure LOk (vs : Nat → Int) : Prop where
  sv : SavedOk t vs
  s1 : vs 1 = ((b .vmark1Sz).toNat : Int)
  s2 : vs 2 = ((2 * (b .vmark1Sz).toNat : Nat) : Int)
  ncap : n ≤ (b .vmark1Sz).toNat
  mp0 : 0 ≤ b .vmark1
  mpb : (b .vmark1).toNat + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47
  n0 : 0 < n
  nlt : n < 2 ^ 30
  perm : ∀ x < n, perm[x]! < n
  bnd : SgBounds sg L n G.neighbors.size

/-- The loop head for row `c`. -/
def Head (c : Nat) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 50 ∧ ∃ (vs : Nat → Int) (stp : Nat) (val0 : Nat) (mk : Nat → Int),
    LOk t G sg L perm b vs ∧
    HRegs t pp n L (BitVec.ofInt 64 (b .vmark1)) c stp val0 st.data ∧
    MOk (b .vmark1Sz).toNat stp mk ∧ 1 ≤ val0 ∧ val0 ≤ 32000 ∧ c < n ∧ RowsOk G perm c ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)

end Loop
end Track4.Sp.Fn.IsautomSg
