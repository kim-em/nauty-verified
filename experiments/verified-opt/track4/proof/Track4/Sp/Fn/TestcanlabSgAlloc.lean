import Track4.Sp.Fn.TestcanlabSgPro

/-!
# `testcanlab_sg`: `DYNALLOC1(int, work1, work1_sz, n)` and `preparemarks1(n)` (chunk 54,
indices 26..51, 194..197, 218..220)

`za1_spec` (index 26: `lea (,%r12,4), %rdi`, `work1_sz = n`, `call nauty_zalloc`), `zb1_spec`
(back: `work1 = p`, `alloc_error` not taken as `p > 0`), `f1_spec` (index 194: `call
free(work1)`), `fb1_spec` (back from `free`: `jmp` to 26). Then `vm_spec` (index 33:
`vmark1_sz`, `vmark1`, slot 6 = `vmark1_sz`, the test), `za2_spec` (41: `nauty_zalloc(2 n)`),
`zb2_spec` (45: `vmark1 = p`, slot 6 = `n`, `vmark1_val = 32000`), `f2_spec` (218: `call
free(vmark1)`), `fb2_spec` (`jmp` to 41). No frame slot is spilled around these calls: every
live register is callee-saved.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv)
open Track4.Sp.Fn.UpdatecanSg (store_eq toInt_bv64)

attribute [local instance] chunk054_layout

theorem toI64 {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem toInt_ofInt64 {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 63) : (BitVec.ofInt 64 x).toInt = x := by
  have e : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  rw [e, toI64 (by omega)]; omega

/-- The callee-saved registers across a call (`rsp` = `r - d`). -/
structure ZT (t : MachineData) (L cl : SgLoc) (pl : BitVec 64) (n d : Nat) (s : MachineData) :
    Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 d
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n
  r13 : s.regs.r13.toBitVec = pl
  r14 : s.regs.r14.toBitVec = L.e
  r15 : s.regs.r15.toBitVec = cl.e

theorem TR.zt {t : MachineData} {L cl : SgLoc} {pl : BitVec 64} {n : Nat} {s : MachineData}
    (h : TR t L cl pl n s) : ZT t L cl pl n 152 s := ⟨h.df, h.rsp, h.r12, h.r13, h.r14, h.r15⟩

theorem ZT.tr {t : MachineData} {L cl : SgLoc} {pl : BitVec 64} {n : Nat} {s : MachineData}
    (h : ZT t L cl pl n 152 s) : TR t L cl pl n s := ⟨h.df, h.rsp, h.r12, h.r13, h.r14, h.r15⟩

set_option maxRecDepth 100000 in
theorem c54a29 : chunk054.toExecutable.addrOf 29 = 0x409d0d := by decide
set_option maxRecDepth 100000 in
theorem c54a31 : chunk054.toExecutable.addrOf 31 = 0x409d19 := by decide
set_option maxRecDepth 100000 in
theorem c54a35 : chunk054.toExecutable.addrOf 35 = 0x409d29 := by decide
set_option maxRecDepth 100000 in
theorem c54a36 : chunk054.toExecutable.addrOf 36 = 0x409d30 := by decide
set_option maxRecDepth 100000 in
theorem c54a44 : chunk054.toExecutable.addrOf 44 = 0x409d4e := by decide
set_option maxRecDepth 100000 in
theorem c54a46 : chunk054.toExecutable.addrOf 46 = 0x409d5a := by decide
set_option maxRecDepth 100000 in
theorem c54a51 : chunk054.toExecutable.addrOf 51 = 0x409d74 := by decide
set_option maxRecDepth 100000 in
theorem c54a196 : chunk054.toExecutable.addrOf 196 = 0x409f4b := by decide

section Realloc
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)

/-- At the call to `nauty_zalloc(4 n)`. -/
def ZCall1 (vs : Nat → Int) (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (st : MachineState) :
    Prop :=
  st.pc = chunk054.toExecutable.addrOf 30 + -31906 ∧ ZT t L cl pl n 160 st.data ∧
    st.data.regs.rdi.toNat = 4 * n ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk054.toExecutable.addrOf 30) vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS (setF b .work1Sz n) Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 26: `lea (,%r12,4), %rdi`, `work1_sz = n`, `call nauty_zalloc`. -/
theorem za1_spec (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int)
    (s : MachineData) (hR : ZT t L cl pl n 152 s) (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (ZCall1 t ra G sg L c cl pl lab Z nde nv lens vv dv ev vs W MK ST PS b)
      ⟨s, chunk054.toExecutable.addrOf 26⟩ := by
  obtain ⟨F5, h5⟩ := ns_load hmem .work1Sz
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    simp only [address_size, rip_addr, c54a29]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 F5
  generalize hd3 : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS (setF b .work1Sz n) Z) := by
    rw [← hd3]
    rw [store_eq (a' := nausparseR.addr .work1Sz) (w := (n : Int))
      (by simp only [address_size, rip_addr, c54a29]; decide)
      (by simp only [ofNat_toNat_bv, hR.r12]; rw [toI64 (by omega)])]
    exact ns_store hmem .work1Sz n
  clear hd3 hmem
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm3)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 160 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hm3 (chunk054.toExecutable.addrOf 30)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  refine .done _ ⟨rfl, ⟨hR.df, ?_, hR.r12, hR.r13, hR.r14, hR.r15⟩, ?_, hm4⟩
  · show t.regs.rsp.toBitVec - 160 = t.regs.rsp.toBitVec - BitVec.ofNat 64 160; rfl
  · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, hR.r12,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero]
    rw [toI64 (by omega)]
    show (BitVec.ofInt 64 0 + BitVec.ofInt 64 ((n : Int) * ((4 : Nat) : Int))).toNat = 4 * n
    rw [show (n : Int) * ((4 : Nat) : Int) = ((4 * n : Nat) : Int) by omega, BitVec.ofInt_natCast,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.toNat_ofNat]
    omega

/-- Back from `nauty_zalloc` with `p > 0`: `work1 = p`; `je alloc_error` (index 32) not taken. -/
theorem zb1_spec (Q : MachineState → Prop) (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int)
    (vs : Nat → Int) (s : MachineData) (hR : ZT t L cl pl n 152 s) (p : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp : p < 2 ^ 63)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    (K : ∀ s', TR t L cl pl n s' →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS (setF b .work1 (p : Int)) Z)) →
      Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 33⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 30⟩ := by
  obtain ⟨F3, h3⟩ := ns_load hmem .work1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr, c54a31]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS (setF b .work1 (p : Int)) Z) := by
    rw [← hd1, store_eq (a' := nausparseR.addr .work1) (w := (p : Int))
      (by simp only [address_size, rip_addr, c54a31]; decide)
      (by simp only [ofNat_toNat_bv, hrax]; rw [toI64 hp])]
    exact ns_store hmem .work1 p
  clear hd1 hmem
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [hrax, BitVec.and_self, ofNat_toNat_bv,
      Nat.shiftRight_zero, ofNat_toNat_u64]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  rw [IsautomSg.beq_zero_ofNat (by omega)]
  simp only [show p ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  exact K _ ⟨hR.df, hR.rsp, hR.r12, hR.r13, hR.r14, hR.r15⟩ hm1

/-- At the call to `free(work1)`. -/
def FCall1 (vs : Nat → Int) (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (st : MachineState) :
    Prop :=
  st.pc = chunk054.toExecutable.addrOf 197 + -32992 ∧ ZT t L cl pl n 160 st.data ∧
    st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .work1) ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk054.toExecutable.addrOf 197) vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 194: `rdi = work1`, `call free`. -/
theorem f1_spec (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int)
    (s : MachineData) (hR : ZT t L cl pl n 152 s)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (FCall1 t ra G sg L c cl pl lab Z nde nv lens vv dv ev vs W MK ST PS b)
      ⟨s, chunk054.toExecutable.addrOf 194⟩ := by
  obtain ⟨F2, h2⟩ := ns_load hmem .work1
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    simp only [address_size, rip_addr, c54a196]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h2 F2
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hmem)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 160 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hmem (chunk054.toExecutable.addrOf 197)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  refine .done _ ⟨rfl, ⟨hR.df, ?_, hR.r12, hR.r13, hR.r14, hR.r15⟩, by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl], hm4⟩
  show t.regs.rsp.toBitVec - 160 = t.regs.rsp.toBitVec - BitVec.ofNat 64 160; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free`: `jmp` to index 26, then `za1_spec`. -/
theorem fb1_spec (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int)
    (s : MachineData) (hR : ZT t L cl pl n 152 s) (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (ZCall1 t ra G sg L c cl pl lab Z nde nv lens vv dv ev vs W MK ST PS b)
      ⟨s, chunk054.toExecutable.addrOf 197⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact za1_spec t ra G sg L c cl pl lab Z nde nv lens vv dv ev W MK ST PS b vs _ hR hn hmem

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 33: `vmark1_sz`, `vmark1`, slot 6 = `vmark1_sz`, `preparemarks1(n)`'s test. -/
theorem vm_spec (Q : MachineState → Prop) (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int)
    (vs : Nat → Int) (s : MachineData) (hR : TR t L cl pl n s) (hn : n < 2 ^ 30)
    (hcap : 0 ≤ b .vmark1Sz) (hcap' : b .vmark1Sz < 2 ^ 63)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    (K : ∀ s', TR t L cl pl n s' → s'.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 6 (b .vmark1Sz)) ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) →
      (n ≤ (b .vmark1Sz).toNat →
        Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 51⟩) ∧
      ((b .vmark1Sz).toNat < n → (b .vmark1Sz).toNat = 0 →
        Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 41⟩) ∧
      ((b .vmark1Sz).toNat < n → (b .vmark1Sz).toNat ≠ 0 →
        Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 218⟩)) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 33⟩ := by
  obtain ⟨F1, h1⟩ := ns_load hmem .vmark1Sz
  obtain ⟨F2, h2⟩ := ns_load hmem .vmark1
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    simp only [address_size, rip_addr, c54a35]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    simp only [address_size, rip_addr, c54a36]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 h2 F1 F2
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by taddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h6 F6
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 6 (b .vmark1Sz)) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) := by
    rw [← hd1]; exact slot_store' hmem (by omega) (by taddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl, toInt_ofInt64 hcap hcap'])
  clear hd1 hmem
  have hTR : ∀ s' : MachineData, s'.df = s.df → s'.regs.rsp = s.regs.rsp →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → TR t L cl pl n s' := by
    intro s' a1 a2 a3 a4 a5 a6
    exact ⟨a1 ▸ hR.df, a2 ▸ hR.rsp, a3 ▸ hR.r12, a4 ▸ hR.r13, a5 ▸ hR.r14, a6 ▸ hR.r15⟩
  sym =>
  kstep 1
  tactic =>
  have hcapn : BitVec.ofInt 64 (b .vmark1Sz) = BitVec.ofNat 64 (b .vmark1Sz).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 n - BitVec.ofNat 64 (b .vmark1Sz).toNat := by
    simp (config := { zetaDelta := true }) only [hR.r12, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn,
      UInt64.toBitVec_ofBitVec, ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value vt; subst hvt
  have hcn : (BitVec.ofNat 64 (b .vmark1Sz).toNat).toNat = (b .vmark1Sz).toNat := by
    rw [BitVec.toNat_ofNat]; omega
  have hnn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hR.r12, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn, IsautomSg.be_cond', hnn, hcn,
    UInt64.toBitVec_ofBitVec, ofInt_ofBytes_toBytes 64 8 rfl]
  by_cases hle : n ≤ (b .vmark1Sz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine (K _ ?_ ?_ hm1).1 hle
    · exact hTR _ rfl rfl rfl rfl rfl rfl
    · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]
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
        Nat.shiftRight_zero, hcapn, UInt64.toBitVec_ofBitVec, ofInt_ofBytes_toBytes 64 8 rfl]
    clear_value vt; subst hvt
    sym =>
    kstep 1
    tactic =>
    rw [IsautomSg.beq_zero_ofNat (by omega)]
    by_cases hz : (b .vmark1Sz).toNat = 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      refine (K _ ?_ ?_ hm1).2.1 (by omega) hz
      · exact hTR _ rfl rfl rfl rfl rfl rfl
      · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      refine (K _ ?_ ?_ hm1).2.2 (by omega) hz
      · exact hTR _ rfl rfl rfl rfl rfl rfl
      · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]

/-- At the call to `nauty_zalloc(2 n)`. -/
def ZCall2 (vs : Nat → Int) (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (st : MachineState) :
    Prop :=
  st.pc = chunk054.toExecutable.addrOf 45 + -31971 ∧ ZT t L cl pl n 160 st.data ∧
    st.data.regs.rdi.toNat = 2 * n ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk054.toExecutable.addrOf 45) vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS (setF b .vmark1Sz n) Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 41: `lea (%r12,%r12), %rdi`, `vmark1_sz = n`, `call nauty_zalloc`. -/
theorem za2_spec (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int)
    (s : MachineData) (hR : ZT t L cl pl n 152 s) (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (ZCall2 t ra G sg L c cl pl lab Z nde nv lens vv dv ev vs W MK ST PS b)
      ⟨s, chunk054.toExecutable.addrOf 41⟩ := by
  obtain ⟨F5, h5⟩ := ns_load hmem .vmark1Sz
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    simp only [address_size, rip_addr, c54a44]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 F5
  generalize hd3 : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS (setF b .vmark1Sz n) Z) := by
    rw [← hd3]
    rw [store_eq (a' := nausparseR.addr .vmark1Sz) (w := (n : Int))
      (by simp only [address_size, rip_addr, c54a44]; decide)
      (by simp only [ofNat_toNat_bv, hR.r12]; rw [toI64 (by omega)])]
    exact ns_store hmem .vmark1Sz n
  clear hd3 hmem
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm3)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 160 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hm3 (chunk054.toExecutable.addrOf 45)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  refine .done _ ⟨rfl, ⟨hR.df, ?_, hR.r12, hR.r13, hR.r14, hR.r15⟩, ?_, hm4⟩
  · show t.regs.rsp.toBitVec - 160 = t.regs.rsp.toBitVec - BitVec.ofNat 64 160; rfl
  · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, hR.r12,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero]
    rw [toI64 (by omega)]
    show (BitVec.ofNat 64 n + BitVec.ofInt 64 ((n : Int) * ((1 : Nat) : Int))).toNat = 2 * n
    rw [show (n : Int) * ((1 : Nat) : Int) = ((n : Nat) : Int) by omega, BitVec.ofInt_natCast,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` with `p > 0`: `vmark1 = p`, `je alloc_error` (47) not taken,
slot 6 = `n`, `vmark1_val = 32000`. -/
theorem zb2_spec (Q : MachineState → Prop) (W MK PS : Mem 64 → Prop) (v0 : Int)
    (b : NausparseF → Int) (vs : Nat → Int) (s : MachineData) (hR : ZT t L cl pl n 152 s)
    (hn : n < 2 ^ 30) (p : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp : p < 2 ^ 63)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 vmark1ValA v0) PS b Z))
    (K : ∀ s', TR t L cl pl n s' →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 6 (n : Int)) ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 vmark1ValA 32000) PS
          (setF b .vmark1 (p : Int)) Z)) →
      Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 51⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 45⟩ := by
  obtain ⟨F3, h3⟩ := ns_load hmem .vmark1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr, c54a46]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 vmark1ValA v0) PS
        (setF b .vmark1 (p : Int)) Z) := by
    rw [← hd1, store_eq (a' := nausparseR.addr .vmark1) (w := (p : Int))
      (by simp only [address_size, rip_addr, c54a46]; decide)
      (by simp only [ofNat_toNat_bv, hrax]; rw [toI64 hp])]
    exact ns_store hmem .vmark1 p
  clear hd1 hmem
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [hrax, BitVec.and_self, ofNat_toNat_bv,
      Nat.shiftRight_zero, ofNat_toNat_u64]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  rw [IsautomSg.beq_zero_ofNat (by omega)]
  simp only [show p ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  obtain ⟨F6, h6⟩ := slot_load hm1 (i := 6) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h6 (by taddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h6 F6
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 6 (n : Int)) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 vmark1ValA v0) PS
        (setF b .vmark1 (p : Int)) Z) := by
    rw [← hd2]; exact slot_store' hm1 (by omega) (by taddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, hR.r12]; rw [toI64 (by omega)])
  clear hd2 hm1
  obtain ⟨F7, h7⟩ := st_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h7 ?_
    simp only [address_size, rip_addr, c54a51]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h7 F7
  generalize hd3 : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 6 (n : Int)) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 vmark1ValA 32000) PS
        (setF b .vmark1 (p : Int)) Z) := by
    rw [← hd3, store_eq (a' := vmark1ValA) (w := (32000 : Int))
      (by simp only [address_size, rip_addr, c54a51]; decide) (by decide)]
    exact st_store hm2 32000
  clear hd3 hm2
  exact K _ ⟨hR.df, hR.rsp, hR.r12, hR.r13, hR.r14, hR.r15⟩ hm3

/-- At the call to `free(vmark1)`. -/
def FCall2 (vs : Nat → Int) (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (st : MachineState) :
    Prop :=
  st.pc = chunk054.toExecutable.addrOf 220 + -33049 ∧ ZT t L cl pl n 160 st.data ∧
    st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk054.toExecutable.addrOf 220) vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 218: `call free(vmark1)` (`rdi` loaded at index 35). -/
theorem f2_spec (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int)
    (s : MachineData) (hR : ZT t L cl pl n 152 s)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (FCall2 t ra G sg L c cl pl lab Z nde nv lens vv dv ev vs W MK ST PS b)
      ⟨s, chunk054.toExecutable.addrOf 218⟩ := by
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hmem)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 160 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hmem (chunk054.toExecutable.addrOf 220)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  refine .done _ ⟨rfl, ⟨hR.df, ?_, hR.r12, hR.r13, hR.r14, hR.r15⟩, hrdi, hm4⟩
  show t.regs.rsp.toBitVec - 160 = t.regs.rsp.toBitVec - BitVec.ofNat 64 160; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free`: `jmp` to index 41, then `za2_spec`. -/
theorem fb2_spec (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int)
    (s : MachineData) (hR : ZT t L cl pl n 152 s) (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (ZCall2 t ra G sg L c cl pl lab Z nde nv lens vv dv ev vs W MK ST PS b)
      ⟨s, chunk054.toExecutable.addrOf 220⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact za2_spec t ra G sg L c cl pl lab Z nde nv lens vv dv ev W MK ST PS b vs _ hR hn hmem

end Realloc

end Track4.Sp.Fn.TestcanlabSg
