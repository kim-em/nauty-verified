import Track4.Sp.Fn.TestcanlabSgExit

/-!
# `testcanlab_sg`: the prologue (chunk 54, indices 0..25)

The six pushes, `mov %rdx, %r13`, `movslq %r9d, %r12`, `sub $0x68, %rsp` (`pro1_spec`); the
struct loads into `rbx`, `r14` (`g->e`), `r15` (`canong->e`) and slots 0..3, 9 (high half: `n`),
11 (`samerows`' address), and `work1_sz`'s test (`pro2_spec`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv)

attribute [local instance] chunk054_layout

/-- At index 9, after the pushes and `sub $0x68, %rsp`. -/
structure P9 (t : MachineData) (sg c pl psr : BitVec 64) (n : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152
  rdi : s.regs.rdi.toBitVec = sg
  rsi : s.regs.rsi.toBitVec = c
  rcx : s.regs.rcx.toBitVec = psr
  r9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  r13 : s.regs.r13.toBitVec = pl
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pro1_spec (t : MachineData) (ra : Int64) (X : Mem 64 → Prop) (sg c pl psr : BitVec 64)
    (n : Nat) (Q : MachineState → Prop) (vs0 : Nat → Int) (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra X)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = c)
    (hrdx : t.regs.rdx.toBitVec = pl) (hrcx : t.regs.rcx.toBitVec = psr)
    (hr9 : t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 30)
    (K : ∀ vs (s : MachineData), SavedOk t vs → P9 t sg c pl psr n s →
      (s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) →
      Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 9⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨t, chunk054.toExecutable.addrOf 0⟩ := by
  obtain ⟨F18, hF18⟩ := slot_load hm0 (i := 18) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF18 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a18
  have ha18 : a18 = cellAddr 8 (t.regs.rsp.toBitVec - 152) 18 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a18; subst ha18
  have hm1 := slot_store hm0 (i := 18) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dhm1 at hm1 ⊢
  clear hF18 F18
  obtain ⟨F17, hF17⟩ := slot_load hm1 (i := 17) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF17 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a17
  have ha17 : a17 = cellAddr 8 (t.regs.rsp.toBitVec - 152) 17 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a17; subst ha17
  have hm2 := slot_store hm1 (i := 17) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dhm2 at hm2 ⊢
  clear hF17 F17
  obtain ⟨F16, hF16⟩ := slot_load hm2 (i := 16) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF16 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a16
  have ha16 : a16 = cellAddr 8 (t.regs.rsp.toBitVec - 152) 16 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a16; subst ha16
  have hm3 := slot_store hm2 (i := 16) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dhm3 at hm3 ⊢
  clear hF16 F16
  obtain ⟨F15, hF15⟩ := slot_load hm3 (i := 15) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF15 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a15
  have ha15 : a15 = cellAddr 8 (t.regs.rsp.toBitVec - 152) 15 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a15; subst ha15
  have hm4 := slot_store hm3 (i := 15) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dhm4 at hm4 ⊢
  clear hF15 F15
  obtain ⟨F14, hF14⟩ := slot_load hm4 (i := 14) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF14 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a14
  have ha14 : a14 = cellAddr 8 (t.regs.rsp.toBitVec - 152) 14 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a14; subst ha14
  have hm5 := slot_store hm4 (i := 14) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dhm5 at hm5 ⊢
  clear hF14 F14
  obtain ⟨F13, hF13⟩ := slot_load hm5 (i := 13) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF13 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a13
  have ha13 : a13 = cellAddr 8 (t.regs.rsp.toBitVec - 152) 13 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a13; subst ha13
  have hm6 := slot_store hm5 (i := 13) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dhm6 at hm6 ⊢
  clear hF13 F13
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd vs0 18 t.regs.r15.toBitVec.toInt) 17
      t.regs.r14.toBitVec.toInt) 16 t.regs.r13.toBitVec.toInt) 15 t.regs.r12.toBitVec.toInt) 14
      t.regs.rbp.toBitVec.toInt) 13 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 18 t.regs.r15.toBitVec.toInt) 17
      t.regs.r14.toBitVec.toInt) 16 t.regs.r13.toBitVec.toInt) 15 t.regs.r12.toBitVec.toInt) 14
      t.regs.rbp.toBitVec.toInt) 13 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  sym =>
  kstep 1
  tactic =>
  have h15 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.r9.toNat) = BitVec.ofNat 64 n := by
    rw [ofNat32_toNat, hr9, signExtend_ofNat32' (by omega)]
  refine K vs1 _ hsav ⟨hdf, ?_, hrdi, hrsi, hrcx, hr9, hrdx, ?_⟩ hm6
  · simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  · simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, h15]

set_option maxRecDepth 100000 in
theorem c54a11 : chunk054.toExecutable.addrOf 11 = 0x409cbf := by decide

theorem dsp76 : BitVec.ofInt 64 (Int64.toInt 76) = 76#64 := by decide
theorem dsp88 : BitVec.ofInt 64 (Int64.toInt 88) = 88#64 := by decide
theorem dsp80 : BitVec.ofInt 64 (Int64.toInt 80) = 80#64 := by decide
theorem dsp72 : BitVec.ofInt 64 (Int64.toInt 72) = 72#64 := by decide
theorem dsp64 : BitVec.ofInt 64 (Int64.toInt 64) = 64#64 := by decide
theorem dsp36 : BitVec.ofInt 64 (Int64.toInt 36) = 36#64 := by decide

/-- Normalise an address. -/
macro "taddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
  ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, IsautomSg.dsp8, IsautomSg.dsp16,
  IsautomSg.dsp24, IsautomSg.dsp32, IsautomSg.dsp40, IsautomSg.dsp48, IsautomSg.dsp56, dsp64,
  dsp72, dsp76, dsp80, dsp88, dsp36, cellAddr]))

theorem slot_store' {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 152) i) {v w : Int} (hv : v = w) :
    m.storeInt a 8 v =⋆ BodyMem r (upd vs i w) ra X := hv ▸ slot_store h hi ha v

theorem slot_hiF {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) :
    ∃ F, m =⋆ Eq ((hi4 (vs i)).At (cellAddr 8 (r - 152) i + 4)) ⋆ F := by
  obtain ⟨F, hF⟩ := slot_split h hi
  rw [sep_comm_l] at hF
  exact ⟨_, hF⟩

/-- The slots after the prologue. -/
structure SlT (t : MachineData) (L cl : SgLoc) (psr : BitVec 64) (n : Nat) (vs : Nat → Int) :
    Prop where
  sv : SavedOk t vs
  s0 : vs 0 = L.v.toInt
  s1 : vs 1 = L.d.toInt
  s2 : vs 2 = cl.v.toInt
  s3 : vs 3 = cl.d.toInt
  s9 : hi4 (vs 9) = Int.toBytes 4 (n : Int)
  s11 : vs 11 = psr.toInt

/-- The registers from index 22 on. -/
structure TR (t : MachineData) (L cl : SgLoc) (pl : BitVec 64) (n : Nat) (s : MachineData) :
    Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n
  r13 : s.regs.r13.toBitVec = pl
  r14 : s.regs.r14.toBitVec = L.e
  r15 : s.regs.r15.toBitVec = cl.e

theorem ofInt_toInt' (x : BitVec 64) :
    (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ((x.toNat : Nat) : Int)))).toInt = x.toInt := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]

section Pro2
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 9: the struct loads, slots 0..3, 9, 11, `work1_sz`'s test. -/
theorem pro2_spec (Q : MachineState → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
    (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int) (hsv : SavedOk t vs)
    (s : MachineData) (hP : P9 t sg c pl psr n s)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    (hcap : 0 ≤ b .work1Sz) (hcap' : b .work1Sz < 2 ^ 63) (hn : n < 2 ^ 30)
    (K : ∀ s' vs', TR t L cl pl n s' → SlT t L cl psr n vs' →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs' ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) →
      (n ≤ (b .work1Sz).toNat →
        Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 33⟩) ∧
      ((b .work1Sz).toNat < n → (b .work1Sz).toNat = 0 →
        Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 26⟩) ∧
      ((b .work1Sz).toNat < n → (b .work1Sz).toNat ≠ 0 →
        Eventually (step1 chunk054.toExecutable) Q ⟨s', chunk054.toExecutable.addrOf 194⟩)) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 9⟩ := by
  obtain ⟨Fa, ha⟩ := sgv_load hmem
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ha (by taddr; rw [hP.rdi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear ha Fa
  obtain ⟨Fb, hb⟩ := ns_load hmem .work1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hb ?_
    simp only [address_size, rip_addr, c54a11]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hb Fb
  obtain ⟨Fc, hc⟩ := sge_load hmem
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hc (by taddr; rw [hP.rdi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hc Fc
  obtain ⟨Fd, hd⟩ := cse_load hmem
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hd (by taddr; rw [hP.rsi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hd Fd
  obtain ⟨F11s, h11s⟩ := slot_load hmem (i := 11) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h11s (by taddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h11s F11s
  generalize hdhm1 : Mem.storeInt _ _ _ _ = dhm1
  have hm1 : dhm1 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 11 psr.toInt) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) := by
    rw [← hdhm1]; exact slot_store' hmem (by omega) (by taddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofInt_toInt', hP.rcx])
  clear hdhm1 hmem
  obtain ⟨F0s, h0s⟩ := slot_load hm1 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h0s (by taddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h0s F0s
  generalize hdhm2 : Mem.storeInt _ _ _ _ = dhm2
  have hm2 : dhm2 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd vs 11 psr.toInt) 0 L.v.toInt) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) := by
    rw [← hdhm2]; exact slot_store' hm1 (by omega) (by taddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hdhm2 hm1
  obtain ⟨Fe, he⟩ := sgd_load hm2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq he (by taddr; rw [hP.rdi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear he Fe
  obtain ⟨F9s, h9s⟩ := slot_hiF hm2 (i := 9) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h9s (by taddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h9s F9s
  generalize hdhm3 : Mem.storeInt _ _ _ _ = dhm3
  have hm3 : dhm3 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9 (W4H (BitVec.ofNat 32 s.regs.r9.toNat).toInt ((upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9))) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) := by
    rw [← hdhm3]; exact slot_store4h hm2 (by omega) (by taddr; rw [hP.rsp]; try bv_omega) _
  clear hdhm3 hm2
  obtain ⟨F1s, h1s⟩ := slot_load hm3 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1s (by taddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1s F1s
  generalize hdhm4 : Mem.storeInt _ _ _ _ = dhm4
  have hm4 : dhm4 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9 (W4H (BitVec.ofNat 32 s.regs.r9.toNat).toInt ((upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9))) 1 L.d.toInt) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) := by
    rw [← hdhm4]; exact slot_store' hm3 (by omega) (by taddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hdhm4 hm3
  obtain ⟨Ff, hf⟩ := csv_load hm4
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hf (by taddr; rw [hP.rsi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hf Ff
  obtain ⟨F2s, h2s⟩ := slot_load hm4 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2s (by taddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h2s F2s
  generalize hdhm5 : Mem.storeInt _ _ _ _ = dhm5
  have hm5 : dhm5 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd (upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9 (W4H (BitVec.ofNat 32 s.regs.r9.toNat).toInt ((upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9))) 1 L.d.toInt) 2 cl.v.toInt) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) := by
    rw [← hdhm5]; exact slot_store' hm4 (by omega) (by taddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hdhm5 hm4
  obtain ⟨Fg, hg⟩ := csd_load hm5
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hg (by taddr; rw [hP.rsi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hg Fg
  obtain ⟨F3s, h3s⟩ := slot_load hm5 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3s (by taddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3s F3s
  generalize hdhm6 : Mem.storeInt _ _ _ _ = dhm6
  have hm6 : dhm6 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd (upd (upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9 (W4H (BitVec.ofNat 32 s.regs.r9.toNat).toInt ((upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9))) 1 L.d.toInt) 2 cl.v.toInt) 3 cl.d.toInt) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z) := by
    rw [← hdhm6]; exact slot_store' hm5 (by omega) (by taddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hdhm6 hm5
  have hsl : SlT t L cl psr n (upd (upd (upd (upd (upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9 (W4H (BitVec.ofNat 32 s.regs.r9.toNat).toInt ((upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9))) 1 L.d.toInt) 2 cl.v.toInt) 3 cl.d.toInt) := by
    have hv : (BitVec.ofNat 32 s.regs.r9.toNat).toInt = (n : Int) := by
      rw [ofNat32_toNat, hP.r9, UpdatecanSg.toInt32_ofNat (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (first | exact hsv | apply savedOk_upd _ (by omega))
    all_goals simp only [upd, Nat.reduceEqDiff, ↓reduceIte, hi_W4H, hv]
  generalize (upd (upd (upd (upd (upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9 (W4H (BitVec.ofNat 32 s.regs.r9.toNat).toInt ((upd (upd vs 11 psr.toInt) 0 L.v.toInt) 9))) 1 L.d.toInt) 2 cl.v.toInt) 3 cl.d.toInt) = vs' at hsl hm6
  have hTR : ∀ s' : MachineData, s'.df = s.df → s'.regs.rsp = s.regs.rsp →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14.toBitVec = L.e →
      s'.regs.r15.toBitVec = cl.e → TR t L cl pl n s' := by
    intro s' a1 a2 a3 a4 a5 a6
    exact ⟨a1 ▸ hP.df, a2 ▸ hP.rsp, a3 ▸ hP.r12, a4 ▸ hP.r13, a5, a6⟩
  sym =>
  kstep 1
  tactic =>
  have hcapn : BitVec.ofInt 64 (b .work1Sz) = BitVec.ofNat 64 (b .work1Sz).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 n - BitVec.ofNat 64 (b .work1Sz).toNat := by
    simp (config := { zetaDelta := true }) only [hP.r12, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn,
      UInt64.toBitVec_ofBitVec, ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value vt; subst hvt
  have hcn : (BitVec.ofNat 64 (b .work1Sz).toNat).toNat = (b .work1Sz).toNat := by
    rw [BitVec.toNat_ofNat]; omega
  have hnn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hP.r12, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn, IsautomSg.be_cond', hnn, hcn,
    UInt64.toBitVec_ofBitVec, ofInt_ofBytes_toBytes 64 8 rfl]
  by_cases hle : n ≤ (b .work1Sz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine (K _ vs' ?_ hsl hm6).1 hle
    exact hTR _ rfl rfl rfl rfl (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv])
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    sym =>
    kstep 1
    tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 64 (b .work1Sz).toNat := by
      simp (config := { zetaDelta := true }) only [BitVec.and_self, ofNat_toNat_bv,
        Nat.shiftRight_zero, hcapn, UInt64.toBitVec_ofBitVec, ofInt_ofBytes_toBytes 64 8 rfl]
    clear_value vt; subst hvt
    sym =>
    kstep 1
    tactic =>
    rw [IsautomSg.beq_zero_ofNat (by omega)]
    by_cases hz : (b .work1Sz).toNat = 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      refine (K _ vs' ?_ hsl hm6).2.1 (by omega) hz
      exact hTR _ rfl rfl rfl rfl (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv])
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      refine (K _ vs' ?_ hsl hm6).2.2 (by omega) hz
      exact hTR _ rfl rfl rfl rfl (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv])

end Pro2

end Track4.Sp.Fn.TestcanlabSg
