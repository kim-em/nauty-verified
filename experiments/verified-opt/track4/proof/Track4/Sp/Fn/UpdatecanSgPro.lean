import Track4.Sp.Fn.UpdatecanSgBase

/-!
# `updatecan_sg`: the prologue (chunk 48, indices 0..26)

The six pushes, `mov %rdi, %r8`, `mov %rsi, %r15`, `mov %rdx, %rbx`, `mov %ecx, %edx`,
`movslq %r9d, %rcx`, `mov %rcx, %rbp`, `sub $0x48, %rsp` (`pro1_spec`), then the struct loads
into `r12` (`g->w = NULL`), `r13`, `r14` and slots 0..4 (`pro2_spec`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (BodyMem CallMem Fr SgS VC DC EC rest_load rest_store sep_conv
  slot_load slot_store sep_at_eq storeInt_congr ptr_bv)

attribute [local instance] chunk048_layout

/-- At index 13, after the pushes and `sub $0x48, %rsp`. -/
structure P13 (t : MachineData) (sg c pl : BitVec 64) (sr n : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rdi : s.regs.rdi.toBitVec = sg
  rsi : s.regs.rsi.toBitVec = c
  r8 : s.regs.r8.toBitVec = sg
  r15 : s.regs.r15.toBitVec = c
  rbx : s.regs.rbx.toBitVec = pl
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 sr
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pro1_spec (t : MachineData) (ra : Int64) (X : Mem 64 → Prop) (sg c pl : BitVec 64)
    (sr n : Nat) (Q : MachineState → Prop) (vs0 : Nat → Int) (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra X)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = c)
    (hrdx : t.regs.rdx.toBitVec = pl)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 sr)
    (hr9 : t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 30) (hsr : sr < 2 ^ 30)
    (K : ∀ vs (s : MachineData), IsautomSg.SavedOk t vs → P13 t sg c pl sr n s →
      (s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) →
      Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 13⟩) :
    Eventually (step1 chunk048.toExecutable) Q ⟨t, chunk048.toExecutable.addrOf 0⟩ := by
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
  kstep 3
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
  kstep 1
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
  kstep 1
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
  have hsav : IsautomSg.SavedOk t (upd (upd (upd (upd (upd (upd vs0 14 t.regs.r15.toBitVec.toInt) 13
      t.regs.r14.toBitVec.toInt) 12 t.regs.r13.toBitVec.toInt) 11 t.regs.r12.toBitVec.toInt) 10
      t.regs.rbp.toBitVec.toInt) 9 t.regs.rbx.toBitVec.toInt) := by
    simp [IsautomSg.SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 14 t.regs.r15.toBitVec.toInt) 13
      t.regs.r14.toBitVec.toInt) 12 t.regs.r13.toBitVec.toInt) 11 t.regs.r12.toBitVec.toInt) 10
      t.regs.rbp.toBitVec.toInt) 9 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  sym =>
  kstep 5
  tactic =>
  have h15 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.r9.toNat) = BitVec.ofNat 64 n := by
    rw [ofNat32_toNat, hr9, signExtend_ofNat32' (by omega)]
  refine K vs1 _ hsav ⟨hdf, ?_, hrdi, hrsi, hrdi, hrsi, hrdx, ?_, ?_, ?_⟩ hm6
  · simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  · simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, ofNat32_toNat, hrcx]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, h15]
  · simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, h15]

set_option maxRecDepth 100000 in
theorem c48a27 : chunk048.toExecutable.addrOf 27 = 0x40925e := by decide

theorem slot_store' {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 15) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 120) i) {v w : Int} (hv : v = w) :
    m.storeInt a 8 v =⋆ BodyMem r (upd vs i w) ra X := hv ▸ slot_store h hi ha v

/-- The slots: saved registers, `g->v`, `g->d`, `g->e`, `canong->e`, `canong->w = NULL`. -/
structure SlOk (t : MachineData) (L cl : SgLoc) (vs : Nat → Int) : Prop where
  sv : IsautomSg.SavedOk t vs
  s0 : vs 0 = L.v.toInt
  s1 : vs 1 = L.d.toInt
  s2 : vs 2 = L.e.toInt
  s3 : vs 3 = cl.e.toInt
  s4 : vs 4 = 0

/-- The registers from index 26 on. -/
structure UR (t : MachineData) (sg c pl : BitVec 64) (sr n : Nat) (cl : SgLoc) (s : MachineData) :
    Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rdi : s.regs.rdi.toBitVec = sg
  r8 : s.regs.r8.toBitVec = sg
  r15 : s.regs.r15.toBitVec = c
  rbx : s.regs.rbx.toBitVec = pl
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 sr
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = 0#64
  r13 : s.regs.r13.toBitVec = cl.v
  r14 : s.regs.r14.toBitVec = cl.d

theorem ofInt_toInt' (x : BitVec 64) : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ((x.toNat : Nat) : Int)))).toInt =
    x.toInt := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]

section Pro2
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (sr : Nat)
  (Z : Mem 64 → Prop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 13: the struct loads, slots 0..4, `work1_sz`'s test. -/
theorem pro2_spec (Q : MachineState → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
    (W : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int) (hsv : IsautomSg.SavedOk t vs)
    (s : MachineData) (hP : P13 t sg c pl sr n s)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    (hcap : 0 ≤ b .work1Sz) (hcap' : b .work1Sz < 2 ^ 63) (hn : n < 2 ^ 30)
    (K : ∀ s' vs', UR t sg c pl sr n cl s' → SlOk t L cl vs' →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs' ra
        (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) →
      (n ≤ (b .work1Sz).toNat →
        Eventually (step1 chunk048.toExecutable) Q ⟨s', chunk048.toExecutable.addrOf 44⟩) ∧
      ((b .work1Sz).toNat < n → (b .work1Sz).toNat = 0 →
        Eventually (step1 chunk048.toExecutable) Q ⟨s', chunk048.toExecutable.addrOf 31⟩) ∧
      ((b .work1Sz).toNat < n → (b .work1Sz).toNat ≠ 0 →
        Eventually (step1 chunk048.toExecutable) Q ⟨s', chunk048.toExecutable.addrOf 137⟩)) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 13⟩ := by
  obtain ⟨F1, h1⟩ := sgv_load' hmem
  obtain ⟨F2, h2⟩ := sgw_load' hmem
  obtain ⟨F3, h3⟩ := csv_load hmem
  obtain ⟨F4, h4⟩ := csd_load hmem
  obtain ⟨F0, h0⟩ := slot_load hmem (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by saddr; rw [hP.rdi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by saddr; rw [hP.rdi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by saddr; rw [hP.rsi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by saddr; rw [hP.rsi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h0 (by saddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 h2 h3 h4 h0 F1 F2 F3 F4 F0
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 0 L.v.toInt) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd1]; exact slot_store' hmem (by omega) (by saddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hd1 hmem
  obtain ⟨F5, h5⟩ := sgd_load' hm1
  obtain ⟨F6, h6⟩ := slot_load hm1 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by saddr; rw [hP.rdi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by saddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 h6 F5 F6
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd vs 0 L.v.toInt) 1 L.d.toInt) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd2]; exact slot_store' hm1 (by omega) (by saddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hd2 hm1
  obtain ⟨F5, h5⟩ := sge_load' hm2
  obtain ⟨F6, h6⟩ := slot_load hm2 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by saddr; rw [hP.rdi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by saddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 h6 F5 F6
  generalize hd3 : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd vs 0 L.v.toInt) 1 L.d.toInt) 2
      L.e.toInt) ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd3]; exact slot_store' hm2 (by omega) (by saddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hd3 hm2
  obtain ⟨F5, h5⟩ := cse_load hm3
  obtain ⟨F6, h6⟩ := slot_load hm3 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by saddr; rw [hP.rsi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by saddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 h6 F5 F6
  generalize hd4 : Mem.storeInt _ _ _ _ = dm4
  have hm4 : dm4 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd (upd vs 0 L.v.toInt) 1 L.d.toInt) 2
      L.e.toInt) 3 cl.e.toInt) ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd4]; exact slot_store' hm3 (by omega) (by saddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_toInt'])
  clear hd4 hm3
  obtain ⟨F5, h5⟩ := csw_load hm4
  obtain ⟨F6, h6⟩ := slot_load hm4 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by saddr; rw [hP.rsi]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by saddr; rw [hP.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 h6 F5 F6
  generalize hd5 : Mem.storeInt _ _ _ _ = dm5
  have hm5 : dm5 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd (upd (upd vs 0 L.v.toInt) 1
      L.d.toInt) 2 L.e.toInt) 3 cl.e.toInt) 4 0) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd5]; exact slot_store' hm4 (by omega) (by saddr; rw [hP.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl]; rfl)
  clear hd5 hm4
  have hsl : SlOk t L cl (upd (upd (upd (upd (upd vs 0 L.v.toInt) 1
      L.d.toInt) 2 L.e.toInt) 3 cl.e.toInt) 4 0) := by
    obtain ⟨e9, e10, e11, e12, e13, e14⟩ := hsv
    exact ⟨⟨by simp [upd, e9], by simp [upd, e10], by simp [upd, e11], by simp [upd, e12],
      by simp [upd, e13], by simp [upd, e14]⟩, by simp [upd], by simp [upd], by simp [upd],
      by simp [upd], by simp [upd]⟩
  generalize upd (upd (upd (upd (upd vs 0 L.v.toInt) 1
      L.d.toInt) 2 L.e.toInt) 3 cl.e.toInt) 4 0 = vs' at hsl hm5
  have hUR : ∀ s' : MachineData, s'.df = s.df → s'.regs.rsp = s.regs.rsp →
      s'.regs.rdi = s.regs.rdi → s'.regs.r8 = s.regs.r8 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rbx = s.regs.rbx → s'.regs.rdx = s.regs.rdx → s'.regs.rcx = s.regs.rcx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12.toBitVec = 0#64 → s'.regs.r13.toBitVec = cl.v →
      s'.regs.r14.toBitVec = cl.d → UR t sg c pl sr n cl s' := by
    intro s' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    exact ⟨a1 ▸ hP.df, a2 ▸ hP.rsp, a3 ▸ hP.rdi, a4 ▸ hP.r8, a5 ▸ hP.r15, a6 ▸ hP.rbx,
      a7 ▸ hP.rdx, a8 ▸ hP.rcx, a9 ▸ hP.rbp, a10, a11, a12⟩
  obtain ⟨F7, h7⟩ := ns_load' hm5 .work1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h7 ?_
    simp only [address_size, rip_addr, c48a27]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h7 F7
  simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 1
  tactic =>
  have hcapn : BitVec.ofInt 64 (b .work1Sz) = BitVec.ofNat 64 (b .work1Sz).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 n - BitVec.ofNat 64 (b .work1Sz).toNat := by
    simp (config := { zetaDelta := true }) only [hP.rcx, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn,
      UInt64.toBitVec_ofBitVec]
  clear_value vt; subst hvt
  have hcn : (BitVec.ofNat 64 (b .work1Sz).toNat).toNat = (b .work1Sz).toNat := by
    rw [BitVec.toNat_ofNat]; omega
  have hnn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hP.rcx, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn, IsautomSg.be_cond', hnn, hcn,
    UInt64.toBitVec_ofBitVec]
  by_cases hle : n ≤ (b .work1Sz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine (K _ vs' ?_ hsl hm5).1 hle
    exact hUR _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]; try rfl) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv])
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
        Nat.shiftRight_zero, hcapn, UInt64.toBitVec_ofBitVec]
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
      refine (K _ vs' ?_ hsl hm5).2.1 (by omega) hz
      exact hUR _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]; try rfl) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv])
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      refine (K _ vs' ?_ hsl hm5).2.2 (by omega) hz
      exact hUR _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]; try rfl) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]) (by simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv])

end Pro2

end Track4.Sp.Fn.UpdatecanSg
