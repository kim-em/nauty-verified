import Track4.Sp.Fn.Doref.Frame

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState
open Track4.Sp.IO (rip_addr ite_True' ite_False')

section Entry
attribute [local instance] chunk042_layout

attribute [local kspec] storeAvx_sep_al

theorem c42a10 : chunk042.toExecutable.addrOf 10 = 0x40745b := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The six `push`es, `mov %rdx, %r14`, `mov %ecx, %r13d`. -/
theorem seg_push (P : DP) (t : MachineData) (X : Mem 64 → Prop)
    (vs ws : Nat → Int) (hr : t.regs.rsp.toBitVec = P.r) (hm : t.dmem =⋆ Body P vs ws X) :
    Eventually (step1 chunk042.toExecutable) (fun st => st.pc = chunk042.toExecutable.addrOf 8 ∧
      st.data.regs.rsp.toBitVec = P.r - 48 ∧ st.data.df = t.df ∧ (st.data.dmem =⋆ Body P vs (wsE t ws) X) ∧
      st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsi = t.regs.rsi ∧ st.data.regs.r8 = t.regs.r8 ∧
      st.data.regs.r9 = t.regs.r9 ∧ st.data.regs.rbx = t.regs.rbx ∧ st.data.regs.rbp = t.regs.rbp ∧
      st.data.regs.r14.toBitVec = t.regs.rdx.toBitVec ∧
      st.data.regs.r13.toBitVec.setWidth 32 = t.regs.rcx.toBitVec.setWidth 32)
      ⟨t, chunk042.toExecutable.addrOf 0⟩ := by
  obtain ⟨F8, h8⟩ := ws_load hm (i := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a8
  have ha8 : a8 = cellAddr 8 (P.r - 72) 8 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a8; subst ha8
  have hm1 := ws_store hm (i := 8) (by omega) t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  obtain ⟨F7, h7⟩ := ws_load hm1 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a7
  have ha7 : a7 = cellAddr 8 (P.r - 72) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a7; subst ha7
  have hm2 := ws_store hm1 (i := 7) (by omega) t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  obtain ⟨F6, h6⟩ := ws_load hm2 (i := 6) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (P.r - 72) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a6; subst ha6
  have hm3 := ws_store hm2 (i := 6) (by omega) t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  obtain ⟨F5, h5⟩ := ws_load hm3 (i := 5) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (P.r - 72) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a5; subst ha5
  have hm4 := ws_store hm3 (i := 5) (by omega) t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  obtain ⟨F4, h4⟩ := ws_load hm4 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (P.r - 72) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a4; subst ha4
  have hm5 := ws_store hm4 (i := 4) (by omega) t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  obtain ⟨F3, h3⟩ := ws_load hm5 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (P.r - 72) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hr]; bv_omega
  clear_value a3; subst ha3
  have hm6 := ws_store hm5 (i := 3) (by omega) t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  refine .done _ ⟨rfl, ?_, rfl, hm6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [cellAddr]; bv_omega
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.rcx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, ofNat32_toNat]

/-- At `cmp %rax, %rbp` (index 21): the locals stored, `rax = workperm_sz`, `rbp = n`. -/
def AtCmp (P : DP) (s : MachineData) (vs ws : Nat → Int) (X : Mem 64 → Prop) (cap : Int)
    (st : MachineState) : Prop :=
  st.pc = chunk042.toExecutable.addrOf 21 ∧ st.data.regs.rsp.toBitVec = P.r - 136 ∧
    st.data.df = s.df ∧
    (st.data.dmem =⋆ Body P (upd (upd (upd vs 8 s.regs.rdi.toBitVec.toInt) 6
      s.regs.rsi.toBitVec.toInt) 7 s.regs.r8.toBitVec.toInt) (upd ws 0 s.regs.r9.toBitVec.toInt) X) ∧
    st.data.regs.rbx.toBitVec = 0 ∧ st.data.regs.r15.toBitVec = P.pact ∧
    st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
    st.data.regs.rbp.toBitVec = BitVec.ofNat 64 P.n ∧ st.data.regs.rax.toBitVec = BitVec.ofInt 64 cap

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `sub $88, %rsp`, the loads of `workperm_sz`, `n`, `active`, `invarproc`, the stores of the
locals. -/
theorem seg_locals (P : DP) (s : MachineData) (X : Mem 64 → Prop) (cap : Int)
    (vs ws : Nat → Int) (hr : s.regs.rsp.toBitVec = P.r - 48) (hal : P.r.toNat % 16 = 8)
    (hm6 : s.dmem =⋆ Body P vs ws X) (hn : P.n < 2 ^ 31) {Fc : Mem 64 → Prop}
    (hc : s.dmem =⋆ Eq ((Int.toBytes 8 cap).At (nautilR.addr .workpermSz)) ⋆ Fc) :
    Eventually (step1 chunk042.toExecutable) (AtCmp P s vs ws X cap)
      ⟨s, chunk042.toExecutable.addrOf 8⟩ := by
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c42a10]
    exact sep_at hc (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vr _
  have hvr : vr = P.r - 136 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; rw [hr]; bv_omega
  clear_value vr; subst hvr
  obtain ⟨bmi, Fmi, hbmi, -, hmi⟩ := int_slot hm6 11 (P.r + 48) P.mi (by decide) rfl
  obtain ⟨bn, Fn, hbn, hbnv, hn'⟩ := int_slot hm6 15 (P.r + 88) P.n (by decide) rfl
  obtain ⟨F3, h3⟩ := vs_load hm6 (i := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hmi (by daddr)
  case h_len => exact hbmi
  kstep 1
  case h_mem => tactic =>
    exact sep_at hn' (by daddr)
  case h_len => exact hbn
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm7
  have hm7 : dm7 =⋆ Body P (upd vs 8 s.regs.rdi.toBitVec.toInt) ws
      X := by
    rw [← hA]; exact store_at (by daddr) (vs_store hm6 (i := 8) (by omega) _)
  clear hA h3 F3
  obtain ⟨bx1, hbx1, hx1, hx1s⟩ := owned_slot hm7 2 16 (P.r - 104) (by decide) rfl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at hx1 (by daddr)
  case h_len => exact hbx1
  case h_al => tactic =>
    have : (P.r - 136 + 32).toNat % 16 = 0 := by bv_omega
    simp (config := { zetaDelta := true }) only [isAligned, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, BitVec.add_zero, ofInt_i64,
      Int64.toBitVec_ofNat, this]; rfl
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm7 _ 16 _ = dm8
  have hm8 : dm8 =⋆ Body P (upd vs 8 s.regs.rdi.toBitVec.toInt) ws
      X := by rw [← hA]; exact store_at (by daddr) (hx1s _)
  clear hA hx1 hx1s bx1 hbx1
  obtain ⟨bma, Fma, hbma, -, hma⟩ := int_slot hm8 12 (P.r + 56) P.ma (by decide) rfl
  have h15 := cell_slot hm8 7 (P.r + 16) (ptr P.pact) (by decide) rfl
  have h16 := cell_slot hm8 10 (P.r + 40) 0 (by decide) rfl
  obtain ⟨F1, h1⟩ := vs_load hm8 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at hma (by daddr)
  case h_len => exact hbma
  kstep 1
  case h_mem => tactic => exact sep_at h15 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at h16 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at h1 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm8 _ 8 _ = dm9
  have hm9 : dm9 =⋆ Body P (upd (upd vs 8 s.regs.rdi.toBitVec.toInt) 6 s.regs.rsi.toBitVec.toInt)
      ws X := by
    rw [← hA]; exact store_at (by daddr) (vs_store hm8 (i := 6) (by omega) _)
  clear hA h1 F1 hma Fma h15 h16
  obtain ⟨F2, h2⟩ := vs_load hm9 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm9 _ 8 _ = dm10
  have hm10 : dm10 =⋆ Body P (upd (upd (upd vs 8 s.regs.rdi.toBitVec.toInt) 6
      s.regs.rsi.toBitVec.toInt) 7 s.regs.r8.toBitVec.toInt) ws X := by
    rw [← hA]; exact store_at (by daddr) (vs_store hm9 (i := 7) (by omega) _)
  clear hA h2 F2
  obtain ⟨F0, h0⟩ := ws_load hm10 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at h0 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm10 _ 8 _ = dm11
  have hm11 : dm11 =⋆ Body P (upd (upd (upd vs 8 s.regs.rdi.toBitVec.toInt) 6
      s.regs.rsi.toBitVec.toInt) 7 s.regs.r8.toBitVec.toInt) (upd ws 0
      s.regs.r9.toBitVec.toInt) X := by
    rw [← hA]; exact store_at (by daddr) (ws_store hm10 (i := 0) (by omega) _)
  clear hA h0 F0
  obtain ⟨bx2, hbx2, hx2, hx2s⟩ := owned_slot hm11 3 16 (P.r - 88) (by decide) rfl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at hx2 (by daddr)
  case h_len => exact hbx2
  case h_al => tactic =>
    have : (P.r - 136 + 48).toNat % 16 = 0 := by bv_omega
    simp (config := { zetaDelta := true }) only [isAligned, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, BitVec.add_zero, ofInt_i64,
      Int64.toBitVec_ofNat, this]; rfl
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm11 _ 16 _ = dm12
  have hm12 : dm12 =⋆ Body P (upd (upd (upd vs 8 s.regs.rdi.toBitVec.toInt) 6
      s.regs.rsi.toBitVec.toInt) 7 s.regs.r8.toBitVec.toInt) (upd ws 0
      s.regs.r9.toBitVec.toInt) X := by
    rw [← hA]; exact store_at (by daddr) (hx2s _)
  clear hA hx2 hx2s bx2 hbx2 hm6 hm7 hm8 hm9 hm10 hm11
  have e1 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes bn)) = BitVec.ofNat 64 P.n := by
    rw [hbnv, BitVec.ofInt_natCast, signExtend_ofNat32' hn]
  have e2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 cap)) = BitVec.ofInt 64 cap :=
    ofInt_bytes8 cap
  have e3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 0)) = 0#64 := by
    rw [ofInt_bytes8]; rfl
  have e4 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.pact.toNat : Int))) = P.pact := by
    rw [ofInt_bytes8, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact .done _ ⟨rfl, rfl, rfl, hm12, e3, e4, rfl, rfl, e1, e2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `cmp %rax, %rbp; jbe; test %rax, %rax; jne`: the `DYNALLOC1` test. -/
theorem seg_cmp (P : DP) (s : MachineData) (cap : Int)
    (hc0 : 0 ≤ cap) (hc1 : cap < 2 ^ 62) (hn : P.n < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 P.n)
    (hrax : s.regs.rax.toBitVec = BitVec.ofInt 64 cap) :
    Eventually (step1 chunk042.toExecutable) (fun st => (∃ fl, st.data = { s with status := fl }) ∧
      ((st.pc = chunk042.toExecutable.addrOf 32 ∧ (P.n : Int) ≤ cap) ∨
       (st.pc = chunk042.toExecutable.addrOf 238 ∧ cap < P.n ∧ cap ≠ 0) ∨
       (st.pc = chunk042.toExecutable.addrOf 25 ∧ cap = 0)))
      ⟨s, chunk042.toExecutable.addrOf 21⟩ := by
  have hcn : (BitVec.ofInt 64 cap).toNat = cap.toNat := by
    rw [BitVec.toNat_ofInt]; omega
  sym =>
  kstep 2
  tactic =>
  rename_i cv _
  have hcv : cv = s.regs.rbp.toBitVec - s.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]
  clear_value cv; subst hcv
  rw [jbe_cond_reg, hrbp, hrax]
  have hnn : (BitVec.ofNat 64 P.n).toNat = P.n := by rw [BitVec.toNat_ofNat]; omega
  rw [hnn, hcn]
  by_cases hle : P.n ≤ cap.toNat
  · simp only [hle, decide_true, ↓reduceIte]
    exact .done _ ⟨⟨_, rfl⟩, Or.inl ⟨rfl, by rw [← Int.toNat_of_nonneg hc0]; exact_mod_cast hle⟩⟩
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i tv _
    have htv : tv = BitVec.ofInt 64 cap := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self, hrax]
    clear_value tv; subst htv
    by_cases hz : cap = 0
    · subst hz
      simp only [show (BitVec.ofInt 64 0 == BitVec.zero 64) = true from rfl, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨⟨_, rfl⟩, Or.inr (Or.inr ⟨rfl, by trivial⟩)⟩
    · have hc : (BitVec.ofInt 64 cap == BitVec.zero 64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; apply hz
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofInt] at this
        simp [BitVec.zero] at this; omega
      simp only [hc, Bool.not_false, ↓reduceIte]
      exact .done _ ⟨⟨_, rfl⟩, Or.inr (Or.inl ⟨rfl, by rw [← Int.toNat_of_nonneg hc0]; exact_mod_cast Nat.lt_of_not_le hle, hz⟩)⟩

end Entry


end Track4.Sp.Fn.Doref
