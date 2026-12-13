import Track4.Sp.Fn.Doref.Slots

/-!
# `doref`: `DYNALLOC1(int, workperm, workperm_sz, n, "doref")`

* `seg_free` (`L407790`): `free(workperm)`, up to `free`'s entry.
* `seg_jmp` (after `free`): back to `L407461`.
* `seg_alloc` (`L407461`): `workperm_sz = n; nauty_zalloc(4 n)`, up to its entry.
* `seg_stored` (after `nauty_zalloc`): `workperm = p`; `p ≠ 0`, so `alloc_error` (`0x4078b4`) is not
  reached; on to `L407485`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState
open Track4.Sp.IO (rip_addr ite_True' ite_False')

section Alloc
attribute [local instance] chunk042_layout

theorem c42a240 : chunk042.toExecutable.addrOf 240 = 0x4077e7 := by decide
theorem c42a28 : chunk042.toExecutable.addrOf 28 = 0x4074c0 := by decide
theorem c42a30 : chunk042.toExecutable.addrOf 30 = 0x4074cc := by decide

/-- The callee-saved registers and `df` are `s`'s. -/
def Kept (s s' : MachineData) : Prop :=
  s'.df = s.df ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧
    s'.regs.r12 = s.regs.r12 ∧ s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧
    s'.regs.r15 = s.regs.r15

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407790: mov workperm, %rdi; call free`. -/
theorem seg_free (P : DP) (s : MachineData) (vs ws : Nat → Int) (cap p : Int) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = P.r - 136) (hm : s.dmem =⋆ Body P vs ws (XW cap p Y)) :
    Eventually (step1 chunk042.toExecutable) (fun st =>
      st.pc = chunk042.toExecutable.addrOf 241 + -22908 ∧
      st.data.regs.rsp.toBitVec = P.r - 144 ∧ Kept s st.data ∧
      (st.data.dmem =⋆ Body P (upd vs 4 (chunk042.toExecutable.addrOf 241).toBitVec.toInt) ws
        (XW cap p Y)))
      ⟨s, chunk042.toExecutable.addrOf 238⟩ := by
  obtain ⟨Fp, hp⟩ := xw_p_load hm
  obtain ⟨F4, h4⟩ := vs_load hm (i := 4) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c42a240]
    exact sep_at hp (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at h4 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vr
  have hvr : vr = cellAddr 8 (P.r - 176) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value vr; subst hvr
  exact .done _ ⟨rfl, by simp only [cellAddr]; bv_omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    vs_store hm (i := 4) (by omega) _⟩

set_option maxHeartbeats 4000000 in
/-- After `free`: `jmp L407461`. -/
theorem seg_jmp (s : MachineData) :
    Eventually (step1 chunk042.toExecutable) (fun st =>
      st.pc = chunk042.toExecutable.addrOf 25 ∧ st.data = s)
      ⟨s, chunk042.toExecutable.addrOf 241⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407461: lea (,%rbp,4), %rdi; mov %rbp, workperm_sz; call nauty_zalloc`. -/
theorem seg_alloc (P : DP) (s : MachineData) (vs ws : Nat → Int) (cap p : Int) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = P.r - 136) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 P.n)
    (hn : P.n < 2 ^ 31) (hm : s.dmem =⋆ Body P vs ws (XW cap p Y)) :
    Eventually (step1 chunk042.toExecutable) (fun st =>
      st.pc = chunk042.toExecutable.addrOf 29 + -21589 ∧
      st.data.regs.rsp.toBitVec = P.r - 144 ∧ Kept s st.data ∧
      st.data.regs.rdi.toNat = 4 * P.n ∧
      (st.data.dmem =⋆ Body P (upd vs 4 (chunk042.toExecutable.addrOf 29).toBitVec.toInt) ws
        (XW P.n p Y)))
      ⟨s, chunk042.toExecutable.addrOf 25⟩ := by
  obtain ⟨Fc, hc⟩ := xw_cap_load hm
  have hv : s.regs.rbp.toBitVec.toInt = (P.n : Int) := by
    rw [hrbp, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    split <;> omega
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c42a28]
    exact sep_at hc (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ Body P vs ws (XW P.n p Y) := by
    rw [← hA, hv]
    exact store_at (by simp only [address_size, rip_addr, c42a28]; decide) (xw_cap_store hm _)
  obtain ⟨F4, h4⟩ := vs_load hm1 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at h4 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vr
  have hvr : vr = cellAddr 8 (P.r - 176) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value vr; subst hvr
  refine .done _ ⟨rfl, by simp only [cellAddr]; bv_omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
    vs_store hm1 (i := 4) (by omega) _⟩
  show (BitVec.setWidth 64 _ : BitVec 64).toNat = _
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
    BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero,
    ofInt_i64, Int64.toBitVec_ofNat, hrbp, BitVec.ofInt_ofNat, BitVec.ofInt_natCast]
  bv_omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After `nauty_zalloc`: `mov %rax, workperm; test %rax, %rax; je L40785f`. The block `p` is not
null, so `alloc_error` (`L40785f`, the `call` at `0x4078b4`) is not reached: on to `L407485`. -/
theorem seg_stored (P : DP) (s : MachineData) (vs ws : Nat → Int) (cap p : Int) (Y : Mem 64 → Prop)
    (q : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q) (hq0 : 0 < q) (hq : q < 2 ^ 47)
    (hm : s.dmem =⋆ Body P vs ws (XW cap p Y)) :
    Eventually (step1 chunk042.toExecutable) (fun st =>
      st.pc = chunk042.toExecutable.addrOf 32 ∧ st.data.regs.rsp = s.regs.rsp ∧ Kept s st.data ∧
      st.data.regs.r13 = s.regs.r13 ∧
      (st.data.dmem =⋆ Body P vs ws (XW cap q Y)))
      ⟨s, chunk042.toExecutable.addrOf 29⟩ := by
  obtain ⟨Fp, hp⟩ := xw_p_load hm
  have hv : s.regs.rax.toBitVec.toInt = (q : Int) := by
    rw [hrax, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    split <;> omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c42a30]
    exact sep_at hp (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ Body P vs ws (XW cap q Y) := by
    rw [← hA, hv]
    exact store_at (by simp only [address_size, rip_addr, c42a30]; decide) (xw_p_store hm _)
  sym =>
  kstep 2
  tactic =>
  rename_i tv _
  have htv : tv = BitVec.ofNat 64 q := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self, hrax]
  clear_value tv; subst htv
  have hc : (BitVec.ofNat 64 q == BitVec.zero 64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.zero] at this; omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hm1⟩

end Alloc

end Track4.Sp.Fn.Doref
