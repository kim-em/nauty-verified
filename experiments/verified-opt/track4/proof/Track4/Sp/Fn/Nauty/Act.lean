import Track4.Sp.Fn.Nauty.Top3
import Track4.Sp.Fn.Nauty.Slot4

/-!
# `nauty()`: indices 768 to the `memset` of `active` (index 936)

`active_arg == NULL` (`r13 = 0`), so `je 404cf0` is taken (the `active_arg != NULL` copy loop at
`0x404ac0..` is not reached); `EMPTYSET(active, m)`: `M > 0`, so the `jae 404d2e` skip is not
taken; `m`, `n`, `0` are spilled to the frame slots `0x28`, `0x10`, `0x08` (4-byte stores).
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

theorem nb_sep_ac {m : Mem 64} {P Q : Mem 64 → Prop} (e : P = Q) (h : m =⋆ P) : m =⋆ Q := e ▸ h

theorem memsetA : sparseMemset = 0x401950 := by
  rw [sparseMemset, ← chunk004_addrOf' 0 (by decide)]; decide

theorem slot_st4' {a : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) (hw : f.width = 8) {x : BitVec 64} {v : Int}
    {m' : Mem 64} (hm' : m.storeInt x 4 v = m') (hx : x = a + BitVec.ofNat 64 f.off) (v' : Int)
    (hv : v = v') : m' =⋆ (frR a).At (setF b f (lo4 (b f) v')) ⋆ F :=
  hv ▸ slot_st4 h f hw hm' hx

theorem nb_toInt32 (x : Nat) (hx : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = (x : Int) := by
  rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- **Indices 768 to 936** (to `memset`'s entry). -/
theorem m768 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (M n p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hbm : b .m = M) (hba : b .active = p)
    (hr13 : s.regs.r13.toBitVec = 0#64) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n)
    (hrcx : s.regs.rcx.toBitVec = 0#64)
    (hp0 : 0 < p) (hp : p + 8 * M ≤ 2 ^ 47) (hM0 : 0 < M) (hM : M ≤ 1024) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseMemset ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r14 = s.regs.r14 ∧
      st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r13.toBitVec = BitVec.ofNat 64 p ∧
      st.data.regs.rdi.toBitVec = BitVec.ofNat 64 p ∧
      st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧ st.data.regs.rdx.toBitVec.toNat = 8 * M ∧
      (st.data.dmem =⋆ RetCell (A 937) (sp - 144) ⋆ (nautyR.At b ⋆
        ((frR (sp - 136)).At (setF (setF (setF fv .l28 (lo4 (fv .l28) M)) .l10 (lo4 (fv .l10) n))
          .l08 (lo4 (fv .l08) 0)) ⋆ Q)))) ⟨s, A 768⟩ := by
  have h1 := nautyR.load hm .m
  rw [hbm] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.m = 4 from rfl, lo32_val M (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, UInt64.toNat, hr13]
  clear_value vt; subst hvt
  try simp only [show ((0#64) == BitVec.zero 64) = true from rfl]
  sym =>
  kstep 1
  tactic =>
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
  have h2 := nautyR.load hm .active
  rw [hba] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.active = 8 from rfl, q8_val p (by omega)]
  have eM : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.signExtend 64 (BitVec.ofNat 32
      (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat)).toNat).toNat = BitVec.ofNat 64 M := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.ofNat_toNat, BitVec.ofNat_toNat]
    simp only [BitVec.setWidth_eq]
    exact sext_small _ (by simp; omega)
  have e8 : BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true, eM, e8]
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Int.mul_one, ofInt_disp_zero]
  have eD : BitVec.ofNat 64 p + BitVec.ofInt 64 ((BitVec.ofNat 64 (8 * M)).toInt * ((1 : Nat) : Int)) =
      BitVec.ofNat 64 (p + 8 * M) := by
    rw [show (((1 : Nat) : Int)) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt, ← BitVec.ofNat_add]
  simp only [eD]
  sym =>
  kstep 1
  tactic =>
  rename_i vs st
  have hcf : st.cf = true := by
    simp (config := { zetaDelta := true }) only [st, vs]
    simp only [show ∀ x : BitVec 64, x.unsigned = (x.toNat : Int) from fun _ => rfl]
    rw [cond_b64]
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  clear_value st vs
  sym =>
  kstep 1
  tactic =>
  simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i vd _ vx _
  have hvd : vd = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [vd, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [vx, BitVec.xor_self]
  clear_value vd vx; subst hvd hvx
  have hf := sep_swap hm
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (slot_lo4 hf .l28 rfl) (by naddrs hsp)
  case h_len => exact nb_take4_len _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hf1 := slot_st4' hf .l28 rfl hd1 (by naddrs hsp) M (by
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_toNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), nb_toInt32 M (by omega)])
  clear hd1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (slot_lo4 hf1 .l10 rfl) (by naddrs hsp)
  case h_len => exact nb_take4_len _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hf2 := slot_st4' hf1 .l10 rfl hd2 (by naddrs hsp) n (by
    have : s.regs.r8.toNat = n := by rw [← UInt64.toNat_toBitVec, hr8]; simp; omega
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_toNat, UInt64.toNat_toBitVec, this]
    try rw [Nat.mod_eq_of_lt (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    rw [nb_toInt32 n hn])
  clear hd2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (slot_lo4 hf2 .l08 rfl) (by naddrs hsp)
  case h_len => exact nb_take4_len _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hf3 := slot_st4' hf2 .l08 rfl hd3 (by naddrs hsp) 0 (by
    have : s.regs.rcx.toNat = 0 := by rw [← UInt64.toNat_toBitVec, hrcx]; rfl
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_toNat, UInt64.toNat_toBitVec, this]
    rfl)
  clear hd3
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (pull3 hf3)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ (A 937).toBitVec.toInt
  refine .done _ ⟨by rw [memsetA]; aval, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by show (BitVec.ofNat 64 (8 * M)).toNat = 8 * M; simp; omega, ?_⟩
  exact nb_sep_ac (by ac_rfl) hst

/-- The frame after `m768`'s three spills. -/
abbrev fvM (fv : FrF → Int) (M n : Nat) : FrF → Int :=
  setF (setF (setF fv .l28 (lo4 (fv .l28) M)) .l10 (lo4 (fv .l10) n)) .l08 (lo4 (fv .l08) 0)

set_option maxHeartbeats 1000000 in
/-- **Indices 768 to 937 in the process**: `EMPTYSET(active, m)` through `sparse_memset_spec`. -/
theorem pm768 (os : OS) (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (vs : Nat → Int)
    (Q : Mem 64 → Prop) (sp : BitVec 64) (M n p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) vs M ⋆ Q))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hal : (sp - 144).toNat % 16 = 8) (hdf : s.df = false)
    (hbm : b .m = M) (hba : b .active = p)
    (hr13 : s.regs.r13.toBitVec = 0#64) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n)
    (hrcx : s.regs.rcx.toBitVec = 0#64)
    (hp0 : 0 < p) (hp : p + 8 * M ≤ 2 ^ 47) (hM0 : 0 < M) (hM : M ≤ 1024) (hn : n < 2 ^ 31) :
    Eventually (Proc.step sparseImage) (Pt (A 937) (fun os' d => os' = os ∧
      d.regs.rsp.toBitVec = sp - 136 ∧ d.df = false ∧
      d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15 ∧ d.regs.r13.toBitVec = BitVec.ofNat 64 p ∧
      (d.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At (fvM fv M n) ⋆ (Owned 8 (sp - 144) ⋆
        (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) M ⋆ Q))))))
      ⟨⟨s, A 768⟩, os, none⟩ := by
  have hkm : 8 * M ≤ 2 ^ 64 := by omega
  have h2 := pt_call (pt_run (os := os) (m768 s b fv _ sp M n p hm hsp hbm hba hr13 hr8 hrcx hp0 hp
      hM0 hM hn))
    (sparse_memset_spec (BitVec.ofNat 64 p) 0 (8 * M)
      (nautyR.At b ⋆ ((frR (sp - 136)).At (fvM fv M n) ⋆ Q)) (A 937))
    (fun σ ⟨hx, _, hpc, hsp', hdf', _, _, _, _, _, _, hdi, hsi, hdx, hm'⟩ => ⟨hx, hpc,
      ⟨⟨by show σ.m.data.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp']; exact hal,
        by rw [hdf']; exact hdf, by
          rw [hsp']
          refine retcell_res0 (nb_sep_ac (by ac_rfl) (CellsAt.owned_sep (R := RetCell (A 937)
            (sp - 144) ⋆ (nautyR.At b ⋆ ((frR (sp - 136)).At (fvM fv M n) ⋆ Q))) hkm
            (nb_sep_ac (by unfold fvM; ac_rfl) hm')))⟩, hdi, hsi, by rw [hdx]⟩⟩)
  refine eventually_weaken _ _ _ _ (fun σ4 ⟨hx4, hpc4, σ3, ⟨_, ho3, _, hsp3, hdf3, k1, k2, k3, k4, k5,
    k13, _⟩, ho4, ⟨hsp4, hdf4, ⟨c1, c2, c3, c4, c5, c6⟩, hm4⟩, _⟩ => ⟨hx4, hpc4, ho4.trans ho3,
      by rw [hsp4, hsp3]; bv_omega, hdf4, by rw [c1, k1], by rw [c2, k2], by rw [c3, k3],
      by rw [c5, k4], by rw [c6, k5], by rw [c4, k13], ?_⟩) h2
  rw [hsp3] at hm4
  have hm5 := res0_owned hm4
  rw [← Zeros, CellsAt.zeros 8 M _ hkm] at hm5
  exact nb_sep_ac (by ac_rfl) hm5

end

end Track4.Sp.Fn.NautyBody
