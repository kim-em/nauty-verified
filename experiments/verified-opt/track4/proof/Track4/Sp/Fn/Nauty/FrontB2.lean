import Track4.Sp.Fn.Nauty.FrontB

/-!
# `nauty()`: indices 557 to 563, the `statsblk` stores

`grpsize2 = 0`, `numgenerators = 0`, `numorbits = n`, and the two `movups` of `xmm0 = 0`
(`numnodes`, `numbadleaves`; `tctotal`, `canupdates`); `rdi = fixedpts + 8 m`.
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

/-- The `statsblk` after indices 557 to 562. -/
abbrev fbT (T : StatsF → Int) (n : Nat) : StatsF → Int :=
  setF (setF (setF (setF (setF (setF (setF T .grpsize2 0) .numgenerators 0) .numorbits n)
    .numnodes 0) .numbadleaves 0) .tctotal 0) .canupdates 0

theorem fb_r8 (x : UInt64) (n : Nat) (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) : (BitVec.ofNat 32 x.toNat).toInt = (n : Int) := by
  have e : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, h, nb_toInt32 n hn]

theorem fb_len16 (a b : Int) : (Int.toBytes 8 a ++ Int.toBytes 8 b).length = 16 := by
  simp only [List.length_append, Int.toBytes_length]

theorem fb_z16 (z : BitVec 512) (hz : z.setWidth 128 = 0#128) :
    Int.toBytes 16 (BitVec.ofNat 128 z.toNat).toInt = Int.toBytes 8 0 ++ Int.toBytes 8 0 := by
  have e : BitVec.ofNat 128 z.toNat = z.setWidth 128 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, hz, show (0#128).toInt = 0 from rfl]
  simp only [toBytes_zero]
  rfl

/-- A 16-byte store into two adjacent 8-byte fields of the `statsblk`. -/
theorem fb_pst {sb : BitVec 64} {b : StatsF → Int} {F : Mem 64 → Prop} {m m' : Mem 64}
    {f g : StatsF} (h : m =⋆ (statsR sb).At b ⋆ F) (hfg : f ≠ g) (hwf : (statsR sb).width f = 8)
    (hwg : (statsR sb).width g = 8) (ha : (statsR sb).addr g = (statsR sb).addr f + 8#64)
    {x : BitVec 64} {w : Int} (hm' : m.storeInt x 16 w = m') (hx : x = (statsR sb).addr f)
    (hv : Int.toBytes 16 w = Int.toBytes 8 0 ++ Int.toBytes 8 0) :
    m' =⋆ (statsR sb).At (setF (setF b f 0) g 0) ⋆ F := by
  subst hm' hx
  exact pair_store (statsR sb) h hfg hwf hwg ha w 0 0 hv

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
theorem fb557 (s : MachineData) (T : StatsF → Int) (F : Mem 64 → Prop) (sb : BitVec 64)
    (M n p : Nat)
    (hm : s.dmem =⋆ (statsR sb).At T ⋆ F) (hr13 : s.regs.r13.toBitVec = sb)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (8 * M))
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hz : s.zmms.zmm0.setWidth 128 = 0#128) (hn : n < 2 ^ 31) (hM : M ≤ 1024) (hp : p < 2 ^ 47) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 563 ∧ FK s st.data ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.rax = s.regs.rax ∧
      st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rdx = s.regs.rdx ∧
      st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (p + 8 * M) ∧
      (st.data.dmem =⋆ (statsR sb).At (fbT T n) ⋆ F)) ⟨s, A 557⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq ((statsR sb).load hm .grpsize2) (by simp only [statsR, StatsF.off]; naddrs hr13)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hm1 := fb_st .grpsize2 hm hd1 (by simp only [StatsF.off]; naddrs hr13) rfl
  clear hd1
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Int.mul_one, ofInt_disp_zero, hrax, hrdx]
  have eD : BitVec.ofNat 64 p + BitVec.ofInt 64 ((BitVec.ofNat 64 (8 * M)).toInt * ((1 : Nat) : Int)) =
      BitVec.ofNat 64 (p + 8 * M) := by
    rw [show (((1 : Nat) : Int)) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt, ← BitVec.ofNat_add]
  try simp only [eD]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq ((statsR sb).load hm1 .numgenerators) (by simp only [statsR, StatsF.off]; naddrs hr13)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hm2 := fb_st .numgenerators hm1 hd2 (by simp only [StatsF.off]; naddrs hr13) rfl
  clear hd2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq ((statsR sb).load hm2 .numorbits) (by simp only [statsR, StatsF.off]; naddrs hr13)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hm3 := fb_st .numorbits hm2 hd3 (by simp only [StatsF.off]; naddrs hr13) rfl
  clear hd3
  rw [fb_r8 s.regs.r8 n hr8 hn] at hm3
  have hp1 := pair_load (statsR sb) hm3 (f := .numnodes) (g := .numbadleaves) (by decide) rfl rfl
    (by simp only [statsR, StatsF.off]; bv_omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hp1 (by simp only [statsR, StatsF.off]; naddrs hr13)
  case h_len => exact fb_len16 _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ _ _ = dm4
  have hm4 := fb_pst hm3 (f := .numnodes) (g := .numbadleaves) (by decide) rfl rfl
    (by simp only [statsR, StatsF.off]; bv_omega) hd4 (by simp only [statsR, StatsF.off]; naddrs hr13)
    (fb_z16 _ hz)
  clear hd4
  have hp2 := pair_load (statsR sb) hm4 (f := .tctotal) (g := .canupdates) (by decide) rfl rfl
    (by simp only [statsR, StatsF.off]; bv_omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hp2 (by simp only [statsR, StatsF.off]; naddrs hr13)
  case h_len => exact fb_len16 _ _
  kstep 0
  tactic =>
  generalize hd5 : Mem.storeInt dm4 _ _ _ = dm5
  have hm5 := fb_pst hm4 (f := .tctotal) (g := .canupdates) (by decide) rfl rfl
    (by simp only [statsR, StatsF.off]; bv_omega) hd5 (by simp only [statsR, StatsF.off]; naddrs hr13)
    (fb_z16 _ hz)
  clear hd5
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hm5⟩

set_option maxHeartbeats 1000000 in
/-- **Indices 563 to 568** (to `memset`'s entry): `fixedpts < fixedpts + 8 m`, so the
`jae 40472b` skip at `0x404767` is not taken; `m` is spilled to the frame slot `0x08`. -/
theorem fb563 (s : MachineData) (fv : FrF → Int) (Q : Mem 64 → Prop) (sp : BitVec 64) (M p : Nat)
    (hm : s.dmem =⋆ (frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 136)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (p + 8 * M))
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (8 * M))
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 M)
    (hp : p + 8 * M ≤ 2 ^ 47) (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseMemset ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
      st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
      st.data.regs.r8 = s.regs.r8 ∧ st.data.rom = s.rom ∧
      st.data.regs.rdi.toBitVec = BitVec.ofNat 64 p ∧
      st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧ st.data.regs.rdx.toBitVec.toNat = 8 * M ∧
      (st.data.dmem =⋆ RetCell (A 569) (sp - 144) ⋆
        ((frR (sp - 136)).At (setF fv .l08 (lo4 (fv .l08) M)) ⋆ Q))) ⟨s, A 563⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vs st
  have hcf : st.cf = true := by
    simp (config := { zetaDelta := true }) only [st, vs]
    simp only [show ∀ x : BitVec 64, x.unsigned = (x.toNat : Int) from fun _ => rfl]
    rw [cond_b64]
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, hrax, hrdi]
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
      BitVec.setWidth_eq, hrdi, hrdx]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [vx, BitVec.xor_self]
  clear_value vd vx; subst hvd hvx
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (slot_lo4 hm .l08 rfl) (by naddrs hsp)
  case h_len => exact nb_take4_len _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hf1 := slot_st4' hm .l08 rfl hd1 (by naddrs hsp) M (by
    have : s.regs.rcx.toNat = M := by rw [← UInt64.toNat_toBitVec, hrcx]; simp; omega
    simp only [BitVec.toNat_ofNat, BitVec.ofNat_toNat, UInt64.toNat_toBitVec, this]
    try rw [Nat.mod_eq_of_lt (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    rw [nb_toInt32 M (by omega)])
  clear hd1
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (sep_swap hf1)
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
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ (A 569).toBitVec.toInt
  refine .done _ ⟨by rw [memsetA]; aval, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by show s.regs.rdx.toBitVec.toNat = 8 * M; rw [hrdx]; simp; omega, ?_⟩
  exact nb_sep_ac (by ac_rfl) hst

end

end Track4.Sp.Fn.NautyBody
