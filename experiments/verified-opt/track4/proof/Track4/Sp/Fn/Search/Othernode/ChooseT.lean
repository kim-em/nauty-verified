import Track4.Sp.Fn.Search.Othernode.Target
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Rip2
import Track4.Sp.Fn.Search.Firstpath.Choose2
import Track4.Sp.Fn.Search.Firstpath.Focus
import Track4.Sp.Fn.Search.Othernode.CmpLib

/-!
# `othernode0`: the blocks around `maketargetcell` (`chooseTarget false`)

* `oseg_tct` (`L402ad9`, 563 to 83): `tctotal += tcsz`, `r8d = numcells`.
* `oseg_ru` (561 to 563): after the unhinted call, `eax` = the low half of `v08`.
* `oseg_h1` (632 to 563): after the hinted call; `eqlev_first := level - 1` if the cell differs
  from `firsttc[level]`.
* `oseg_t5` (`L402389`, 103): to `L4028e0` (442) if `eqlev_first == level`, else (`getcanon = 1`,
  so the `je` to `L4025d0` is not taken) to `L4023a3` (109).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr storeInt_val idx_addr' stats_tctotal
  add_bytes8' statics_tc_load)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem ofInt_lo4 (x v : Int) : BitVec.ofInt 32 (lo4 x v) = BitVec.ofInt 32 x := by
  rw [← Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, lo4_low, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]

theorem cmp_iz32 {a : Nat} {x : Int} (ha : a < 2147483648) (hx1 : -1 ≤ x)
    (hx2 : x < 2147483648) :
    ((BitVec.ofInt 32 x - BitVec.ofNat 32 a) == BitVec.zero 32) = decide (x = a) := by
  rw [← cmp_zi32 ha hx1 hx2, cond_z32, cond_z32]; exact decide_eq_decide.2 eq_comm

theorem u64_toNat_mk (v : BitVec 64) : ({ toBitVec := v } : UInt64).toNat = v.toNat := rfl

theorem ofNat32_setWidth (x : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402ad9` (563 to 83): `tctotal += tcsz`, `r8d = numcells`, `jmp L402349`. -/
theorem oseg_tct (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (k : Nat) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hk : b .tcsz = k) (hkn : k ≤ n)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 83 ∧
      OBody E b (NautyStatics S ctx { st with tctotal := st.tctotal + k } pre nsp chain ⋆ Y) t.data ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .nc) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 563⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hnl := hS.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .stats
  obtain ⟨Fk, hfk⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .tcsz⟩
  obtain ⟨Fp, hfp⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .nc⟩
  obtain ⟨F2, h2⟩ := (stats_tctotal k hm1).1
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a565]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats)
      (bssOf S n st nsp (chainHead chain) fr1 .stats))) = S.stats := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfk (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfp (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have ek : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes OP.tcsz.width (b OP.tcsz)))) =
      BitVec.ofNat 64 k := by
    rw [hk, show OP.tcsz.width = 4 from rfl, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact Track4.Sp.Fn.signExtend_ofNat32 (by omega)
  simp only [ek]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hv1' : Int.toBytes 8 v1.toInt = Int.toBytes 8 ((st.tctotal + k : Nat) : Int) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact add_bytes8' _ _
  clear_value v1
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm2 : dm1 =⋆ NautyStatics S ctx { st with tctotal := st.tctotal + k } pre nsp chain ⋆
      (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
    rw [← hA]
    exact store_at (a' := S.stats + 0x30#64) (by daddr) ((stats_tctotal k hm1).2 _ hv1')
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, fp_conv (by ac_rfl) hm2, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [show OP.nc.width = 4 from rfl, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 561 to 563, after the unhinted `maketargetcell`: `eax` = the low half of `v08`, and
the argument area is popped. -/
theorem oseg_ru (E : Env) (b : OP → Int) (X : Mem 64 → Prop) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 64) (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 563 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rsp.toBitVec = E.a ∧ t.data.df = s.df ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .v08) ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 561⟩ := by
  obtain ⟨F, h⟩ := obody_load4 hm .v08 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i rsp1 _
  have hr1 : rsp1 = E.a := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]
    bv_omega
  clear_value rsp1
  subst hr1
  sym =>
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, by
    simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq],
    rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ret_val {r : Int} {j : Nat} (hj : j < 2 ^ 31) (h : BitVec.ofInt 32 r = BitVec.ofNat 32 j) :
    (BitVec.ofNat 32 (BitVec.ofNat 64
      (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 r)))).toNat).toNat).toInt
      = j := by
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, h]
  rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402389` (103): to `L4028e0` (442) if `eqlev_first == level`; else `getcanon = 1`, so the
`je` to `L4025d0` is not taken, and on to `L4023a3` (109). -/
theorem oseg_t5 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (hl : level < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if st.eqlevFirst = level then chunk019.toExecutable.addrOf 442
        else chunk019.toExecutable.addrOf 109) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      (st.eqlevFirst = level → t.data.regs.rax = s.regs.rax))
      ⟨s, chunk019.toExecutable.addrOf 103⟩ := by
  have hsc := (NautyStatics.open hm).1.scalars
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .eqlevFirst
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .getcanon
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a105]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hz : (d == BitVec.zero 32) = decide (level = st.eqlevFirst) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hb32, show nautyR.width .eqlevFirst = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr1 .eqlevFirst = ((st.eqlevFirst : Nat) : Int) from rfl,
      Track4.Sp.IO.ofInt_cell4]
    exact eq32n (a := level) (c := st.eqlevFirst) (by omega) (by omega)
  clear_value d
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hq : level = st.eqlevFirst
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a107]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rw [show nautyR.width .getcanon = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .getcanon = ((1 : Nat) : Int) from rfl,
      Track4.Sp.IO.ofInt_cell4]
    sym =>
    kstep 2
    tactic =>
    rename_i x _
    have hz2 : (x == BitVec.zero 32) = false := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]; rfl
    clear_value x
    simp only [hz2, Bool.false_eq_true, ite_false]
    exact .done _ ⟨by simp [Ne.symm hq], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, fun h => absurd h (Ne.symm hq)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 632 to `L402ad9` (563), after the hinted `maketargetcell`: pop the argument area;
if the chosen cell differs from `firsttc[level]`, `eqlev_first := level - 1` (the `ret` slot);
`eax` = the low half of `s10`. -/
theorem oseg_h1 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level pos : Nat) (hl1 : 1 ≤ level) (hln : level ≤ n) (hpn : pos < n)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 64)
    (hv08 : b .v08 = (level : Int)) (hpos : b .tc = (pos : Int))
    (hret : BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1))
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 563 ∧
      OBody E b (NautyStatics S ctx (if st.firsttc[level]! = (pos : Int) then st
        else { st with eqlevFirst := level - 1 }) pre nsp chain ⋆ Y) t.data ∧
      t.data.regs.rsp.toBitVec = E.a ∧ t.data.df = s.df ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .s10) ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 632⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hsi := (NautyStatics.open hm1).1
  have hS := (NautyStatics.open hm1).2.1
  have hnl := hS.nlt
  have hft := hsi.firsttcRange level (by omega)
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .firsttc
  obtain ⟨Fv, hfv⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .v08⟩
  obtain ⟨Fp, hfp⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .tc⟩
  obtain ⟨F3, h3⟩ := statics_tc_load hm1 (i := level) (by omega)
  obtain ⟨Fs, hfs⟩ := obody_load4 hm .s10 rfl
  obtain ⟨Fr, hfr⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .ret⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a633]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firsttc)
      (bssOf S n st nsp (chainHead chain) fr1 .firsttc))) = S.pTC := by
    rw [show nautyR.width .firsttc = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 1
  tactic =>
  rename_i rsp1 _
  have hr1 : rsp1 = E.a := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]
    bv_omega
  clear_value rsp1
  subst hr1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfv (by simp (config := { zetaDelta := true }) only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have er : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes OP.v08.width (b OP.v08))) =
      BitVec.ofNat 64 level := by
    rw [show OP.v08.width = 8 from rfl, ofInt_bytes8, hv08, BitVec.ofInt_natCast]
  simp only [er]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfp (by simp (config := { zetaDelta := true }) only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by exact idx_addr' rfl (by omega) (by decide))
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfs (by simp (config := { zetaDelta := true }) only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i d fl
  have htc2 : st.firsttc[level]! < 2147483648 := by
    refine Int.lt_of_lt_of_le hft.2 ?_
    show ((n : Nat) : Int) ≤ 2147483648
    omega
  have hz : (d == BitVec.zero 32) = decide (st.firsttc[level]! = (pos : Int)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, hpos, show OP.tc.width = 4 from rfl, intsZ,
      BitVec.ofInt_natCast, u64_toNat_mk, ofNat32_setWidth]
    exact cmp_iz32 (a := pos) (x := st.firsttc[level]!) (by omega) hft.1 htc2
  clear_value d
  simp only [hz]
  have hrax : ∀ v : BitVec 64, v = BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes
      (Int.toBytes 4 (b .s10)))) → v.setWidth 32 = BitVec.ofInt 32 (b .s10) := by
    rintro v rfl
    simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  by_cases hq : st.firsttc[level]! = (pos : Int)
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨rfl, hm, rfl, rfl, hrax _ rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨fr5, F5, h5⟩ := NautyStatics.load hm1 .eqlevFirst
    sym =>
    kstep 1
    case h_mem => tactic =>
      exact sep_at hfr (by simp (config := { zetaDelta := true }) only [OP.off]; daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a641]
      exact sep_at h5 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA2 : Mem.storeInt s.dmem _ 4 _ = dm2
    have hsi' : SInv { st with eqlevFirst := level - 1 } :=
      sinv_ofRest hsi { hsi.rest with scalars := by have := hsi.scalars; simp only; omega } rfl rfl
    have hm6 : dm2 =⋆ NautyStatics S ctx { st with eqlevFirst := level - 1 } pre nsp chain ⋆
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
      rw [← hA2]
      refine storeInt_val (v' := ((level - 1 : Nat) : Int)) ?_ ?_
      · rw [show OP.ret.width = 4 from rfl]
        exact ret_val (by omega) hret
      refine store_at ?_ (NautyStatics.store hm1 .eqlevFirst _ hsi'
        (fun fr => ⟨fr, bssOf_setF_eqlevFirst (level - 1)⟩) rfl)
      simp only [address_size, rip_addr, c19a641]; decide
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, fp_conv (by ac_rfl) hm6, rfl, rfl, hrax _ rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

end C
end Track4.Sp.Search.Othernode
