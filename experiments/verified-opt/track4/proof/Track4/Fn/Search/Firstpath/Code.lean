import Track4.Fn.Search.Firstpath.Focus

/-!
# `firstpathnode0`: the code store and the `qinvar` test (index 46 to 58)

`firstcode[level] = code` (`recordFirst`), `0x08(%rsp) = 2 * level`, the 96-byte area popped,
and `qinvar = 0` (doref's post), so `jle` at index 54 is taken to `L40309d` (index 58).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem toBytes_congr {k : Nat} {x y : Int} (h : x % 2 ^ (8 * k) = y % 2 ^ (8 * k)) :
    Int.toBytes k x = Int.toBytes k y := by
  rw [← Int.toBytes_emod k x, ← Int.toBytes_emod k y]; simp only [Int.take, h]

/-- `lea (%rbp,%rbp,1)` with `rbp = level`. -/
theorem lea2_val {level : Nat} (hl : level < 2 ^ 31) {x : BitVec 64}
    (hx : x = BitVec.ofNat 64 level) :
    (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 64
      (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 ((BitVec.ofNat 64 x.toNat).toInt * 1) +
        BitVec.ofInt 64 (Int64.toInt 0))).toNat).toNat).toInt = ((2 * level : Nat) : Int) := by
  subst hx
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofNat 64 level).toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 level).toNat).toInt * 1) +
        BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (2 * level) := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, Int.mul_one]
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 by decide, BitVec.add_zero]
    bv_omega
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    toInt_ofNat64 (by omega)]

/-- A scaled-index address `p + x * k` with `x = i`. -/
theorem idx_addr' {p x : BitVec 64} {i k : Nat} (hx : x = BitVec.ofNat 64 i) (hi : i < 2 ^ 31)
    (hk : k ≤ 8) :
    p + BitVec.ofNat 64 (k * i) = BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 p.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 x.toNat).toInt * (k : Int)) + BitVec.ofInt 64 (Int64.toInt 0)) := by
  subst hx
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 by decide, BitVec.add_zero,
    toInt_ofNat64 (by omega), ← Int.natCast_mul, BitVec.ofInt_natCast, Nat.mul_comm]

/-- The low 16 bits of a 4-byte cell holding a small code. -/
theorem cx_val {code : Nat} (hc : code < 32768) :
    (BitVec.ofNat 16 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32
      (Int.ofBytes (Int.toBytes 4 (code : Int))))).toNat).toNat).toInt = (code : Int) := by
  rw [ofBytes_toBytes, Int.take, Int.emod_eq_of_lt (by omega) (by omega), BitVec.ofInt_natCast,
    BitVec.ofNat_toNat]
  have e : BitVec.setWidth 16 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 code)).toNat) =
      BitVec.ofNat 16 code := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  split <;> omega

theorem storeInt_val {m : Mem 64} {a : BitVec 64} {k : Nat} {v v' : Int} {Q : Mem 64 → Prop}
    (h : v = v') (H : m.storeInt a k v' =⋆ Q) : m.storeInt a k v =⋆ Q := h ▸ H

section C
attribute [local instance] chunk020_layout

theorem c20a47 : chunk020.toExecutable.addrOf 47 = 0x403068 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem seg_code (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level code : Nat) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 96)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 level) (hl : level < n + 2)
    (hc : code < 32767) (hq : b .qinv = 0) (hcode : b .rcode = code)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 58 ∧ t.data.regs.rsp.toBitVec = E.a ∧
      t.data.df = s.df ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      Body E (setF b .v08 (2 * level : Nat))
        (NautyStatics S ctx (Hex.GraphIso.Nauty.recordFirst level code st) pre nsp chain ⋆ Y) t.data)
      ⟨s, chunk020.toExecutable.addrOf 46⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .firstcode
  have hS := (NautyStatics.open hm1).2.1
  have hsi := (NautyStatics.open hm1).1
  have hnl := hS.nlt
  obtain ⟨Fc, hfc⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .rcode⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a47]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firstcode)
      (bssOf S n st nsp (chainHead chain) fr1 .firstcode))) = S.pFC := by
    rw [show nautyR.width .firstcode = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hfc (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨Fv, hfv⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .v08⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfv (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm2 : dm1 =⋆ (frameR E.a).At (setF b .v08 ((2 * level : Nat) : Int)) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA1]
    refine storeInt_val (lea2_val (by omega) hrbp) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm0 .v08 _)
  have hm3 : dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At (setF b .v08 ((2 * level : Nat) : Int)) ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨F3, h3⟩ := statics_fc_load hm3 hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by
      exact idx_addr' hrbp (by omega) (by decide))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 2 _ = dm2
  have hsi3 : SInv { st with firstcode := st.firstcode.set! level code } :=
    { hsi with
      codesSmall := fun j hj => ⟨(codes_set hsi.rest (by omega : code < 32768)).1 j hj,
        (hsi.codesSmall j hj).2⟩
      firstcodeSize := by simp only [Array.size_set!]; exact hsi.firstcodeSize }
  have hm4 : dm2 =⋆ NautyStatics S ctx (Hex.GraphIso.Nauty.recordFirst level code st) pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At (setF b .v08 ((2 * level : Nat) : Int)) ⋆ Outer E)) := by
    rw [← hA2]
    refine storeInt_val (v' := (code : Int)) (by rw [hcode]; exact cx_val (by omega)) ?_
    exact store_at (idx_addr' hrbp (by omega) (by decide)).symm (statics_fc_store hm3 hl code hsi3)
  have hm5 : dm2 =⋆ (frameR E.a).At (setF b .v08 ((2 * level : Nat) : Int)) ⋆
      (Outer E ⋆ (NautyStatics S ctx (Hex.GraphIso.Nauty.recordFirst level code st) pre nsp chain ⋆
        Y)) := fp_conv (by ac_rfl) hm4
  obtain ⟨Fq, hfq⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, frame_load hm5 .qinv⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfq (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [setF_ne _ _ (by decide), hq]
  sym =>
  kstep 2
  tactic =>
  rename_i rsp1 fl1 t1 af1
  have hr1 : rsp1 = E.a := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', hrsp]
    bv_omega
  have ht1 : t1 = 0#32 := by
    simp (config := { zetaDelta := true }) only
    decide
  clear_value rsp1 t1
  subst hr1 ht1
  sym =>
  kstep 1
  tactic =>
  simp only [show ((0#32).msb != false || 0#32 == BitVec.zero 32) = true by decide, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm5⟩

end C

/-- The node's state after the code is recorded (`recordFirst`). -/
abbrev st3 {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n) : Search n :=
  Hex.GraphIso.Nauty.recordFirst level
    (Hex.GraphIso.Nauty.refine ctx level st.lab st.ptn st.active nc).longcode (st2 ctx level nc st)

/-- At `L40309d` (index 58), after the code store. -/
def AtCode (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx (st3 ctx level nc st) pre nsp chain ⋆ (Heap ⋆ Z)) s ∧ Saved E b ∧
    b .nc = (Hex.GraphIso.Nauty.refine ctx level st.lab st.ptn st.active nc).numcells ∧
    b .tcThis = nd.1.toInt ∧ b .v08 = ((2 * level : Nat) : Int) ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r13 = E.t.regs.rdi ∧ s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 level ∧
    s.regs.r12 = E.t.regs.r12

/-- `rbp = (long) level`. -/
theorem rbp_level {x y : BitVec 64} {level : Nat} (hl : level < 2 ^ 31)
    (hy : y.setWidth 32 = BitVec.ofNat 32 level)
    (hx : x = BitVec.signExtend 64 (BitVec.ofNat 32 y.toNat)) : x = BitVec.ofNat 64 level := by
  rw [hx, BitVec.ofNat_toNat, hy]
  exact Track4.Fn.signExtend_ofNat32 hl

/-- **The code store and the `qinvar` test** (index 46 to 58). -/
theorem code_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hln : level ≤ n)
    (hA : AtRef E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', AtCode E S ctx st pre nsp chain0 level nc Z s' → Tabs s' →
      Eventually (Proc.step denseImage) G
        ⟨⟨s', (letI := chunk020_layout; chunk020.toExecutable.addrOf 58)⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 46)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbq, hbc, hbtc, hrsp, hdf, hr15, hr13,
    hr14, hrbx, hrbp, hr12⟩ := hA
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx (st2 ctx level nc st) pre nsp chain ⋆
        (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hS.nlt
  have hrbp' : s.regs.rbp.toBitVec = BitVec.ofNat 64 level :=
    rbp_level (by omega) (by rw [hrbx, hrdx]) hrbp
  have hc := visit_code_lt ctx level nc st
  refine run020 (seg_code E b s S ctx (st2 ctx level nc st) pre nsp chain level
    (Hex.GraphIso.Nauty.refine ctx level st.lab st.ptn st.active nc).longcode (Heap ⋆ Z) hrsp
    hrbp' (by omega) hc hbq hbc hB) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrbx1, hrbp1, hr121, hr131, hr141, hr151, hB1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hB1 hT1
  subst hpc1
  refine hk s1 ⟨_, chain, nd, hnd, hok, htake, hB1, hsv.set _ (by decide),
    by rw [setF_ne _ _ (by decide)]; exact hbnc, by rw [setF_ne _ _ (by decide)]; exact hbtc,
    setF_self _ _ _, hrsp1, by rw [hdf1, hdf], by rw [hr151]; exact hr15,
    by rw [hr131]; exact hr13, by rw [hr141]; exact hr14, by rw [hrbx1]; exact hrbx,
    by rw [hrbp1]; exact hrbp', by rw [hr121]; exact hr12⟩ hT1

end Track4.Search.Firstpath
