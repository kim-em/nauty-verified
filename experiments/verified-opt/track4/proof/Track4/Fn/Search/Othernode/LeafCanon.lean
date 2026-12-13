import Track4.Fn.Search.Othernode.BetterLeaf
import Track4.Fn.Search.Othernode.Rip4

/-!
# `othernode0`: the canonical-leaf entry `L4023be` (115) and `L402c5c` (656)

* `oseg_s0` (115): `sr` slot := 0; `test %ecx,%ecx; jne` to 656 iff `comp_canon ≠ 0`.
* `oseg_s119` (119, `comp_canon = 0`): to 721 (`updatecan`/`testcanlab`) iff
  `canonlevel ≤ level`, else `comp_canon := 1`, `rdx = stats`, to 124.
* `oseg_s656` (656, `ecx = 1`): `rdx = stats`, `r9d = n`, `jg` to 124 taken.
* `ocanSt`, `ocanon_proc`: the process from 115 to the better leaf's return (`obetter_proc`,
  `sr = 0`) or to 721.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr storeInt_val)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- 115 (`L4023be`): the `sr` slot := 0, then `test %ecx,%ecx; jne L402c5c`. -/
theorem oseg_s0 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hrsp : s.regs.rsp.toBitVec = E.a) (hc0 : 0 ≤ st.compCanon)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 st.compCanon)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if st.compCanon = 0 then chunk019.toExecutable.addrOf 119
        else chunk019.toExecutable.addrOf 656) ∧
      OBody E (setF b .sr 0) (NautyStatics S ctx st pre nsp chain ⋆ Y) t.data ∧
      t.data.regs = s.regs ∧ t.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 115⟩ := by
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ Y)) :=
    fp_conv (by ac_rfl) hm
  have hsc := (NautyStatics.open hm0).1.scalars
  have hm1 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  obtain ⟨F3, h3⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm1 .sr⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h3 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hdm1 : dm1 =⋆ (oframeR E.a).At (setF b .sr 0) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA]
    exact store_at (by simp only [OP.off]; daddr) (oframe_store hm1 .sr _)
  clear hA
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 32) = decide (st.compCanon = 0) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrcx]
    rcases (show st.compCanon = 0 ∨ st.compCanon = 1 by omega) with h | h <;> rw [h] <;> decide
  clear_value x
  simp only [hz]
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : st.compCanon = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp [h0], hdm1, rfl, rfl⟩
  · simp only [h0, decide_false, Bool.not_false, ite_true, ite_false]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp [h0], hdm1, rfl, rfl⟩


set_option maxHeartbeats 4000000 in
/-- 656 (`L402c5c`) with `ecx = 1` (`comp_canon > 0`): `rdx = stats`, `r9d = n`, and the `jg` to
`L4023f2` (124) is taken. -/
theorem oseg_s656 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (hrcx : s.regs.rcx.toBitVec.setWidth 32 = 1#32)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 124 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rdx.toBitVec = S.stats ∧
      t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 656⟩ := by
  have hnl := (NautyStatics.open hm).2.1.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .stats
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .n
  obtain ⟨fr3, F3, h3⟩ := ostats_load hm .maxlevel
  have h3' : s.dmem =⋆ Eq ((Int.toBytes 4 (st.maxlevel : Int)).At (S.stats + 0x28#64)) ⋆ F3 := h3
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a658]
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
    simp only [address_size, rip_addr, c19a659]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .n = 4 from rfl,
    show bssOf S n st nsp (chainHead chain) fr2 .n = ((n : Nat) : Int) from rfl,
    Track4.IO.ofInt_cell4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hx : x = 1#32 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrcx]; rfl
  clear_value x
  subst hx
  sym =>
  kstep 1
  tactic =>
  simp only [show (1#32 == BitVec.zero 32) = false by decide, show (1#32).msb = false by decide,
    Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, rfl, by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


set_option maxHeartbeats 4000000 in
/-- 119 (`comp_canon = 0`): `cmp canonlevel,%ebx`, `r9d = n`, `jge L402d65` (721) if
`canonlevel ≤ level`; else `comp_canon := 1`, `rdx = stats` and on to `L4023f2` (124). -/
theorem oseg_s119 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (hln : level ≤ n)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if st.canonlevel ≤ level then chunk019.toExecutable.addrOf 721
        else chunk019.toExecutable.addrOf 124) ∧
      (t.data.dmem =⋆ NautyStatics S ctx
        (if st.canonlevel ≤ level then st else { st with compCanon := 1 }) pre nsp chain ⋆ R) ∧
      (¬ st.canonlevel ≤ level → t.data.regs.rdx.toBitVec = S.stats) ∧
      t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 119⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hsc := hsi.scalars
  have hnl := (NautyStatics.open hm).2.1.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .canonlevel
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .n
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a120]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hlt : (fl.sf != fl.of) = decide (level < st.canonlevel) := by
    simp (config := { zetaDelta := true }) only [hb32, Track4.IO.ofInt_cell4,
      show nautyR.width .canonlevel = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr1 .canonlevel = ((st.canonlevel : Nat) : Int) from rfl]
    exact cmp_l32n (by omega) (by omega)
  have hge : (fl.sf == fl.of) = decide (st.canonlevel ≤ level) := by
    revert hlt; cases fl.sf <;> cases fl.of <;> simp <;> omega
  clear_value d fl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a121]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .n = 4 from rfl,
    show bssOf S n st nsp (chainHead chain) fr2 .n = ((n : Nat) : Int) from rfl,
    Track4.IO.ofInt_cell4]
  sym =>
  kstep 1
  tactic =>
  simp only [hge]
  by_cases hq : st.canonlevel ≤ level
  · simp only [hq, decide_true, ite_true]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, hm, by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    have hsi1 : SInv { st with compCanon := 1 } := by
      refine sinv_ofRest hsi { hsi.rest with scalars := ?_ } rfl rfl
      have := hsi.rest.scalars
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    obtain ⟨fr7, F7, h7⟩ := NautyStatics.load hm .compCanon
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a123]
      exact sep_at h7 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA7 : Mem.storeInt s.dmem _ 4 _ = dm7
    have hm7 : dm7 =⋆ NautyStatics S ctx { st with compCanon := 1 } pre nsp chain ⋆ R := by
      rw [← hA7]
      refine storeInt_val (v' := 1) (by decide) ?_
      refine store_at ?_ (NautyStatics.store hm .compCanon _ hsi1
        (fun fr => ⟨fr, bssOf_setF_compCanon 1⟩) rfl)
      simp only [address_size, rip_addr, c19a123]; decide
    clear hA7
    obtain ⟨fr8, F8, h8⟩ := NautyStatics.load hm7 .stats
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a124]
      exact sep_at h8 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hv8 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats)
        (bssOf S n { st with compCanon := 1 } nsp (chainHead chain) fr8 .stats))) = S.stats := by
      rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
    simp only [hv8]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, hm7, fun _ => by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩


/-- The state the canonical path at 115 hands to the better leaf: `comp_canon := 1` when it was
0 (and `level < canonlevel`). -/
def ocanSt {n : Nat} (st : Search n) : Search n :=
  if st.compCanon = 0 then { st with compCanon := 1 } else st

/-- **The canonical-leaf entry at 115 in the process.** `comp_canon ≥ 0`; if `comp_canon > 0`, or
`comp_canon = 0` and `level < canonlevel`, the better leaf with `sr = 0` (`obetter_proc`) on
`ocanSt st`; else (`canonlevel ≤ level`) the `updatecan`/`testcanlab` path at 721 (`hk721`). -/
theorem ocanon_proc {n : Nat} (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (chain : List TcNode) (level : Nat) (b : OP → Int) (Y : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hal : E.r.toNat % 16 = 8) (hl : level < 2 ^ 31) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hnc1 : 1 ≤ st.noncheaplevel) (hncl : st.noncheaplevel ≤ level) (hc0 : 0 ≤ st.compCanon)
    (hB : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s) (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 st.compCanon)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hrbp : s.regs.rbp.toBitVec = S.ptn)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = 0#32) (hT : Tabs s)
    (hk : (st.compCanon = 0 → level < st.canonlevel) → ∀ t, SysV.Ret E.D (NautyStatics S ctx
        (Hex.GraphIso.Nauty.leafExit (.better 0) level (ocanSt st)).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit (.better 0) level (ocanSt st)).1).2 chain ⋆ Y)
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32
        (exitValue level (Hex.GraphIso.Nauty.leafExit (.better 0) level (ocanSt st)).1).1 →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os, none⟩)
    (hk721 : st.compCanon = 0 → st.canonlevel ≤ level → ∀ s',
      OBody E (setF b .sr 0) (NautyStatics S ctx st false false chain ⋆ Y) s' →
      s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 721⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 115⟩, os, none⟩ := by
  have hsc := (NautyStatics.open (fp_conv (by ac_rfl) hB :
    s.dmem =⋆ NautyStatics S ctx st false false chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ Y)))).1.scalars
  refine run019 (oseg_s0 E b s S ctx st false false chain Y hrsp hc0 hrcx hB) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hB1, hr1, hd1⟩ hT1
  simp only at hpc1 hB1 hr1 hd1 hT1
  subst hpc1
  have hm1 : s1.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (Y ⋆ ((oframeR E.a).At (setF b .sr 0) ⋆ Outer E)) := fp_conv (by ac_rfl) hB1
  have hsv1 : OSaved E (setF b .sr 0) := hsv.set 0 (by decide)
  have hsr1 : (setF b .sr 0) .sr = ((0 : Nat) : Int) := setF_self _ _ _
  by_cases h0 : st.compCanon = 0
  · rw [if_pos h0]
    refine run019 (oseg_s119 s1 S ctx st false false chain _ level hln (by rw [hr1]; exact hrbx) hm1)
      hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrdx2, hr92, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ hT2
    simp only at hpc2 hm2 hrdx2 hr92 f1 f2 f3 f4 f5 f6 f7 f8 f9 hT2
    subst hpc2
    by_cases hq : st.canonlevel ≤ level
    · rw [if_pos hq] at hm2 ⊢
      exact hk721 h0 hq s2 (fp_conv (by ac_rfl) hm2) hr92 (by rw [f1, hr1]) (by rw [f2, hd1])
        (by rw [f4, hr1]) (by rw [f5, hr1]) (by rw [f6, hr1]) (by rw [f7, hr1]) (by rw [f8, hr1])
        (by rw [f9, hr1]) hT2
    · rw [if_neg hq] at hm2 ⊢
      have e : ocanSt st = { st with compCanon := 1 } := if_pos h0
      have hk := hk (fun _ => by omega)
      rw [e] at hk
      exact obetter_proc E S ctx { st with compCanon := 1 } chain level 0 (setF b .sr 0) Y s2 os G
        hED hED' hal hl hl1 hln hsr1 (Nat.zero_le _) hnc1 hncl (fp_conv (by ac_rfl) hm2) hsv1
        (by rw [f1, hr1]; exact hrsp) (by rw [f2, hd1, hdf]) (by rw [f4, hr1]; exact hrbx)
        (hrdx2 hq) hr92 (by rw [f6, hr1]; exact hr12) (by rw [f5, hr1]; exact hrbp)
        (by rw [f9, hr1]; exact hr15) hT2 hk
  · rw [if_neg h0]
    have h1 : st.compCanon = 1 := by omega
    have e : ocanSt st = st := if_neg h0
    have hk := hk (fun h => absurd h h0)
    rw [e] at hk
    refine run019 (oseg_s656 s1 S ctx st false chain _ (by rw [hr1, hrcx, h1]; rfl) hm1) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrdx2, hr92, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ hT2
    simp only at hpc2 hm2 hrdx2 hr92 f1 f2 f3 f4 f5 f6 f7 f8 f9 hT2
    subst hpc2
    exact obetter_proc E S ctx st chain level 0 (setF b .sr 0) Y s2 os G
      hED hED' hal hl hl1 hln hsr1 (Nat.zero_le _) hnc1 hncl (by rw [OBody, hm2]; exact hB1) hsv1
      (by rw [f1, hr1]; exact hrsp) (by rw [f2, hd1, hdf]) (by rw [f4, hr1]; exact hrbx)
      hrdx2 hr92 (by rw [f6, hr1]; exact hr12) (by rw [f5, hr1]; exact hrbp)
      (by rw [f9, hr1]; exact hr15) hT2 hk

end C

end Track4.Search.Othernode
