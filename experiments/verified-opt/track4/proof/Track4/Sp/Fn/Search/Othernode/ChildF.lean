import Track4.Sp.Fn.Search.Othernode.ChildE

/-!
# `othernode0`: the short-prune test and the first-child test (index 358 to 364 or 424)

* `oseg_nsp` (358): `if (needshortprune)` jumps to `L402848` (412), else on to 361.
* `oseg_tv361` (361 to 363): `r8d = m`, `tv == tv1` (`r15d` against the low half of `v08`)
  jumps to the `longprune` call (`L402884`, 424), else on to `L4027a9` (364).
* `oseg_tv421` (421 to 423, after `shortprune`): the same test with `jne L4027a9`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv ofInt_ptr owned_pull)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem ofInt32_nat_eq {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    decide (BitVec.ofInt 32 (a : Int) = BitVec.ofInt 32 (b : Int)) = decide (b = a) := by
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  refine decide_eq_decide.2 ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

section N
attribute [local instance] chunk019_layout

theorem c19a359 : chunk019.toExecutable.addrOf 359 = 0x4027df := by decide +kernel
theorem c19a362 : chunk019.toExecutable.addrOf 362 = 0x4027ee := by decide +kernel
theorem c19a422 : chunk019.toExecutable.addrOf 422 = 0x4028c9 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 358 to 361 or 412**: the `needshortprune` test. -/
theorem oseg_nsp (s : MachineData) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (if nsp then 412 else 361) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 358⟩ := by
  obtain ⟨fr, F, h1⟩ := NautyStatics.load hm .needshortprune
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a359]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i z1 _
  cases nsp
  · have hz : z1 = 0#32 := by
      simp (config := { zetaDelta := true }) only [show bssOf S n st false (chainHead chain) fr
        NautyF.needshortprune = 0 from rfl]
      decide
    clear_value z1; subst hz
    simp only [show (!(0#32 == BitVec.zero 32)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hz : z1 = 1#32 := by
      simp (config := { zetaDelta := true }) only [show bssOf S n st true (chainHead chain) fr
        NautyF.needshortprune = 1 from rfl]
      decide
    clear_value z1; subst hz
    simp only [show (!(1#32 == BitVec.zero 32)) = true by decide, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 361 to 364 or 424**: `r8d = m`; `tv == tv1` to the `longprune` call. -/
theorem oseg_tv361 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv tv1 : Nat) (w : Int) (htv : tv < 2 ^ 31) (htv1 : tv1 < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hv08 : b .v08 = lo4 (tv1 : Int) w)
    (hr15 : s.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (tv : Int)))
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (if tv = tv1 then 424 else 364) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧ t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 361⟩ := by
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hm : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  obtain ⟨Fv, hfv⟩ := obody_load4 hm .v08 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a362]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfv (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have e15 : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofInt 32 (tv : Int) := by
    rw [show s.regs.r15.toNat = s.regs.r15.toBitVec.toNat from rfl, BitVec.ofNat_toNat, hr15, sw32_64]
  have hz : fl.zf = decide (tv = tv1) := by
    simp (config := { zetaDelta := true }) only [e15]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr15, hv08, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, ofInt_lo4,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), sw32_64]
    rw [cond_z32, ofInt32_nat_eq htv1 htv]
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  have hm8 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width NautyF.m) (bssOf S n st nsp (chainHead chain) fr1 NautyF.m))))) =
      BitVec.ofNat 32 S.M := by
    rw [sw32_64, show nautyR.width NautyF.m = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr1 NautyF.m = (S.M : Int) from rfl,
      Track4.Sp.IO.ofInt_cell4]
  by_cases hc : tv = tv1
  · simp only [hz, hc, decide_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm8, rfl⟩
  · simp only [hz, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm8, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 421 to 364 or 424** (after `shortprune`): `r8d = m`; `tv != tv1` to `L4027a9`. -/
theorem oseg_tv421 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv tv1 : Nat) (w : Int) (htv : tv < 2 ^ 31) (htv1 : tv1 < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hv08 : b .v08 = lo4 (tv1 : Int) w)
    (hr15 : s.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (tv : Int)))
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (if tv = tv1 then 424 else 364) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧ t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 421⟩ := by
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hm : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  obtain ⟨Fv, hfv⟩ := obody_load4 hm .v08 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a422]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfv (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have e15 : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofInt 32 (tv : Int) := by
    rw [show s.regs.r15.toNat = s.regs.r15.toBitVec.toNat from rfl, BitVec.ofNat_toNat, hr15, sw32_64]
  have hz : fl.zf = decide (tv = tv1) := by
    simp (config := { zetaDelta := true }) only [e15]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr15, hv08, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, ofInt_lo4,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), sw32_64]
    rw [cond_z32, ofInt32_nat_eq htv1 htv]
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  have hm8 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width NautyF.m) (bssOf S n st nsp (chainHead chain) fr1 NautyF.m))))) =
      BitVec.ofNat 32 S.M := by
    rw [sw32_64, show nautyR.width NautyF.m = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr1 NautyF.m = (S.M : Int) from rfl,
      Track4.Sp.IO.ofInt_cell4]
  by_cases hc : tv = tv1
  · simp only [hz, hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm8, rfl⟩
  · simp only [hz, hc, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm8, rfl⟩

end N

end Track4.Sp.Search.Othernode
