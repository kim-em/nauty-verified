import Track4.Sp.Fn.Search.Othernode.ChildD
import Track4.Sp.Fn.Search.Othernode.Ret
import Track4.Sp.Fn.Search.Firstpath.RetPure

/-!
# `othernode0`: after the child returns (index 349 to 357)

* `oseg_er0` (349 to 354): `r11 = s10` (the bit), `r9 = s18 + fixedpts`, `not r11`,
  `and r11,(r9)`: `fixedpts[tv / 64] &= ~bit[tv % 64]` (`DELELEMENT`).
* `oseg_er1` (354 to 357): `pop %rsi; pop %rdi` (the call area, `rsp = E.a`), then
  `cmp %eax,%ebx; jg L402580`: to 217 if `rtn < level` (signed), else 358.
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
open NautyVerified.Spec (SetRep bitAt)

section E0
attribute [local instance] chunk019_layout

theorem c19a352 : chunk019.toExecutable.addrOf 352 = 0x4027c9 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 349 to 354**: `fixedpts[tv / 64] &= ~bit[tv % 64]` (`DELELEMENT`), with the bit and
the word offset reloaded from `s10` and `s18`. -/
theorem oseg_er0 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv : Nat) (htv : tv < n)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16)
    (hb10 : b .s10 = (bitAt (tv % 64)).toInt)
    (hb18 : b .s18 = (BitVec.ofNat 64 (8 * (tv / 64))).toInt)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 354 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      OBody E b (NautyStatics S ctx { st with fixedpts := st.fixedpts.erase tv } pre nsp chain ⋆ Y)
        t.data)
      ⟨s, chunk019.toExecutable.addrOf 349⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .fixedpts
  obtain ⟨hsi, hS, ws, hws, hm2, hback⟩ := Track4.Sp.Search.Firstpath.statics_fx hm1
  have hnl := hS.nlt
  have hnM := hS.nM
  have hw : tv / 64 < S.M := by omega
  obtain ⟨F, hld⟩ := CellsAt.load hm2 hw
  obtain ⟨F10, hf10⟩ := obody_load hm .s10
  obtain ⟨F18, hf18⟩ := obody_load hm .s18
  have ha : cellAddr 8 S.pF (tv / 64) = BitVec.ofInt 64 (Int.ofBytes (Int.toBytes
      (nautyR.width .fixedpts) (bssOf S n st nsp (chainHead chain) fr1 NautyF.fixedpts))) +
      BitVec.ofInt 64 (Int.ofBytes (Int.toBytes OP.s18.width (b .s18))) := by
    rw [show nautyR.width .fixedpts = 8 from rfl, show OP.s18.width = 8 from rfl, ofInt_bytes8,
      ofInt_bytes8, hb18, BitVec.ofInt_toInt,
      show bssOf S n st nsp (chainHead chain) fr1 NautyF.fixedpts = ptr S.pF from rfl, ofInt_ptr,
      cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf10 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf18 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a352]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at hld ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    try rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide]
    try rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl]
    try simp only [BitVec.add_zero, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    first | exact ha.symm | exact ha
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at hld ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    try rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide]
    try rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl]
    try simp only [BitVec.add_zero, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    first | exact ha.symm | exact ha
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i va _ vn vand _ _
  have hv : vand = ~~~bitAt (tv % 64) &&& ws (tv / 64) := by
    simp (config := { zetaDelta := true }) only [words, Track4.Sp.Fn.ofNat_toNat_shr0']
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.and_comm, show OP.s10.width = 8 from rfl,
      ofInt_bytes8, hb10, BitVec.ofInt_toInt]
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 8 S.pF (tv / 64)) 8
      (~~~bitAt (tv % 64) &&& ws (tv / 64)).toInt := by
    rw [← hdm, ← hv]
    refine Track4.Sp.Fn.Breakout.storeInt_congr ?_ rfl
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    try rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide]
    try rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl]
    try simp only [BitVec.add_zero, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    first | exact ha.symm | exact ha
  clear_value va vn vand
  have hm3 := CellsAt.store hm2 hw (~~~bitAt (tv % 64) &&& ws (tv / 64)).toInt
  rw [upd_words, ← hdm'] at hm3
  have hm4 := hback _ _ _ _ (Track4SpSweep.setRep_eraseW hws _ rfl) hm3
  have hm5 : dm =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx
      { st with fixedpts := st.fixedpts.erase tv } pre nsp chain ⋆ Y)) := fp_conv (by ac_rfl) hm4
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm5⟩

end E0

section E1
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 354 to 357**: `pop %rsi; pop %rdi` (the call area), then `rtn < level` (signed)
jumps to `L402580` (217), else on to 358. -/
theorem oseg_er1 (E : Env) (b : OP → Int) (s : MachineData) (X : Mem 64 → Prop)
    (level : Nat) (rv : Int) (hl : level < 2 ^ 31) (hrv0 : -2 ^ 31 ≤ rv) (hrv : rv < 2 ^ 31)
    (hED : 152 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 rv)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (if rv < level then 217 else 358) ∧
      t.data.regs.rsp.toBitVec = E.a ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 354⟩ := by
  have hm6 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := hm
  rw [obody_call E 8 0 (by omega) hED'] at hm6
  obtain ⟨bs1, hl1, h1⟩ := owned_pull hm6
  obtain ⟨bs2, hl2, h2⟩ := owned_pull (fp_conv (Y := Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
    (Owned 8 (E.a - BitVec.ofNat 64 (8 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (8 + 8)) ⋆
    ((oframeR E.a).At b ⋆ (Low E 8 0 ⋆ X))))) (by ac_rfl) hm6)
  have hb3 : -2 ^ 31 ≤ rv := hrv0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h1 (by simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; try bv_omega)
  case h_len => exact hl1
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; try bv_omega)
  case h_len => exact hl2
  kstep 0
  kstep 1
  tactic =>
  rename_i d fl
  have hg : (!fl.zf && fl.sf == fl.of) = decide (rv < (level : Int)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hrax]
    rw [cond_g32, toInt32_ofInt hrv0 hrv, toInt32_ofNat hl]
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  by_cases hc : rv < (level : Int)
  · rw [show decide (rv < (level : Int)) = true by simpa using hc] at hg
    simp only [hg, ↓reduceIte, hc]
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]
    bv_omega
  · rw [show decide (rv < (level : Int)) = false by simpa using hc] at hg
    simp only [hg, Bool.false_eq_true, ↓reduceIte, hc]
    sym =>
    kstep 0
    tactic =>
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]
    bv_omega

end E1

end Track4.Sp.Search.Othernode
