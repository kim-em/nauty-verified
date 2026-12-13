import Track4.Fn.Search.Othernode.InternalB
import Track4.Fn.Search.Firstpath.Bk

/-!
# `othernode0`: the child's `breakout` call (index 320 to `breakout`'s entry)

`oseg_bk` (`L4026f4`, index 320 is the first instruction after the label): `eax = m`,
`sub $8,%rsp`, `r8d = r15d` (`tv`), `edx = r12d` (`level + 1`), `r9 = active`, `rsi = rbp`
(`ptn`), `rdi = r14` (`lab`), `push %rax` (the 7th argument `m`), `ecx = tc` (the slot at
`0x54(%rsp)`), `call breakout` (return address `addrOf 330`, displacement 15013).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv storeInt_val owned_pull owned_cut' ofInt_ptr)
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section BK
attribute [local instance] chunk019_layout

theorem c19a321 : chunk019.toExecutable.addrOf 321 = 0x4026fa := by decide +kernel
theorem c19a325 : chunk019.toExecutable.addrOf 325 = 0x40270b := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- Index 320: `eax = m`. -/
theorem oseg_bk0 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 321 ∧
      ∃ v : UInt64, v.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
        t.data = { s with regs := { s.regs with rax := v } })
      ⟨s, chunk019.toExecutable.addrOf 320⟩ := by
  have hS := (NautyStatics.open hm).2.1
  have hMl := hS.Mlt
  obtain ⟨fr0, F0, h00⟩ := NautyStatics.load hm .m
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a321]
    exact sep_at h00 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, _, ?_, rfl⟩
  rw [show bssOf S n st nsp (chainHead chain) fr0 .m = (S.M : Int) from rfl,
    show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
  exact Track4.Search.Firstpath.rcx_n32' (n := S.M) (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Index 321 to `breakout`'s entry: `sub $8`, the argument moves, `push %rax` (`m`), `ecx = tc`,
`call breakout`. -/
theorem oseg_bk1 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 330 + 15013 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 24 ∧
      t.data.regs.rdi = s.regs.r14 ∧ t.data.regs.rsi = s.regs.rbp ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = s.regs.r12.toBitVec.setWidth 32 ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .tc) ∧
      t.data.regs.r8.toBitVec.setWidth 32 = s.regs.r15.toBitVec.setWidth 32 ∧
      t.data.regs.r9.toBitVec = S.pA ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 330) (E.a - BitVec.ofNat 64 24) ⋆
        (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆
        (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rax.toBitVec.toInt ⋆
        (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
        ((oframeR E.a).At b ⋆ (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))))))))
      ⟨s, chunk019.toExecutable.addrOf 321⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [obody_call E 16 64 (by omega) hED',
    owned_cut' 8 8 (E.a - BitVec.ofNat 64 16) (E.a - BitVec.ofNat 64 8) rfl
      (by rw [show E.a - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = E.a - BitVec.ofNat 64 8 by bv_omega])
      (by decide)] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 16) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((oframeR E.a).At b ⋆ (Low E 16 64 ⋆ Y)))))) := fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .active
  have hm2 : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 16) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((oframeR E.a).At b ⋆ (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hm2
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a325]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 3
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 16 := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', hrsp]; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i r1
  have hr1 : r1 = E.a - BitVec.ofNat 64 16 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', hrsp]; bv_omega
  clear_value r1; subst hr1
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm3 : dm1 =⋆ (oframeR E.a).At b ⋆ (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rax.toBitVec.toInt ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))) := by
    rw [← hA1]; exact fp_conv (by unfold cell; ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)
  obtain ⟨Fa, hfa⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, oframe_load hm3 .tc⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfa (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm4 : dm1 =⋆ Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rax.toBitVec.toInt ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((oframeR E.a).At b ⋆ (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))) :=
    fp_conv (by ac_rfl) hm3
  obtain ⟨bs2, hl2, h02⟩ := owned_pull hm4
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 (16 + 8) := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h02
  case h_len => exact hl2
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 (16 + 8) := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h02, hl2⟩ _)⟩
  all_goals dsimp only
  · rw [setWidth_setWidth32]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  · rw [show OP.tc.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32]
  · rw [setWidth_setWidth32]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  · rw [show nautyR.width .active = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _

end BK

end Track4.Search.Othernode
