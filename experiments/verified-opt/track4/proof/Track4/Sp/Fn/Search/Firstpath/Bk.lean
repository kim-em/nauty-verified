import Track4.Sp.Fn.Search.Firstpath.Adv
import Track4.Sp.Fn.Search.Firstpath.LoopPure

/-!
# `firstpathnode0`: the child's `breakout` call (index 154 to `breakout`'s entry)

`seg_bk`: `sub $8,%rsp`, `r9 = active`, `r8d = tv`, `rsi = ptn`, `push %rdx` (the 7th argument
`m`), `ecx = tc`, `edx = level + 1`, `rdi = lab`, `call breakout`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section BK
attribute [local instance] chunk020_layout

theorem c20a156 : chunk020.toExecutable.addrOf 156 = 0x403274 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `breakout` call** (index 154 to `breakout`'s entry). -/
theorem seg_bk (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 163 + 12163 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 24 ∧
      t.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .labS) ∧
      t.data.regs.rsi = s.regs.r14 ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .lvl1) ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .tc) ∧
      t.data.regs.r8.toBitVec.setWidth 32 = s.regs.r12.toBitVec.setWidth 32 ∧
      t.data.regs.r9.toBitVec = S.pA ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 163) (E.a - BitVec.ofNat 64 24) ⋆
        (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆
        (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rdx.toBitVec.toInt ⋆
        (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
        ((frameR E.a).At b ⋆ (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))))))))
      ⟨s, chunk020.toExecutable.addrOf 154⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [body_call E 16 64 (by omega) hED',
    owned_cut' 8 8 (E.a - BitVec.ofNat 64 16) (E.a - BitVec.ofNat 64 8) rfl
      (by rw [show E.a - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = E.a - BitVec.ofNat 64 8 by bv_omega])
      (by decide)] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 16) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 16 64 ⋆ Y)))))) := fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .active
  have hm2 : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 16) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hm2
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a156]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 3
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 16 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i r1
  have hr1 : r1 = E.a - BitVec.ofNat 64 16 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; bv_omega
  clear_value r1; subst hr1
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm3 : dm1 =⋆ (frameR E.a).At b ⋆ (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rdx.toBitVec.toInt ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))) := by
    rw [← hA1]; exact fp_conv (by unfold cell; ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)
  obtain ⟨Fa, hfa⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm3 .tc⟩
  obtain ⟨Fb, hfb⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm3 .lvl1⟩
  obtain ⟨Fc, hfc⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm3 .labS⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfa (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfb (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfc (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm4 : dm1 =⋆ Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rdx.toBitVec.toInt ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 16 64 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))) :=
    fp_conv (by ac_rfl) hm3
  obtain ⟨bs2, hl2, h02⟩ := owned_pull hm4
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 (16 + 8) := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h02
  case h_len => exact hl2
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 (16 + 8) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h02, hl2⟩ _)⟩
  all_goals dsimp only
  · rw [show FP.labS.width = 8 from rfl, ofInt_bytes8]
  · rw [show FP.lvl1.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32]
  · rw [show FP.tc.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32]
  · rw [setWidth_setWidth32]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  · rw [show nautyR.width .active = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _

end BK

end Track4.Sp.Search.Firstpath
