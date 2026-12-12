import Track4.Fn.Search.Firstpath.Cheap

/-!
# `firstpathnode0`: the child loop's first `nextelement` call (index 120 to its entry)

`seg_l0` (`L4031a3`): `esi = m`, `edx = -1`, `rdi = tcell`, `ebp = 0`, `call nextelement`.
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

section L0
attribute [local instance] chunk020_layout

theorem c20a122 : chunk020.toExecutable.addrOf 122 = 0x4031a9 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The loop's first `nextelement` call** (index 120 to `nextelement`'s entry). -/
theorem seg_l0 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 126 + 10040 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r15 ∧
      t.data.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) ∧
      t.data.regs.rbp.toBitVec = 0#64 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 126) (E.a - BitVec.ofNat 64 8) ⋆
        ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))
      ⟨s, chunk020.toExecutable.addrOf 120⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [body_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero, Owned.zero, emp_sep, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hMl := hS.Mlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  have hR : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a122]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m)
      (bssOf S n st nsp (chainHead chain) fr1 .m))))) = _
    rw [show bssOf S n st nsp (chainHead chain) fr1 .m = (S.M : Int) from rfl,
      show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
    exact rcx_n32' (by omega)
  · rfl
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self, BitVec.setWidth_zero]

end L0

end Track4.Search.Firstpath
