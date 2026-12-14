import Track4.Sp.Fn.Nauty.Seg3
import Track4.Sp.Fn.Nauty.Dyn
import Track4.Sp.Fn.Nauty.BackDefs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn
open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

/-- A frame slot, loaded at a restated address. -/
theorem ep_ld {a q : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) (hq : a + BitVec.ofNat 64 f.off = q) :
    m =⋆ Eq ((Int.toBytes f.width (b f)).At q) ⋆ ((frR a).rest b f ⋆ F) :=
  hq ▸ frame_load h f

/-- A saved register, reloaded from its frame slot. -/
theorem ep_reg (x : UInt64) (v : Int) (h : v = x.toBitVec.toInt) :
    ({ toBitVec := BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v)) } : UInt64) = x := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, h, BitVec.ofInt_toInt]

set_option maxHeartbeats 1000000 in
/-- Indices 667 to 136: `dispatch.cleanup = NULL` (`je 40492e` at 0x404948 taken: the cleanup
call at 0x404978 is unreached), `doschreier = 0` (`je 403ff6` at 0x404986 taken: `freeschreier`
0x404996 and `schreier_freedyn` 0x4049ab are unreached), the epilogue and `ret`. -/
theorem e667 (s t0 : MachineData) (ra : Int64) (b : NautyF → Int) (fv : FrF → Int)
    (X : Mem 64 → Prop) (sp sb ws pc : BitVec 64) (M n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ X))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hfv : BackFr t0 ra sb ws pc M n fv)
    (hcl : b .dCleanup = 0) (hds : b .doschreier = 0) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = ra ∧
      st.data.regs.rsp.toBitVec = sp + 8 ∧ st.data.df = s.df ∧ SavedRegs t0 st.data ∧
      st.data.dmem = s.dmem) ⟨s, A 667⟩ := by
  have h1 := nautyR.load hm .dCleanup
  rw [hcl] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.dCleanup) 0)) = 0#64 by decide]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by simp (config := { zetaDelta := true }) only [vt]
  clear_value vt; subst hvt
  simp only [show ((0#64) == BitVec.zero 64) = true by decide, ↓reduceIte]
  have h2 := nautyR.load hm .doschreier
  rw [hds] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.doschreier) 0))) = 0#64 by decide]
  sym =>
  kstep 2
  tactic =>
  rename_i vt2 _
  have hvt2 : vt2 = 0#32 := by simp (config := { zetaDelta := true }) only [vt2]
  clear_value vt2; subst hvt2
  simp only [show ((0#32) == BitVec.zero 32) = true by decide, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i vr vst
  have hvr : vr = sp - 136 + BitVec.ofNat 64 FrF.sRbx.off := by
    simp (config := { zetaDelta := true }) only [vr, hsp, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    simp only [FrF.off]; bv_omega
  clear_value vst vr; subst hvr
  have hp1 := frame_load (sep_swap hm) .sRbx
  have hp2 := ep_ld (sep_swap hm) .sRbp (q := sp - 136 + BitVec.ofNat 64 FrF.sRbx.off + 8#64)
    (by simp only [FrF.off]; bv_omega)
  have hp3 := ep_ld (sep_swap hm) .sR12
    (q := sp - 136 + BitVec.ofNat 64 FrF.sRbx.off + 8#64 + 8#64) (by simp only [FrF.off]; bv_omega)
  have hp4 := ep_ld (sep_swap hm) .sR13
    (q := sp - 136 + BitVec.ofNat 64 FrF.sRbx.off + 8#64 + 8#64 + 8#64)
    (by simp only [FrF.off]; bv_omega)
  have hp5 := ep_ld (sep_swap hm) .sR14
    (q := sp - 136 + BitVec.ofNat 64 FrF.sRbx.off + 8#64 + 8#64 + 8#64 + 8#64)
    (by simp only [FrF.off]; bv_omega)
  have hp6 := ep_ld (sep_swap hm) .sR15
    (q := sp - 136 + BitVec.ofNat 64 FrF.sRbx.off + 8#64 + 8#64 + 8#64 + 8#64 + 8#64)
    (by simp only [FrF.off]; bv_omega)
  have hp7 := ep_ld (sep_swap hm) .ret
    (q := sp - 136 + BitVec.ofNat 64 FrF.sRbx.off + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64)
    (by simp only [FrF.off]; bv_omega)
  sym =>
  kstep 1
  kstep 1
  kstep 1
  kstep 1
  kstep 1
  kstep 1
  kstep 1
  tactic =>
  refine .done _ ⟨?_, ?_, rfl, ⟨ep_reg _ _ hfv.rbx, ep_reg _ _ hfv.rbp, ep_reg _ _ hfv.r12,
    ep_reg _ _ hfv.r13, ep_reg _ _ hfv.r14, ep_reg _ _ hfv.r15⟩, rfl⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fv .ret)))) = ra
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hfv.ret, BitVec.ofInt_toInt]; rfl
  · simp (config := { zetaDelta := true }) only []
    simp only [FrF.off]; bv_omega

end

end Track4.Sp.Fn.NautyBody
