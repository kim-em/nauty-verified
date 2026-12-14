import Track4.Sp.Fn.Search.Firstpath.Run

/-!
# `firstpathnode0`: the epilogue (index 285 to the return)

`add $0x58,%rsp`, six pops of the saved registers, `ret`.

* `ret_mem`: the frame and the stack outside it are the caller's reservation and return cell.
* `seg_epi`: from `Body` at 285 (`rsp = E.a`, `Saved E b`) to `E.ra`, with `SysV.Ret`'s
  registers and memory, `rax`/`df` kept.
* `epi_proc`: the same in the process.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- After the epilogue the frame and `Outer` are `SysV.Ret`'s memory. -/
theorem ret_mem (E : Env) (b : FP → Int) (X : Mem 64 → Prop) {m : Mem 64}
    (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (h : m =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X)) :
    m =⋆ Owned 8 E.r ⋆ (Reserve E.D E.r ⋆ X) := by
  rw [reserve_split _ hD hD']
  have e : ((frameR E.a).At b ⋆ (Outer E ⋆ X)) =
      ((frameR E.a).At b ⋆ (Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ (RetCell E.ra E.r ⋆ X))) := by
    unfold Outer; ac_rfl
  rw [e] at h
  have h1 : m =⋆ Owned 136 E.a ⋆ (Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆
      (RetCell E.ra E.r ⋆ X)) := sep_mono (fun _ hm => owned_of_frame hm) (fun _ h => h) h
  have h1' : m =⋆ RetCell E.ra E.r ⋆ (Owned 136 E.a ⋆
      (Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ X)) := fp_conv (by ac_rfl) h1
  have h2 : m =⋆ Owned 8 E.r ⋆ (Owned 136 E.a ⋆
      (Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ X)) :=
    Owned.of_sep_eq (bs := Int.toBytes 8 E.ra.toBitVec.toInt) (Int.toBytes_length _ _) h1'
  exact fp_conv (by ac_rfl) h2

section Epi
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The epilogue** (index 285 to the return address). -/
theorem seg_epi (E : Env) (b : FP → Int) (s : MachineData) (X : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hsv : Saved E b) (hm : Body E b X s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = E.ra ∧ t.data.regs.rsp.toBitVec = E.r + 8 ∧ t.data.df = s.df ∧
      SysV.SavedRegs E.t t.data ∧ t.data.regs.rax = s.regs.rax ∧ t.data.dmem = s.dmem)
      ⟨s, chunk020.toExecutable.addrOf 285⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X) := hm
  have hR : s.dmem =⋆ RetCell E.ra E.r ⋆ ((frameR E.a).At b ⋆
      (Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ X)) := by
    unfold Outer at hm0; exact fp_conv (by ac_rfl) hm0
  sym =>
  kstep 1
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at (frame_load hm0 .sRbx) ?_
    simp (config := { zetaDelta := true }) only [hrsp, FP.off, Int64.reduceToInt, Env.a]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at (frame_load hm0 .sRbp) ?_
    simp (config := { zetaDelta := true }) only [hrsp, FP.off, Int64.reduceToInt, Env.a]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at (frame_load hm0 .sR12) ?_
    simp (config := { zetaDelta := true }) only [hrsp, FP.off, Int64.reduceToInt, Env.a]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at (frame_load hm0 .sR13) ?_
    simp (config := { zetaDelta := true }) only [hrsp, FP.off, Int64.reduceToInt, Env.a]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at (frame_load hm0 .sR14) ?_
    simp (config := { zetaDelta := true }) only [hrsp, FP.off, Int64.reduceToInt, Env.a]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at (frame_load hm0 .sR15) ?_
    simp (config := { zetaDelta := true }) only [hrsp, FP.off, Int64.reduceToInt, Env.a]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at hR ?_
    simp (config := { zetaDelta := true }) only [hrsp, Int64.reduceToInt, Env.a]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨?_, ?_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · simp only
    rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, Int64.reduceToInt, Env.a]
    bv_omega
  · apply UInt64.toBitVec_inj.1
    simp only [FP.width]
    rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hsv.rbx, BitVec.ofInt_toInt]
  · apply UInt64.toBitVec_inj.1
    simp only [FP.width]
    rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hsv.rbp, BitVec.ofInt_toInt]
  · apply UInt64.toBitVec_inj.1
    simp only [FP.width]
    rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hsv.r12, BitVec.ofInt_toInt]
  · apply UInt64.toBitVec_inj.1
    simp only [FP.width]
    rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hsv.r13, BitVec.ofInt_toInt]
  · apply UInt64.toBitVec_inj.1
    simp only [FP.width]
    rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hsv.r14, BitVec.ofInt_toInt]
  · apply UInt64.toBitVec_inj.1
    simp only [FP.width]
    rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hsv.r15, BitVec.ofInt_toInt]

end Epi

/-- **The epilogue in the process**: `SysV.Ret` with `rax` kept. -/
theorem epi_proc (E : Env) (b : FP → Int) (X : Mem 64 → Prop) (s : MachineData) (os : OS)
    (Gp : Proc → Prop) (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hsv : Saved E b) (hdf : s.df = false)
    (hm : Body E b X s) (hT : Tabs s)
    (hk : ∀ s1, SysV.Ret E.D X E.ra E.t s1 → s1.regs.rax = s.regs.rax → Tabs s1 →
      Eventually (Proc.step sparseImage) Gp ⟨⟨s1, E.ra⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 285)⟩, os, none⟩ := by
  refine run020 (seg_epi E b s X hrsp hsv hm) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g1, g2, g3, g4, g5⟩ hT1
  simp only at hpc g1 g2 g3 g4 g5 hT1
  subst hpc
  refine hk t1 ⟨g1, by rw [g2, hdf], g3, ?_⟩ g4 hT1
  rw [g5]
  exact ret_mem E b X hD hD' hm

end Track4.Sp.Search.Firstpath
