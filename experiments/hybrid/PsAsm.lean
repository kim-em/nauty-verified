import PsLoops
import PsSpecProof

/-!
# `permset_core.S` implements `PermsetCore.onBytes` (model level)

`ctx_spec` runs the routine from its entry: the arguments (`blk_entry`), `EMPTYSET` (`loop_zero`),
`w = 0` (`blk_z0`), the words (`loop_words`) and the return of `0` (`blk_ret`). `ps_native`: the linked
bytes meet the byte-level contract `PsNative`.
-/

namespace NautyVerified.Hybrid.PsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PermsetCore

set_option linter.deprecated false

variable [Kraken.WellFormedLayout ps]

/-- The routine's model-level contract. -/
theorem ctx_spec : CtxSpec := by
  intro E s ra g h hdi hsi hdx hr8 hret hI hrun
  unfold run at hrun
  rw [if_pos h.dom] at hrun
  have hm := h.m_lt
  refine At.seq (blk_entry E.s0 E.P.m (by omega) hdx) ?_
  intro d0 hr0 hz0 hm0 hdf0
  have hZ0 : Zr E 0 d0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [hr0, hz0, hdf0] <;> first | assumption | rfl | skip
  refine loop_zero h _ E.P.m 0 g d0 (by omega) (fun b hb => absurd hb (by omega)) hZ0 (by rw [hm0]; exact hI) ?_
  intro d1 hZ1 hI1
  refine At.seq (blk_z0 d1) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hF2 : Fr E 0 d2 :=
    ⟨hZ1.fx.of_regs (a := d1.regs.rax) (c := d1.regs.rcx) (f := d1.regs.r9) (t := d1.regs.r10)
      (u := d1.regs.r11) hr2 hz2 hdf2, by rw [hr2]; rfl, by rw [hr2]; simpa using hZ1.r11⟩
  refine loop_words h _ E.P.m 0 _ s d2 (by omega) hrun hF2 (by rw [hm2]; exact hI1) ?_
  intro d3 hX3 hI3
  have hret3 : Mem.loadInt d3.dmem d3.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) := by
    rw [hX3.rsp, h.load_ret hI3, hret]
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d3 ra hret3)
  rintro u ⟨hpc, hr, hm', hdf⟩
  refine ⟨hpc, by rw [hr]; rfl, by rw [hr, hX3.rsp], ⟨by rw [hr, hX3.rbx], by rw [hr, hX3.rbp], by rw [hr, hX3.r12],
    by rw [hr, hX3.r13], by rw [hr, hX3.r14], by rw [hr, hX3.r15]⟩, by rw [hdf, hX3.df], by rw [hm']; exact hI3⟩

/-- `permset_core.S`, linked anywhere, implements `PermsetCore.onBytes`. -/
theorem ps_native : PsNative ps.toExecutable :=
  ps_native_of_ctx ctx_spec

end NautyVerified.Hybrid.PsAsm
