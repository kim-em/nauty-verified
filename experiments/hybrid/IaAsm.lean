import IaLoops
import IaSpecProof

/-!
# `isautom_core.S` implements `IsautomCore.onBytes` (model level)

`ctx_spec` runs the routine from its entry: the register parking and the arguments (`blk_entry`),
the rows (`loop_rows`), the result `TRUE` (`blk_true`) or `FALSE` (`blk_false`), and the restores
and the return (`blk_ret`). `ia_native`: the linked bytes meet the byte-level contract `IaNative`.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.IsautomCore

set_option linter.deprecated false

variable [Kraken.WellFormedLayout ia]

/-- Instructions 71-77 from a state with the fixed registers and the result in `rax`. -/
theorem finish {E : Ctx} (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (r : Int) (i : Nat) (d : MachineData) (hF : Fr E i d) (hrax : d.regs.rax.toBitVec = BitVec.ofInt 64 r) :
    At 71 d (Final E ra r) := by
  unfold At
  have hz := hF.zmm
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d _ _ _ _ _ ra (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hz]; rfl)
    (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hF.mem, hF.rsp]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf⟩
  refine ⟨hpc, by rw [hr]; exact hrax, by rw [hr, hF.rsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]; exact hF.r15⟩, by rw [hdf, hF.df], by rw [hm, hF.mem]⟩

/-- The routine's model-level contract. -/
theorem ctx_spec : CtxSpec := by
  intro E r ra h hdi hsi hdx hcx hr8 hret hrun
  unfold run at hrun
  rw [if_pos h.dom] at hrun
  obtain ⟨b, hrows, rfl⟩ := Option.map_eq_some_iff.mp hrun
  have hn := h.n_lt
  have hm := h.m_lt
  obtain ⟨k, hk⟩ : ∃ k, E.P.n = k + 1 := ⟨E.P.n - 1, by have := h.n_pos; omega⟩
  refine At.seq (blk_entry E.s0 E.P.m E.P.n (by omega) (by omega) h.n_pos hcx hr8) ?_
  intro d0 hr0 hz0 hm0 hdf0
  have hF0 : Fr E 0 d0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr0]; exact hdi
    · rw [hr0]; exact hsi
    · rw [hr0]
    · rw [hr0]
    · rw [hr0]; rfl
    · rw [hr0]; exact congrArg (BitVec.setWidth 64) hdx
    · rw [hr0]; show _ + _ = _; rw [hdi, Nat.zero_add, Nat.mul_one]
    · rw [hr0]
    · rw [hr0]
    · rw [hr0]
    · rw [hz0]; rfl
    · exact hm0
    · exact hdf0
  rw [hk] at hrows
  refine loop_rows h _ k 0 b d0 (by omega) hrows hF0 ?_ ?_
  · rintro rfl i d hF
    refine At.seq (blk_true d) ?_
    intro d1 hr1 hz1 hm1 hdf1
    exact finish ra hret _ i d1 (hF.of_regs (a := .ofBitVec 1#64) (b := d.regs.rbx) (c := d.regs.rcx)
      (x := d.regs.rdx) (t := d.regs.r10) (u := d.regs.r11) hr1 hz1 hm1 hdf1) (by rw [hr1]; rfl)
  · rintro rfl i d hF
    refine At.seq (blk_false d) ?_
    intro d1 hr1 hz1 hm1 hdf1
    exact finish ra hret _ i d1 (hF.of_regs (a := .ofBitVec 0#64) (b := d.regs.rbx) (c := d.regs.rcx)
      (x := d.regs.rdx) (t := d.regs.r10) (u := d.regs.r11) hr1 hz1 hm1 hdf1) (by rw [hr1]; rfl)

/-- `isautom_core.S`, linked anywhere, implements `IsautomCore.onBytes`. -/
theorem ia_native : IaNative ia.toExecutable :=
  ia_native_of_ctx ctx_spec

end NautyVerified.Hybrid.IaAsm
