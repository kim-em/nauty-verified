import PuLoops
import PuSpecProof

/-!
# `nv_put_core.S` implements `PutCore.onBytes` (model level)

`ctx_spec` runs the routine from its entry: the set-up (`blk_entry`), the numbers
(`loop_num`, from `k = 0`, `len = 0`), and the result and return (`blk_ret`). `pu_native`
says the linked bytes meet the byte-level contract `PuNative`.
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PutCore

set_option linter.deprecated false

variable [Kraken.WellFormedLayout pu]

/-- The routine's model-level contract. -/
theorem ctx_spec : CtxSpec := by
  intro E st ra h hdi hsi hdx hcx hr8 hret hI hrun
  unfold run at hrun
  rw [if_pos h.dom] at hrun
  cases hrun
  have hn := h.n_lt
  have hj := h.j_lt
  have hpl := h.pos_le
  refine At.seq (blk_entry E.s0 E.A E.B E.P.n E.P.j E.P.pos hdi hsi hdx hcx hr8) ?_
  intro d0 hr0 hz0 hm0 hdf0
  have hL0 : Lr E 0 0 d0 := by
    constructor <;> simp only [hr0, hz0, hdf0, Nat.add_zero] <;> first | rfl | skip
    rw [hr8]; simp
  refine loop_num h _ (E.P.n - E.P.j) ⟨0, 0, E.P.buf⟩ d0 (by simp only; omega) (by simp only; omega)
    (by simp only; omega) h.dom.buf_len hL0 (by rw [hm0]; exact hI) ?_
  intro d1 hL1 hk1 hl1 hI1
  generalize loop E.P (E.P.n - E.P.j) ⟨0, 0, E.P.buf⟩ = r at hL1 hk1 hl1 hI1 ⊢
  have hret1 : Mem.loadInt d1.dmem d1.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) := by
    rw [hL1.rsp, h.load_ret hI1, hret]
  have hz := hL1.zmm
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d1 (E.A + BitVec.ofNat 64 (4 * E.P.j)) E.B r.k r.len
    (by omega) (by unfold limit cap at hl1; omega)
    E.s0.regs.rbx.toBitVec E.s0.regs.r12.toBitVec E.s0.regs.r13.toBitVec E.s0.regs.r14.toBitVec ra
    hL1.rdi (by rw [hL1.r9, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega) hL1.r14 hL1.r8
    (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hz]; rfl) hret1)
  rintro u ⟨hpc, hr, hm', hdf⟩
  refine ⟨hpc, by rw [hr] <;> rfl, by rw [hr, hL1.rsp], ⟨by rw [hr] <;> rfl, by rw [hr, hL1.rbp], by rw [hr] <;> rfl,
    by rw [hr] <;> rfl, by rw [hr] <;> rfl, by rw [hr, hL1.r15]⟩, by rw [hdf, hL1.df], by rw [hm']; exact hI1⟩

/-- `nv_put_core.S`, linked anywhere, implements `PutCore.onBytes`. -/
theorem pu_native : PuNative pu.toExecutable :=
  pu_native_of_ctx ctx_spec

end NautyVerified.Hybrid.PuAsm
