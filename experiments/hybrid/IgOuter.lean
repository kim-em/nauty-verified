import IgRow
import IgSpec

/-!
# The rows of `isautom_sg_core`, and the model-level contract

`loop_run`: from row `i` (pc 20) the rows `i .. n-1` run as the model's `loop`, ending at the
return (99) in `Done`. `ctx_spec`: the set-up (`blk_entry`), the rows from `0`, and the store of
the counter and the return (`blk_ret`).
-/

namespace NautyVerified.Hybrid.IgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.IsautomSgCore

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- At the return: the result in `rax`, the counter in `r13`, the marks in memory. -/
structure Done (E : Ctx) (v0 : Int) (r : Bool × St) (d : MachineData) : Prop where
  rax : d.regs.rax.toBitVec = if r.1 then 1 else 0
  r13 : d.regs.r13.toBitVec = (BitVec.ofInt 32 r.2.val).setWidth 64
  rsp : d.regs.rsp = E.s0.regs.rsp
  zmm : d.zmms = E.Z
  df : d.df = E.s0.df
  mem : E.Img ⟨r.2.mark, v0⟩ d.dmem

theorem Inv.done {E : Ctx} {v0 : Int} {i : Nat} {st : St} {d d' : MachineData} (h : Inv E v0 i st d) (b : Bool)
    (hr : d'.regs = { d.regs with rax := .ofBitVec (if b then 1 else 0) }) (hz : d'.zmms = d.zmms)
    (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Done E v0 (b, st) d' :=
  ⟨by rw [hr], by rw [hr]; exact h.r13, by rw [hr]; exact h.rsp, by rw [hz]; exact h.zmm, by rw [hdf]; exact h.df,
    by rw [hm]; exact h.mem⟩

theorem Inv.next {E : Ctx} {v0 : Int} {i : Nat} {st : St} {d d' : MachineData} (h : Inv E v0 i st d)
    (hr : d'.regs = { d.regs with r15 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }) (hz : d'.zmms = d.zmms)
    (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Inv E v0 (i + 1) st d' :=
  ⟨by rw [hr]; exact h.r8, by rw [hr]; exact h.r9, by rw [hr]; exact h.r10, by rw [hr]; exact h.r11,
    by rw [hr]; exact h.rbx, by rw [hr]; exact h.r12, by rw [hr]; exact h.rbp, by rw [hr],
    by rw [hr]; exact h.r13, by rw [hr]; exact h.rsp, by rw [hz]; exact h.zmm, by rw [hdf]; exact h.df,
    by rw [hm]; exact h.mem, h.mok, h.vr⟩

variable [Kraken.WellFormedLayout ig]

/-- A row and its exit: on to the next row, or the failure path. -/
theorem row_next {E : Ctx} (h : E.Ok) (v0 : Int) (Q : MachineState → Prop) (i : Nat) (st : St) (d : MachineData)
    (hi : i < E.P.n) (hI : Inv E v0 i st d)
    (hF : ∀ s' d', row E.P i st = (false, s') → Done E v0 (false, s') d' → At 99 d' Q)
    (hT : ∀ s' d', row E.P i st = (true, s') → Inv E v0 (i + 1) s' d' →
      At (if i + 1 = E.P.n then 82 else 20) d' Q) :
    At 20 d Q := by
  refine row_run h v0 i hi st d Q hI ?_
  intro d1 hI1
  revert hI1
  rcases hr : row E.P i st with ⟨_ | _, s'⟩ <;> intro hI1
  · show At 97 d1 Q
    refine At.seq (blk_false d1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    exact hF s' d2 hr (hI1.done false hr2 hz2 hm2 hdf2)
  · show At 78 d1 Q
    refine At.seq (blk_next d1 i E.P.n hi h.n_lt hI1.r15 hI1.rbp) ?_
    intro d2 hr2 hz2 hm2 hdf2
    exact hT s' d2 hr (hI1.next hr2 hz2 hm2 hdf2)

theorem loop_run {E : Ctx} (h : E.Ok) (v0 : Int) (Q : MachineState → Prop) :
    ∀ (k i : Nat) (st : St) (d : MachineData), i + k + 1 = E.P.n → Inv E v0 i st d →
      (∀ d', Done E v0 (loop E.P (k + 1) i st) d' → At 99 d' Q) → At 20 d Q := by
  intro k
  induction k with
  | zero =>
    intro i st d hik hI hK
    refine row_next h v0 Q i st d (by omega) hI (fun s' d' hr hd => hK d' ?_) (fun s' d' hr hI' => ?_)
    · have eL : loop E.P (0 + 1) i st = (false, s') := by simp only [loop, hr]
      rw [eL]; exact hd
    · rw [if_pos (by omega)]
      refine At.seq (blk_true d') ?_
      intro d2 hr2 hz2 hm2 hdf2
      have eL : loop E.P (0 + 1) i st = (true, s') := by simp only [loop, hr]
      refine hK d2 ?_
      rw [eL]
      exact hI'.done true hr2 hz2 hm2 hdf2
  | succ k ih =>
    intro i st d hik hI hK
    refine row_next h v0 Q i st d (by omega) hI (fun s' d' hr hd => hK d' ?_) (fun s' d' hr hI' => ?_)
    · have eL : loop E.P (k + 1 + 1) i st = (false, s') := by simp only [loop, hr]
      rw [eL]; exact hd
    · rw [if_neg (by omega)]
      have eL : loop E.P (k + 1 + 1) i st = loop E.P (k + 1) (i + 1) s' := by simp only [loop, hr]
      exact ih (i + 1) s' d' (by omega) hI' fun d2 hd => hK d2 (by rw [eL]; exact hd)

/-- The routine's model-level contract. -/
theorem ctx_spec : CtxSpec := by
  intro E st st' b ra h hdi hret hI hM hv hrun
  unfold run at hrun
  rw [if_pos h.dom] at hrun
  have hl : loop E.P E.P.n 0 st = (b, st') := Option.some.inj hrun
  have hn := h.n_lt
  have hn0 := h.n_pos
  refine At.seq (blk_entry E.s0 E.A E.v E.d E.e E.p E.M (BitVec.ofInt 32 E.P.digraph) (BitVec.ofInt 32 st.val)
    E.P.n hn hn0 hdi h.p_v h.p_d h.p_e h.p_p h.p_M (by rw [toNat_ofInt32]; exact h.f_dg)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h.f_n) (h.load_val hI)) ?_
  intro d0 hr0 hz0 hm0 hdf0
  have hI0 : Inv E st.val 0 st d0 :=
    ⟨by rw [hr0], by rw [hr0], by rw [hr0], by rw [hr0], by rw [hr0], by rw [hr0], by rw [hr0], by rw [hr0]; rfl,
      by rw [hr0], by rw [hr0], by rw [hz0]; rfl, hdf0, by rw [hm0]; exact hI, fun x _ => hM x, hv⟩
  obtain ⟨k, hk⟩ : ∃ k, E.P.n = k + 1 := ⟨E.P.n - 1, by omega⟩
  rw [hk] at hl
  refine loop_run h st.val _ k 0 st d0 (by omega) hI0 ?_
  intro d1 hD
  rw [hl] at hD
  have himg := h.store_val hD.mem st'.val
  have hret1 : Mem.loadInt (Mem.storeInt d1.dmem (E.A + 56#64) 4 (BitVec.ofInt 32 st'.val).toInt)
      d1.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) := by
    rw [hD.rsp, ← hret]; exact h.load_ret himg
  have hz := hD.zmm
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d1 E.A (BitVec.ofInt 32 st'.val)
    E.s0.regs.rbx.toBitVec E.s0.regs.rbp.toBitVec E.s0.regs.r12.toBitVec E.s0.regs.r13.toBitVec
    E.s0.regs.r14.toBitVec E.s0.regs.r15.toBitVec ra
    (by rw [hz]; rfl) (by rw [hD.r13, lo32]) (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hz]; rfl)
    (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hz]; rfl) (h.mapped_val hD.mem) hret1)
  rintro u ⟨hpc, hr, hm', hdf⟩
  refine ⟨hpc, ?_, by rw [hr, hD.rsp], ⟨by rw [hr] <;> rfl, by rw [hr] <;> rfl, by rw [hr] <;> rfl,
    by rw [hr] <;> rfl, by rw [hr] <;> rfl, by rw [hr] <;> rfl⟩, by rw [hdf, hD.df], by rw [hm']; exact himg⟩
  rw [hr]
  have := hD.rax
  cases b <;> exact this

end NautyVerified.Hybrid.IgAsm
