import SgSortS

/-!
# The extra fragments' `CELLSTART`s and pushes (instructions 838-885): `fragRun`, `frags`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `fragRun` from `k` (instruction 860) to the fragment's end (instruction 869). -/
theorem loop_fr (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (jm1 l : Nat)
    (w3 : Int) (hw3 : NautyVerified.Word.InInt w3) (hj : jm1 < E.P.n) (hl : l < E.P.n)
    (hr8 : r0.r8.toBitVec = E.lab) (hr10 : r0.r10.toBitVec = E.cst) (hr11 : r0.r11.toBitVec = E.hits)
    (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 jm1) (hrdx : r0.rdx.toBitVec = (BitVec.ofInt 32 w3).setWidth 64)
    (hrsi : r0.rsi.toBitVec = BitVec.ofNat 64 l)
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i))
    (R : Nat × (Nat → Int))
    (cont : ∀ d : MachineData, (∃ c, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 R.1), rcx := c }) →
      d.zmms = z → d.df = df → E.Img { S with cst := R.2 } d.dmem → At 869 d Q) :
    ∀ f k (cst : Nat → Int) (d : MachineData), k ≤ jm1 → jm1 ≤ f + k →
      fragRun S.lab S.hits jm1 l w3 f k cst = R →
      (∃ c, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 k), rcx := c }) → d.zmms = z → d.df = df →
      E.Img { S with cst } d.dmem → At 860 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero =>
    intro k cst d hk hf hR ⟨c, hd⟩ hz hdf himg
    simp only [fragRun] at hR
    subst hR
    refine At.seq (blk_h1a d k jm1 (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hr12))
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_pos (by omega)]
    exact cont d1 ⟨c, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ f ih =>
    intro k cst d hk hf hR ⟨c, hd⟩ hz hdf himg
    simp only [fragRun] at hR
    refine At.seq (blk_h1a d k jm1 (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hr12))
      fun d1 r1 z1 m1 df1 => ?_
    by_cases hkj : jm1 ≤ k
    · rw [if_pos hkj]
      rw [if_neg (by omega)] at hR
      subst hR
      exact cont d1 ⟨c, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
    rw [if_neg hkj]
    obtain ⟨l0, l1⟩ := hlab (k + 1) (by omega)
    generalize hy : (S.lab (k + 1)).toNat = y at hR
    have hl' := h.load_lab himg (k + 1) (by omega)
    rw [show ({ S with cst } : St).lab (k + 1) = (y : Int) by show S.lab (k + 1) = _; omega,
      nat_word y (by omega)] at hl'
    have hw := h.ld_hitsW himg y (by omega)
    rw [← m1] at hl' hw
    refine At.seq (blk_h1b d1 E.lab E.hits k y (BitVec.ofInt 32 (S.hits y)) (BitVec.ofInt 32 w3) (by omega) (by omega)
      (by rw [r1, hd]; exact hr8) (by rw [r1, hd]; exact hr11) (by rw [r1, hd]) (by rw [r1, hd]; exact hrdx)
      hl' hw) fun d2 r2 z2 m2 df2 => ?_
    have hiff := ofInt32_inj _ _ (hhits y) hw3
    by_cases heq : S.hits y = w3
    · rw [if_pos (hiff.mpr heq)]
      rw [if_pos ⟨by omega, heq⟩] at hR
      have himg1 := h.store_cst himg y (by omega) (l : Int)
      rw [BitVec.ofInt_natCast, ← m1, ← m2] at himg1
      refine At.seq (blk_h2 d2 E.cst k y l (by omega) (by omega) (by omega) (by rw [r2, r1, hd]; exact hr10) (by rw [r2])
        (by rw [r2, r1, hd]; exact hrsi) (by rw [r2, r1, hd])
        (by rw [m2, m1]; exact some_isSome (h.load_int himg 3 (by simp [Ctx.regions]) _ rfl y
          (by simp [Ctx.regions]; omega)))) fun d3 r3 z3 m3 df3 => ?_
      exact ih (k + 1) _ d3 (by omega) (by omega) hR ⟨_, by rw [r3, r2, r1, hd]⟩ (by rw [z3, z2, z1, hz])
        (by rw [df3, df2, df1, hdf]) (by rw [m3]; exact himg1)
    · rw [if_neg (fun e => heq (hiff.mp e))]
      rw [if_neg (fun e => heq e.2)] at hR
      subst hR
      exact cont d2 ⟨_, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) (by rw [m2, m1]; exact himg)

end

end NautyVerified.Hybrid.SgAsm
