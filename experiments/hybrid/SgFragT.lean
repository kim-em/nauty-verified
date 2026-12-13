import SgFrag

/-!
# The end of the extra fragments (instructions 886-916): `v1` swapped into `active`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- From the exchange test (instruction 886) back to `.Lnd` (instruction 356). -/
theorem tail_x (s t : St) (Q : MachineState → Prop) (v1 : Nat) (hv1 : v1 < E.P.n) (bp : Int)
    (hbp : -1 ≤ bp ∧ bp < 2 ^ 31) (hna : s.nactive ≤ E.P.n)
    (hpa : 0 ≤ bp → bp < s.nactive ∧ 0 ≤ s.act bp.toNat ∧ s.act bp.toNat < E.P.n)
    (X15 : BitVec 64) (d : MachineData) (hA : d.regs.rdi.toBitVec = E.A)
    (hr14 : d.regs.r14.toBitVec = (BitVec.ofInt 32 bp).setWidth 64)
    (hr13 : d.regs.r13.toBitVec = BitVec.ofNat 64 s.nactive)
    (hz11 : d.zmms.zmm11 = vx (BitVec.ofNat 64 v1)) (hz15 : d.zmms.zmm15 = vx X15) (himg : E.Img s d.dmem)
    (ht : (if bp ≥ 0 ∧ !isElt s.active v1 then
        some { s with active := addElt (delElt s.active (s.act bp.toNat).toNat) v1, act := upd s.act bp.toNat v1 }
      else some s) = some t)
    (cont : ∀ d' : MachineData, (∃ a b c e g, d'.regs =
        { d.regs with rbp := a, rax := b, rcx := c, rdx := e, rsi := g, r12 := .ofBitVec X15 }) → d'.zmms = { d.zmms with zmm9 := vx (BitVec.ofNat 64 s.nactive) } →
      d'.df = d.df → E.Img t d'.dmem → At 356 d' Q) :
    At 886 d Q := by
  have hn := h.n_lt
  have hm64 : ∀ c, c < E.P.n → c / 64 < E.P.m := by intro c hc; have := h.n_le; omega
  refine At.seq (blk_t1 d (BitVec.ofNat 64 v1) bp ⟨by omega, hbp.2⟩ hz11 hr14) fun d1 r1 z1 m1 df1 => ?_
  by_cases hb0 : bp < 0
  · rw [if_pos hb0]
    rw [if_neg (fun e => by have := e.1; omega), Option.some.injEq] at ht
    subst ht
    refine At.seq (blk_t6 d1 X15 (by rw [z1]; exact hz15)) fun d2 r2 z2 m2 df2 => ?_
    exact cont d2 ⟨_, d.regs.rax, d.regs.rcx, d.regs.rdx, d.regs.rsi, by rw [r2, r1]⟩
      (by rw [z2, z1, r1]; simp only [hr13]) (by rw [df2, df1]) (by rw [m2, m1]; exact himg)
  rw [if_neg hb0]
  refine At.seq (blk_fb3 d1 v1 (by omega) (by rw [r1])) fun d2 r2 z2 m2 df2 => ?_
  have lw := h.load_word himg (v1 / 64) (hm64 v1 hv1)
  rw [← m1, ← m2] at lw
  refine At.seq (blk_t2 d2 E.A E.active _ v1 (by omega) (by rw [r2, r1]; exact hA) (by rw [r2]) (by rw [r2])
    (by rw [m2, m1]; exact h.l16 himg) lw) fun d3 r3 z3 m3 df3 => ?_
  by_cases hw : ¬ (s.active (v1 / 64) &&& bit v1) = 0#64
  · rw [if_neg hw]
    rw [if_neg (fun e => by simp [isElt, hw] at e), Option.some.injEq] at ht
    subst ht
    refine At.seq (blk_t6 d3 X15 (by rw [z3, z2, z1]; exact hz15)) fun d4 r4 z4 m4 df4 => ?_
    exact cont d4 ⟨_, _, _, _, d.regs.rsi, by rw [r4, r3, r2, r1]⟩
      (by rw [z4, z3, z2, z1, r3, r2, r1]; simp only [hr13]) (by rw [df4, df3, df2, df1])
      (by rw [m4, m3, m2, m1]; exact himg)
  have hw' : (s.active (v1 / 64) &&& bit v1) = 0#64 := Classical.byContradiction fun e => hw e
  rw [if_pos hw']
  rw [if_pos ⟨by omega, by simp [isElt, hw']⟩, Option.some.injEq] at ht
  subst ht
  obtain ⟨hbn, ha0, ha1⟩ := hpa (by omega)
  generalize hx : (s.act bp.toNat).toNat = x at cont
  have hbpI := swI bp (by omega) (by omega)
  have hxl := h.load_act himg bp.toNat (by omega)
  rw [show s.act bp.toNat = (x : Int) by omega, nat_word x (by omega)] at hxl
  refine At.seq (blk_t3 d3 E.A E.act bp.toNat x (by omega) (by omega) (by rw [r3, r2, r1]; exact hA)
    (by rw [r3, r2, r1, hr14, hbpI]) (by rw [m3, m2, m1]; exact h.l56 himg) (by rw [m3, m2, m1]; exact hxl))
    fun d4 r4 z4 m4 df4 => ?_
  refine At.seq (blk_fb4 d4 x (by omega) (by rw [r4])) fun d5 r5 z5 m5 df5 => ?_
  have lw2 := h.load_word himg (x / 64) (hm64 x (by omega))
  refine At.seq (blk_t4 d5 E.A E.active _ x (by omega) (by rw [r5, r4, r3, r2, r1]; exact hA) (by rw [r5, r4])
    (by rw [r5]) (by rw [m5, m4, m3, m2, m1]; exact h.l16 himg) (by rw [m5, m4, m3, m2, m1]; exact lw2))
    fun d6 r6 z6 m6 df6 => ?_
  have himg6 : E.Img { s with active := delElt s.active x } d6.dmem := by
    rw [m6, m5, m4, m3, m2, m1]; exact h.store_word himg (x / 64) (hm64 x (by omega)) _ _ rfl
  refine At.seq (blk_fb5 d6 v1 (by omega) (by rw [r6, r5, r4, r3, r2, r1])) fun d7 r7 z7 m7 df7 => ?_
  have lw3 := h.load_word himg6 (v1 / 64) (hm64 v1 hv1)
  rw [← m7] at lw3
  refine At.seq (blk_t5 d7 E.A E.active _ v1 (by omega) (by rw [r7, r6, r5, r4, r3, r2, r1]; exact hA)
    (by rw [r7]) (by rw [r7]) (by rw [m7]; exact h.l16 himg6) lw3) fun d8 r8 z8 m8 df8 => ?_
  have himg8 : E.Img { s with active := addElt (delElt s.active x) v1 } d8.dmem := by
    rw [m8, m7]; exact h.store_word himg6 (v1 / 64) (hm64 v1 hv1) _ _ rfl
  have himg9 := h.store_act himg8 bp.toNat (by omega) (v1 : Int)
  rw [BitVec.ofInt_natCast] at himg9
  refine At.seq (blk_t5b d8 E.act bp.toNat v1 (by omega) (by omega) (by rw [r8, r7, r6, r5, r4])
    (by rw [r8, r7, r6, r5, r4, r3, r2, r1, hr14, hbpI]) (by rw [r8, r7, r6, r5, r4, r3, r2, r1])
    (some_isSome (h.load_act himg8 bp.toNat (by omega)))) fun d9 r9 z9 m9 df9 => ?_
  refine At.seq (blk_t6 d9 X15 (by rw [z9, z8, z7, z6, z5, z4, z3, z2, z1]; exact hz15)) fun d10 r10 z10 m10 df10 => ?_
  exact cont d10 ⟨_, _, _, _, _, by rw [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]⟩
    (by rw [z10, z9, z8, z7, z6, z5, z4, z3, z2, z1, r9, r8, r7, r6, r5, r4, r3, r2, r1]; simp only [hr13])
    (by rw [df10, df9, df8, df7, df6, df5, df4, df3, df2, df1]) (by rw [m10, m9]; exact himg9)

end

end NautyVerified.Hybrid.SgAsm
