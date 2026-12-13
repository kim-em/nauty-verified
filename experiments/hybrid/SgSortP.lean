import SgSortL

/-!
# `sortindirect`'s partition step (instructions 550-800): `partStep`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem pivot_inInt {y : Nat → Int} (lab : Nat → Int) (hy : ∀ i, NautyVerified.Word.InInt (y i)) (x0 nn : Nat) :
    NautyVerified.Word.InInt (pivot y lab x0 nn) := by
  unfold pivot; split
  · exact med3_inInt (hy _) (hy _) (hy _)
  · exact med3_inInt (med3_inInt (hy _) (hy _) (hy _)) (med3_inInt (hy _) (hy _) (hy _))
      (med3_inInt (hy _) (hy _) (hy _))

theorem ofInt_sub32 (x y : Int) : BitVec.ofInt 32 x - BitVec.ofInt 32 y = BitVec.ofInt 32 (x - y) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_sub_bmod, Int.sub_bmod_bmod]

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- One partition step (instruction 550, after the pop) back to the pop (instruction 523). -/
theorem part_step (S : St) (r0 : Reg64s) (Q : MachineState → Prop) (x0 nn t : Nat) (hnn : 11 ≤ nn)
    (hs : x0 + nn ≤ E.P.n)
    (hA : r0.rdi.toBitVec = E.A) (hr9 : r0.r9.toBitVec = E.lab + BitVec.ofNat 64 (4 * x0))
    (hr11 : r0.r11.toBitVec = E.hits) (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 nn)
    (hr13 : r0.r13.toBitVec = BitVec.ofNat 64 t) (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 x0)
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (hL : Proofs.RefineSg.LabOK E.P.n S.lab)
    (R : (Nat → Int) × (Nat → Int) × Nat) (hR : partStep S.hits x0 nn S.lab S.stk t = some R)
    (d : MachineData) (hd : d.regs = r0) (himg : E.Img S d.dmem)
    (cont : ∀ d' : MachineData, d'.regs.rdi = r0.rdi → d'.regs.rsp = r0.rsp → d'.regs.r8 = r0.r8 →
      d'.regs.r11 = r0.r11 → d'.regs.r13.toBitVec = BitVec.ofNat 64 R.2.2 →
      (∃ a b, d'.zmms = { d.zmms with zmm6 := a, zmm7 := b }) → d'.df = d.df →
      E.Img { S with lab := R.1, stk := R.2.1 } d'.dmem → At 523 d' Q) :
    At 550 d Q := by
  have hn := h.n_lt
  have hv := pivot_inInt S.lab hhits x0 nn
  unfold partStep at hR
  dsimp only at hR
  generalize hvd : pivot S.hits S.lab x0 nn = v at hR hv
  refine blk_piv h S r0 Q x0 nn hnn hs hr9 hr11 hr12 hhits hL d hd himg fun d1 hd1 z1 df1 m1 => ?_
  obtain ⟨a1, b1, c1, e1, g1, hd1⟩ := hd1
  rw [hvd] at hd1
  refine At.seq (blk_p0 d1 nn (by omega) (by omega) (by rw [hd1]; exact hr12)) fun d2 r2 z2 m2 df2 => ?_
  have hp0 : Proofs.RefineSg.PartOK E.P.n x0 nn ⟨S.lab, 0, 0, nn - 1, nn - 1⟩ :=
    ⟨hL, hs, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩
  have hPok := Proofs.RefineSg.partLoop_ok hn S.hits x0 nn v (nn + 1) _ hp0 (by dsimp only; omega)
  generalize hPd : partLoop S.hits x0 nn v (nn + 1) ⟨S.lab, 0, 0, nn - 1, nn - 1⟩ = P at hR hPok
  refine loop_pl h S d1.regs d.zmms d.df Q x0 nn v hv (by rw [hd1]; exact hr9) (by rw [hd1]; exact hr11)
    (by rw [hd1]) hhits P (fun d3 hd3 z3 df3 m3 => ?_) (nn + 1) _ d2 hp0 (by dsimp only; omega) hPd
    ⟨d1.regs.rbp, d1.regs.r10, d1.regs.r15, by
      rw [r2]; simp only [pRegs, swI _ (by omega : (0 : Int) ≤ (nn : Int) - 1) (by omega),
        show ((nn : Int) - 1).toNat = nn - 1 by omega]; rfl⟩
    (by rw [z2, z1]) (by rw [df2, df1]) (by rw [m2, m1]; exact himg)
  obtain ⟨a3, b3, c3, hd3⟩ := hd3
  obtain ⟨hPO, hbc⟩ := hPok
  have := hPO.a0; have := hPO.ab; have := hPO.bc; have := hPO.cd; have := hPO.dn
  have hdc' : BitVec.ofInt 32 P.xd - BitVec.ofInt 32 P.xc = BitVec.ofNat 32 (P.xd - P.xc).toNat := by
    rw [ofInt_sub32, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]
  have he' : BitVec.ofNat 32 nn - 1 - BitVec.ofInt 32 P.xd = BitVec.ofNat 32 ((nn : Int) - 1 - P.xd).toNat := by
    rw [show BitVec.ofNat 32 ((nn : Int) - 1 - P.xd).toNat = BitVec.ofInt 32 ((nn : Int) - 1 - P.xd) by
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)],
      show BitVec.ofNat 32 nn = BitVec.ofInt 32 (nn : Int) by rw [BitVec.ofInt_natCast],
      show (1 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ofInt_sub32, ofInt_sub32]
  refine At.seq (blk_pq d3 r0.r9.toBitVec P.xa.toNat P.xb.toNat nn (P.xd - P.xc).toNat ((nn : Int) - 1 - P.xd).toNat
    (BitVec.ofInt 32 P.xc) (BitVec.ofInt 32 P.xd) (by omega) (by omega) (by omega) (by omega) (by omega) hdc' he'
    (by rw [hd3, hd1]) (by rw [hd3]) (by rw [hd3]) (by rw [hd3]) (by rw [hd3]) (by rw [hd3, hd1]; exact hr12))
    fun d4 r4 z4 m4 df4 => ?_
  rw [show P.xb - P.xa = ((P.xb.toNat - P.xa.toNat : Nat) : Int) by omega,
    show P.xd - P.xc = (((P.xd - P.xc).toNat : Nat) : Int) by omega,
    show (nn : Int) - 1 - P.xd = ((((nn : Int) - 1 - P.xd).toNat : Nat) : Int) by omega,
    show P.xa = ((P.xa.toNat : Nat) : Int) by omega] at hR
  generalize P.xa.toNat = a at *
  simp only [Int.toNat_natCast] at hR
  generalize hb : P.xb.toNat = b at *
  generalize hdcd : (P.xd - P.xc).toNat = dc at *
  generalize hed : ((nn : Int) - 1 - P.xd).toNat = e at *
  have hs1 : (if ((b - a : Nat) : Int) > (a : Int) then (a : Int) else ((b - a : Nat) : Int)) =
      ((if b - a > a then a else b - a : Nat) : Int) := by split <;> split <;> omega
  have hs2 : (if ((dc : Nat) : Int) > (e : Int) then (e : Int) else ((dc : Nat) : Int)) =
      ((if dc > e then e else dc : Nat) : Int) := by split <;> split <;> omega
  have hs1b : (if b - a > a then a else b - a) ≤ a ∧ (if b - a > a then a else b - a) ≤ b - a := by
    split <;> omega
  have hs2b : (if dc > e then e else dc) ≤ e ∧ (if dc > e then e else dc) ≤ dc := by split <;> omega
  rw [hs1, hs2] at hR
  generalize (if b - a > a then a else b - a) = s1 at *
  generalize (if dc > e then e else dc) = s2 at *
  rw [show (P.xb - (s1 : Int)).toNat = b - s1 by omega, Int.toNat_natCast, Int.toNat_natCast,
    show x0 + nn - s2 = x0 + (nn - s2) by omega,
    show (x0 : Int) + ((nn : Int) - (dc : Int)) = ((x0 + (nn - dc) : Nat) : Int) by omega] at hR
  have hL1 := Proofs.RefineSg.swapRun_ok hn x0 (x0 + (b - s1)) s1 0 P.lab hPO.lab (by omega) (by omega)
  refine loop_sw1 h S d4.regs d4.zmms d4.df Q x0 (x0 + (b - s1)) s1 (by omega) (by rw [r4, hd3, hd1]; exact hr9)
    (by rw [r4, hr9, ixa]) (by rw [r4]) _ (fun d5 hd5 z5 df5 m5 => ?_) s1 0 P.lab d4 (by omega) (by omega)
    (by omega) hPO.lab rfl ⟨d4.regs.r12, d4.regs.r14, by rw [r4]⟩ rfl rfl (by rw [m4]; exact m3)
  obtain ⟨a5, b5, hd5⟩ := hd5
  refine At.seq (blk_pm d5 r0.r9.toBitVec b nn s2 (by omega) (by omega) (by omega) (by rw [hd5, r4, hd3, hd1])
    (by rw [hd5, r4, hd3]; exact congrArg (BitVec.ofNat 64) hb) (by rw [z5, z4]) (by rw [hd5, r4])) fun d6 r6 z6 m6 df6 => ?_
  refine loop_sw2 h S d6.regs d6.zmms d6.df Q (x0 + b) (x0 + (nn - s2)) s2 (by omega) (by rw [r6, hr9, ixa _ x0 b])
    (by rw [r6, hr9, ixa _ x0 (nn - s2)]) (by rw [r6, hd5, r4]) _ (fun d7 hd7 z7 df7 m7 => ?_) s2 0 _ d6 (by omega) (by omega)
    (by omega) hL1 rfl ⟨d6.regs.r12, d6.regs.r14, by rw [r6]⟩ rfl rfl (by rw [m6]; exact m5)
  obtain ⟨a7, b7, hd7⟩ := hd7
  refine At.seq (blk_pr d7 (BitVec.ofNat 64 nn) r0.r14.toBitVec (b - a) dc (by omega) (by omega)
    (by rw [z7, z6, z5, z4]) (by rw [z7, z6, z5, z4, hd3, hd1]) (by rw [hd7, r6, hd5, r4])
    (by rw [hd7, r6, hd5, r4])) fun d8 r8 z8 m8 df8 => ?_
  have hz8 : d8.zmms = { d.zmms with zmm6 := vx r0.r14.toBitVec, zmm7 := vx (BitVec.ofNat 64 nn) } := by
    rw [z8, z7, z6, z5, z4, z3, hd3, hd1]
  have hdf8 : d8.df = d.df := by rw [df8, df7, df6, df5, df4, df3]
  have q8 : d8.regs = { d7.regs with r12 := .ofBitVec (BitVec.ofNat 64 nn), r14 := .ofBitVec r0.r14.toBitVec } := r8
  by_cases hbd : b - a ≤ dc
  · rw [if_pos hbd]
    rw [if_neg (by omega)] at hR
    cases h1 : pushIf (some (S.stk, t)) ((x0 + (nn - dc) : Nat) : Int) ((dc : Nat) : Int) with
    | none => rw [h1] at hR; simp [pushIf] at hR
    | some st1 =>
    obtain ⟨stk1, t1⟩ := st1
    rw [h1] at hR
    cases h2 : pushIf (some (stk1, t1)) (x0 : Int) ((b - a : Nat) : Int) with
    | none => rw [h2] at hR; simp at hR
    | some st2 =>
    obtain ⟨stk2, t2⟩ := st2
    rw [h2] at hR
    simp only [Option.map_some, Option.some.injEq] at hR
    subst hR
    refine push_b2 h { S with lab := swapRun (x0 + b) (x0 + (nn - s2)) s2 0 (swapRun x0 (x0 + (b - s1)) s1 0 P.lab) } Q d8 t x0 nn dc (by omega) (by omega)
      (by rw [q8, hd7, r6, hd5, r4, hd3, hd1]; exact hA) (by rw [q8, hd7, r6, hd5, r4, hd3, hd1]; exact hr13)
      (by rw [q8]; exact hr14) (by rw [q8]) (by rw [q8, hd7, r6, hd5, r4]) (by rw [m8]; exact m7) stk1 t1 h1
      fun d9 hd9 h9 z9 df9 m9 => ?_
    obtain ⟨a9, b9, hd9⟩ := hd9
    refine push_a2 h _ Q d9 t1 x0 (b - a) (by omega) (by omega)
      (by rw [hd9, q8, hd7, r6, hd5, r4, hd3, hd1]; exact hA) h9
      (by rw [hd9, q8]; exact hr14) (by rw [hd9, q8, hd7, r6, hd5, r4]) m9 stk2 t2 h2
      fun d10 hd10 h10 z10 df10 m10 => ?_
    obtain ⟨a10, b10, hd10⟩ := hd10
    exact cont d10 (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1]) (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1])
      (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1]) (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1]) h10
      ⟨vx r0.r14.toBitVec, vx (BitVec.ofNat 64 nn), by rw [z10, z9, hz8]⟩ (by rw [df10, df9, hdf8]) m10
  · rw [if_neg hbd]
    rw [if_pos (by omega)] at hR
    cases h1 : pushIf (some (S.stk, t)) (x0 : Int) ((b - a : Nat) : Int) with
    | none => rw [h1] at hR; simp [pushIf] at hR
    | some st1 =>
    obtain ⟨stk1, t1⟩ := st1
    rw [h1] at hR
    cases h2 : pushIf (some (stk1, t1)) ((x0 + (nn - dc) : Nat) : Int) ((dc : Nat) : Int) with
    | none => rw [h2] at hR; simp at hR
    | some st2 =>
    obtain ⟨stk2, t2⟩ := st2
    rw [h2] at hR
    simp only [Option.map_some, Option.some.injEq] at hR
    subst hR
    refine push_a1 h { S with lab := swapRun (x0 + b) (x0 + (nn - s2)) s2 0 (swapRun x0 (x0 + (b - s1)) s1 0 P.lab) } Q d8 t x0 (b - a) (by omega) (by omega)
      (by rw [q8, hd7, r6, hd5, r4, hd3, hd1]; exact hA) (by rw [q8, hd7, r6, hd5, r4, hd3, hd1]; exact hr13)
      (by rw [q8]; exact hr14) (by rw [q8, hd7, r6, hd5, r4]) (by rw [m8]; exact m7) stk1 t1 h1
      fun d9 hd9 h9 z9 df9 m9 => ?_
    obtain ⟨a9, b9, hd9⟩ := hd9
    refine push_b1 h _ Q d9 t1 x0 nn dc (by omega) (by omega)
      (by rw [hd9, q8, hd7, r6, hd5, r4, hd3, hd1]; exact hA) h9
      (by rw [hd9, q8]; exact hr14) (by rw [hd9, q8]) (by rw [hd9, q8, hd7, r6, hd5, r4]) m9 stk2 t2 h2
      fun d10 hd10 h10 z10 df10 m10 => ?_
    obtain ⟨a10, b10, hd10⟩ := hd10
    exact cont d10 (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1]) (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1])
      (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1]) (by rw [hd10, hd9, q8, hd7, r6, hd5, r4, hd3, hd1]) h10
      ⟨vx r0.r14.toBitVec, vx (BitVec.ofNat 64 nn), by rw [z10, z9, hz8]⟩ (by rw [df10, df9, hdf8]) m10

end

end NautyVerified.Hybrid.SgAsm
