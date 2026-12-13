import SgSortI

/-!
# `sortindirect`'s partition on the extra fragments: `scanL`, `scanR`, `partLoop`

Instructions 680-719. The cursors `xa`, `xb` are in `eax`, `ebx` (nonnegative), `xc`, `xd` in
`ecx`, `edx` as `int`s (`xc` reaches `-1`), the pivot in `esi` (`pRegs`).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem swI (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).setWidth 64 = BitVec.ofNat 64 x.toNat := by
  rw [show x = (x.toNat : Int) by omega, BitVec.ofInt_natCast, Int.toNat_natCast, setWidth_ofNat' _ (by omega)]

theorem ofInt_dec32 (x : Int) : BitVec.ofInt 32 x - 1#32 = BitVec.ofInt 32 (x - 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, show (1#32).toInt = 1 from rfl]
  simp only [Int.bmod_sub_bmod]

theorem ofNat_dec32 (c : Nat) : BitVec.ofNat 32 c - 1#32 = BitVec.ofInt 32 ((c : Int) - 1) := by
  rw [← ofInt_dec32, BitVec.ofInt_natCast]

theorem swap_eq (l : Nat → Int) (P Q : Nat) :
    upd (upd l Q (l P)) P (l Q) = swap l P Q := by
  funext i; simp only [swap, upd]; by_cases a : i = P <;> by_cases b : i = Q <;> simp [a, b] <;> (intro e; simp [e])

/-- The registers of the partition at a cursor state `p`. -/
abbrev pRegs (r0 : Reg64s) (a b c : UInt64) (p : Part) : Reg64s :=
  { r0 with
    rax := .ofBitVec (BitVec.ofNat 64 p.xa.toNat), rbx := .ofBitVec (BitVec.ofNat 64 p.xb.toNat),
    rcx := .ofBitVec ((BitVec.ofInt 32 p.xc).setWidth 64), rdx := .ofBitVec ((BitVec.ofInt 32 p.xd).setWidth 64),
    rbp := a, r10 := b, r15 := c }

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `scanL` from `p` (instruction 680) to the right scan (instruction 695). -/
theorem loop_scl (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (x0 nn : Nat)
    (v : Int) (hv : NautyVerified.Word.InInt v)
    (hr9 : r0.r9.toBitVec = E.lab + BitVec.ofNat 64 (4 * x0)) (hr11 : r0.r11.toBitVec = E.hits)
    (hrsi : r0.rsi.toBitVec = (BitVec.ofInt 32 v).setWidth 64)
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (R : Part)
    (cont : ∀ d : MachineData, (∃ a b c, d.regs = pRegs r0 a b c R) → d.zmms = z → d.df = df →
      E.Img { S with lab := R.lab } d.dmem → At 695 d Q) :
    ∀ (f : Nat) (p : Part) (d : MachineData), Proofs.RefineSg.PartOK E.P.n x0 nn p → p.xc + 1 - p.xb ≤ f →
      scanL S.hits x0 v f p = R → (∃ a b c, d.regs = pRegs r0 a b c p) → d.zmms = z → d.df = df →
      E.Img { S with lab := p.lab } d.dmem → At 680 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero =>
    intro p d hP hf hR ⟨a, b, c, hd⟩ hz hdf himg
    have := hP.a0; have := hP.ab; have := hP.bc; have := hP.cd; have := hP.dn; have := hP.seg
    simp only [scanL] at hR
    subst hR
    refine At.seq (blk_sl1 d p.xb.toNat (BitVec.ofInt 32 p.xc) (by omega) (by rw [hd]) (by rw [hd]))
      fun d1 r1 z1 m1 df1 => ?_
    rw [toInt_ofInt32 _ (by omega) (by omega), if_pos (by omega)]
    exact cont d1 ⟨a, b, c, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ f ih =>
    intro p d hP hf hR ⟨a, b, c, hd⟩ hz hdf himg
    have := hP.a0; have := hP.ab; have := hP.bc; have := hP.cd; have := hP.dn; have := hP.seg
    simp only [scanL] at hR
    refine At.seq (blk_sl1 d p.xb.toNat (BitVec.ofInt 32 p.xc) (by omega) (by rw [hd]) (by rw [hd]))
      fun d1 r1 z1 m1 df1 => ?_
    rw [toInt_ofInt32 _ (by omega) (by omega)]
    by_cases hbc : p.xc < (p.xb.toNat : Int)
    · rw [if_pos hbc]
      rw [if_neg (by omega)] at hR
      subst hR
      exact cont d1 ⟨a, b, c, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
    rw [if_neg hbc]
    rw [if_pos (by omega)] at hR
    have hxb : p.xb.toNat < nn := by omega
    obtain ⟨l0, l1⟩ := hP.lab.1 (x0 + p.xb.toNat) (by omega)
    generalize hy : (p.lab (x0 + p.xb.toNat)).toNat = y at hR
    have hyn : y < E.P.n := by omega
    have hl := h.ld_labN himg x0 p.xb.toNat (by omega) y (by show p.lab _ = _; omega) (by omega)
    have hw := h.ld_hitsW himg y hyn
    rw [← hr9, ← m1] at hl
    rw [← m1] at hw
    refine At.seq (blk_sl2 d1 _ _ p.xb.toNat y (BitVec.ofInt 32 v) (BitVec.ofInt 32 (S.hits y)) (by omega) (by omega)
      (by rw [r1, hd]) (by rw [r1, hd]; exact hr11) (by rw [r1, hd]) (by rw [r1, hd]; exact hrsi) hl hw)
      fun d2 r2 z2 m2 df2 => ?_
    rw [i32_toInt (hhits y), i32_toInt hv]
    by_cases hgt : v < S.hits y
    · rw [if_pos hgt]
      rw [if_neg (by omega)] at hR
      subst hR
      exact cont d2 ⟨_, _, _, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf])
        (by rw [m2, m1]; exact himg)
    rw [if_neg hgt]
    rw [if_pos (by omega)] at hR
    have hiff := ofInt32_inj _ _ (hhits y) hv
    by_cases heq : S.hits y = v
    · rw [if_pos (hiff.mpr heq)]
      rw [if_pos heq] at hR
      have hxa : p.xa.toNat < nn := by omega
      have hz' := h.ld_labW himg x0 p.xa.toNat (by omega)
      rw [← hr9, ← m1, ← m2] at hz'
      have himg1 := h.st_labx himg x0 p.xb.toNat (by omega) (p.lab (x0 + p.xa.toNat))
      have himg2 := h.st_labx himg1 x0 p.xa.toNat (by omega) (y : Int)
      rw [BitVec.ofInt_natCast, ← hr9, ← m1, ← m2] at himg2
      refine At.seq (blk_sl3 d2 _ p.xa.toNat p.xb.toNat y _ (by omega) (by omega) (by omega)
        (by rw [r2, r1, hd]) (by rw [r2, r1, hd]) (by rw [r2, r1, hd]) (by rw [r2]) hz'
        (by rw [m2, m1, hr9]; exact some_isSome (h.ld_labW himg x0 p.xb.toNat (by omega)))
        (by rw [m2, m1, hr9]; exact some_isSome (h.ld_labW himg1 x0 p.xa.toNat (by omega)))) fun d3 r3 z3 m3 df3 => ?_
      refine At.seq (blk_sl4 d3 p.xb.toNat (by omega) (by rw [r3, r2, r1, hd])) fun d4 r4 z4 m4 df4 => ?_
      have hsw : upd (upd p.lab (x0 + p.xb.toNat) (p.lab (x0 + p.xa.toNat))) (x0 + p.xa.toNat) (y : Int) =
          swap p.lab (x0 + p.xa.toNat) (x0 + p.xb.toNat) := by
        rw [show (y : Int) = p.lab (x0 + p.xb.toNat) by omega, swap_eq]
      refine ih { p with lab := swap p.lab (x0 + p.xa.toNat) (x0 + p.xb.toNat), xa := p.xa + 1, xb := p.xb + 1 } d4 ⟨hP.lab.swap hn (by omega) (by omega), hP.seg, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, hP.cd, hP.dn⟩ (by dsimp only; omega) hR
        ⟨_, _, _, by
          rw [r4, r3, r2, r1, hd]
          simp only [pRegs, show (p.xa + 1).toNat = p.xa.toNat + 1 by omega,
            show (p.xb + 1).toNat = p.xb.toNat + 1 by omega]; rfl⟩
        (by rw [z4, z3, z2, z1, hz]) (by rw [df4, df3, df2, df1, hdf]) ?_
      rw [m4, m3]; dsimp only; rw [← hsw]; exact himg2
    · rw [if_neg (fun e => heq (hiff.mp e))]
      rw [if_neg heq] at hR
      refine At.seq (blk_sl4 d2 p.xb.toNat (by omega) (by rw [r2, r1, hd])) fun d3 r3 z3 m3 df3 => ?_
      refine ih { p with xb := p.xb + 1 } d3 ⟨hP.lab, hP.seg, hP.a0, by dsimp only; omega, by dsimp only; omega, hP.cd, hP.dn⟩
        (by dsimp only; omega) hR
        ⟨_, _, _, by rw [r3, r2, r1, hd]; simp only [pRegs, show (p.xb + 1).toNat = p.xb.toNat + 1 by omega]; rfl⟩
        (by rw [z3, z2, z1, hz]) (by rw [df3, df2, df1, hdf]) (by rw [m3, m2, m1]; exact himg)

end

end NautyVerified.Hybrid.SgAsm
