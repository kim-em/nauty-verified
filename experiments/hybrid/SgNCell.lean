import SgTCell
import SgBlocksH

/-!
# The nontrivial division of one hit cell: `sameRun`, `divScan`, `setRun`

`loop_run` is `sameRun` (`.Lnd`'s first loop), `loop_ds` is `divScan`, `loop_sr` is `setRun`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem ofInt32_inj (a b : Int) (ha : NautyVerified.Word.InInt a) (hb : NautyVerified.Word.InInt b) :
    BitVec.ofInt 32 a = BitVec.ofInt 32 b ↔ a = b := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  constructor
  · intro e
    have := congrArg BitVec.toInt e
    rwa [toInt_ofInt32 _ (by omega) (by omega), toInt_ofInt32 _ (by omega) (by omega)] at this
  · rintro rfl; rfl

theorem toInt32 {a : Int} (ha : NautyVerified.Word.InInt a) : (BitVec.ofInt 32 a).toInt = a := by
  obtain ⟨a0, a1⟩ := ha
  exact toInt_ofInt32 _ (by omega) (by omega)

/-- The registers the nontrivial division keeps at `.Lnd`. -/
def Fn (E : Ctx) (hc : Nat) (r : Reg64s) (z : RegZmms) (df : Bool) : Prop :=
  r.rdi.toBitVec = E.A ∧ r.rsp = E.s0.regs.rsp ∧
  ((z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5) =
    (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
      vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec)) ∧
  df = E.s0.df ∧ r.r8.toBitVec = E.lab ∧ r.r9.toBitVec = E.ptn ∧ r.r10.toBitVec = E.cst ∧
  r.r11.toBitVec = E.hits ∧ r.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 ∧
  z.zmm10 = vx (E.hcl + BitVec.ofNat 64 (4 * hc))

section fn
variable {E : Ctx} {hc : Nat} {r : Reg64s} {zz : RegZmms} {ff : Bool} (hF : Fn E hc r zz ff)
include hF
theorem Fn.rdi : r.rdi.toBitVec = E.A := hF.1
theorem Fn.rsp : r.rsp = E.s0.regs.rsp := hF.2.1
theorem Fn.z : (zz.zmm0, zz.zmm1, zz.zmm2, zz.zmm3, zz.zmm4, zz.zmm5) =
    (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
      vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec) := hF.2.2.1
theorem Fn.df : ff = E.s0.df := hF.2.2.2.1
theorem Fn.r8 : r.r8.toBitVec = E.lab := hF.2.2.2.2.1
theorem Fn.r9 : r.r9.toBitVec = E.ptn := hF.2.2.2.2.2.1
theorem Fn.r10 : r.r10.toBitVec = E.cst := hF.2.2.2.2.2.2.1
theorem Fn.r11 : r.r11.toBitVec = E.hits := hF.2.2.2.2.2.2.2.1
theorem Fn.r15 : r.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 := hF.2.2.2.2.2.2.2.2.1
theorem Fn.z10 : zz.zmm10 = vx (E.hcl + BitVec.ofNat 64 (4 * hc)) := hF.2.2.2.2.2.2.2.2.2
end fn

/-- At `.Lnd` before the `i`th hit cell of `hc`. -/
structure ND (E : Ctx) (s : St) (i hc : Nat) (d : MachineData) : Prop where
  fn : Fn E hc d.regs d.zmms d.df
  r12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * i)
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s.longcode
  z9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s.nactive)
  img : E.Img s d.dmem


section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `sameRun` from `v2` at `.Lndrun` (instruction 417, past the test `ptn[v2 - 1] > level`): out
    to `.Lnd` if the run ends the cell, else on to the division's scan (instruction 425). -/
theorem loop_run (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (w1 : Int)
    (hw1 : NautyVerified.Word.InInt w1) (R : Nat)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr11 : r0.r11.toBitVec = E.hits)
    (hr13 : r0.r13.toBitVec = (BitVec.ofInt 32 w1).setWidth 64)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hptn : ∀ i, NautyVerified.Word.InInt (S.ptn i))
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (hlast : S.ptn (E.P.n - 1) ≤ E.P.level)
    (c1 : S.ptn (R - 1) ≤ E.P.level → ∀ d : MachineData, (∃ a : UInt64, d.regs = { r0 with
        rax := a, rdx := .ofBitVec (BitVec.ofNat 64 R) }) → d.zmms = z → d.df = df → E.Img S d.dmem →
      At 403 d Q)
    (c2 : ¬ S.ptn (R - 1) ≤ E.P.level → ∀ d : MachineData, (∃ a : UInt64, d.regs = { r0 with
        rax := a, rdx := .ofBitVec (BitVec.ofNat 64 R) }) → d.zmms = z → d.df = df → E.Img S d.dmem →
      At 425 d Q) :
    ∀ f v2 (d : MachineData), 1 ≤ v2 → v2 ≤ E.P.n → E.P.n + 1 ≤ v2 + f → ¬ S.ptn (v2 - 1) ≤ E.P.level →
      sameRun E.P S.lab S.ptn S.hits w1 f v2 = R →
      (∃ a : UInt64, d.regs = { r0 with rax := a, rdx := .ofBitVec (BitVec.ofNat 64 v2) }) → d.zmms = z →
      d.df = df → E.Img S d.dmem → At 417 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  intro f
  induction f with
  | zero => intro v2 d _ h2 h3; omega
  | succ f ih =>
    intro v2 d h1 h2 h3 hle hR ⟨a, hd⟩ hz hdf himg
    simp only [sameRun] at hR
    have hv2n : v2 < E.P.n := by
      rcases Nat.lt_or_ge v2 E.P.n with e | e
      · exact e
      · exact absurd (show S.ptn (v2 - 1) ≤ E.P.level by rw [show v2 = E.P.n by omega]; exact hlast) hle
    obtain ⟨l0, l1⟩ := hlab v2 hv2n
    generalize hx : (S.lab v2).toNat = x at hR
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg v2 hv2n
    rw [show S.lab v2 = (x : Int) by omega, nat_word x (by omega)] at hl
    have hw := h.load_hits himg x hxn
    rw [← toNat_ofInt32] at hw
    refine At.seq (blk_ndrun2 d E.lab E.hits v2 x (BitVec.ofInt 32 w1) (BitVec.ofInt 32 (S.hits x)) (by omega)
      (by omega) (by rw [hd]; exact hr8) (by rw [hd]; exact hr11) (by rw [hd]) (by rw [hd]; exact hr13)
      hl hw) fun d2 r2 z2 m2 df2 => ?_
    have hiff := ofInt32_inj _ _ (hhits x) hw1
    by_cases he : S.hits x = w1
    · rw [if_pos (hiff.mpr he)]
      rw [if_pos ⟨by omega, he⟩] at hR
      have hp := h.load_ptn himg v2 hv2n
      rw [← toNat_ofInt32, ← m2] at hp
      refine At.seq (blk_ndrun3 d2 E.ptn v2 (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (S.ptn v2)) (by omega)
        (by rw [r2, hd]; exact hr9) (by rw [r2, hd]) (by rw [r2, hd]; exact hr15) hp) fun d3 r3 z3 m3 df3 => ?_
      rw [toInt32 (hptn _), toInt_ofInt32 _ hlv.1 hlv.2]
      by_cases hgt : E.P.level < S.ptn v2
      · rw [if_pos hgt]
        have hv2' : v2 + 1 ≤ E.P.n := by
          by_cases e : v2 = E.P.n - 1
          · rw [e] at hgt; omega
          · omega
        exact ih (v2 + 1) d3 (by omega) hv2' (by omega) (by rw [Nat.add_sub_cancel]; omega) hR
          ⟨_, by rw [r3, r2, hd]⟩ (by rw [z3, z2, hz]) (by rw [df3, df2, hdf]) (by rw [m3, m2]; exact himg)
      · rw [if_neg hgt]
        refine At.seq (blk_ndrun4 d3) fun d4 r4 z4 m4 df4 => ?_
        have hR' : R = v2 + 1 := by
          cases f with
          | zero => simp only [sameRun] at hR; omega
          | succ f =>
            simp only [sameRun, Nat.add_sub_cancel] at hR
            rw [if_neg (fun hh => hgt hh.1)] at hR
            omega
        subst hR'
        exact c1 (by rw [Nat.add_sub_cancel]; omega) d4 ⟨_, by rw [r4, r3, r2, hd]⟩ (by rw [z4, z3, z2, hz])
          (by rw [df4, df3, df2, hdf]) (by rw [m4, m3, m2]; exact himg)
    · rw [if_neg (fun e => he (hiff.mp e))]
      rw [if_neg (fun e => he e.2)] at hR
      subst hR
      exact c2 hle d2 ⟨_, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [df2, hdf]) (by rw [m2]; exact himg)

/-- `sameRun` from `v1 + 1` (instruction 415, the entry test of `.Lndrun` on `ptn[v1]`). -/
theorem loop_run0 (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (w1 : Int)
    (hw1 : NautyVerified.Word.InInt w1) (R : Nat)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr11 : r0.r11.toBitVec = E.hits)
    (hr13 : r0.r13.toBitVec = (BitVec.ofInt 32 w1).setWidth 64)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hptn : ∀ i, NautyVerified.Word.InInt (S.ptn i))
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (hlast : S.ptn (E.P.n - 1) ≤ E.P.level)
    (c1 : S.ptn (R - 1) ≤ E.P.level → ∀ d : MachineData, (∃ a : UInt64, d.regs = { r0 with
        rax := a, rdx := .ofBitVec (BitVec.ofNat 64 R) }) → d.zmms = z → d.df = df → E.Img S d.dmem →
      At 403 d Q)
    (c2 : ¬ S.ptn (R - 1) ≤ E.P.level → ∀ d : MachineData, (∃ a : UInt64, d.regs = { r0 with
        rax := a, rdx := .ofBitVec (BitVec.ofNat 64 R) }) → d.zmms = z → d.df = df → E.Img S d.dmem →
      At 425 d Q)
    (v1 : Nat) (hv1 : v1 < E.P.n) (d : MachineData)
    (hR : sameRun E.P S.lab S.ptn S.hits w1 (E.P.n - v1) (v1 + 1) = R)
    (hrbp : r0.rbp.toBitVec = BitVec.ofNat 64 v1)
    (hd : ∃ a : UInt64, d.regs = { r0 with rax := a, rdx := .ofBitVec (BitVec.ofNat 64 (v1 + 1)) })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img S d.dmem) : At 415 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  obtain ⟨a, hd⟩ := hd
  have hp := h.load_ptn himg v1 hv1
  rw [← toNat_ofInt32] at hp
  refine At.seq (blk_ndrun0 d E.ptn v1 (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (S.ptn v1))
    (by rw [hd]; exact hr9) (by rw [hd]; exact hrbp) (by rw [hd]; exact hr15) hp) fun d1 r1 z1 m1 df1 => ?_
  rw [toInt32 (hptn _), toInt_ofInt32 _ hlv.1 hlv.2]
  by_cases hle : S.ptn v1 ≤ E.P.level
  · rw [if_pos hle]
    have hR' : R = v1 + 1 := by
      obtain ⟨f, hf⟩ : ∃ f, E.P.n - v1 = f + 1 := ⟨E.P.n - v1 - 1, by omega⟩
      rw [hf] at hR
      simp only [sameRun, Nat.add_sub_cancel] at hR
      rw [if_neg (fun hh => absurd hh.1 (by omega))] at hR
      omega
    subst hR'
    exact c1 (by rw [Nat.add_sub_cancel]; exact hle) d1 ⟨a, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf])
      (by rw [m1]; exact himg)
  · rw [if_neg hle]
    exact loop_run h S r0 z df Q w1 hw1 R hr8 hr9 hr11 hr13 hr15 hlab hptn hhits hlast c1 c2 (E.P.n - v1) (v1 + 1) d1
      (by omega) (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hle) hR ⟨a, by rw [r1, hd]⟩
      (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)

/-- `setRun` from `k` (instruction 507): `cst[lab[k]] = v2` for `k < v3`. -/
theorem loop_sr (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (v2 v3 : Nat)
    (hv2 : v2 ≤ E.P.n) (hv3 : v3 ≤ E.P.n)
    (hr8 : r0.r8.toBitVec = E.lab) (hr10 : r0.r10.toBitVec = E.cst)
    (hrdx : r0.rdx.toBitVec = BitVec.ofNat 64 v2) (hrsi : r0.rsi.toBitVec = BitVec.ofNat 64 v3)
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (R : Nat → Int)
    (cont : ∀ d : MachineData, (∃ a b : UInt64, d.regs = { r0 with rax := a, r14 := b }) → d.zmms = z →
      d.df = df → E.Img { S with cst := R } d.dmem → At 514 d Q) :
    ∀ f k (cst : Nat → Int) (d : MachineData), k + f = v3 → setRun S.lab v2 v3 f k cst = R →
      (∃ b : UInt64, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 k), r14 := b }) → d.zmms = z →
      d.df = df → E.Img { S with cst } d.dmem → At 507 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero =>
    intro k cst d hk hR ⟨b, hd⟩ hz hdf himg
    simp only [setRun] at hR
    subst hR
    refine At.seq (blk_ndsr d k v3 (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrsi))
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_pos (by omega)]
    exact cont d1 ⟨_, b, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ f ih =>
    intro k cst d hk hR ⟨b, hd⟩ hz hdf himg
    simp only [setRun, if_pos (show k < v3 by omega)] at hR
    refine At.seq (blk_ndsr d k v3 (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrsi))
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_neg (by omega)]
    obtain ⟨l0, l1⟩ := hlab k (by omega)
    generalize hx : (S.lab k).toNat = x at hR
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg k (by omega)
    rw [show S.lab k = (x : Int) by omega, nat_word x (by omega)] at hl
    have himg1 := h.store_cst himg x hxn (v2 : Int)
    rw [BitVec.ofInt_natCast] at himg1
    rw [← m1] at hl himg1
    refine At.seq (blk_ndsr1 d1 E.lab E.cst k x v2 (by omega) (by omega) (by omega) (by rw [r1, hd]; exact hr8)
      (by rw [r1, hd]; exact hr10) (by rw [r1, hd]) (by rw [r1, hd]; exact hrdx) hl
      (by rw [h.load_cst (s := { S with cst }) (by rw [m1]; exact himg) x hxn]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    exact ih (k + 1) _ d2 (by omega) hR ⟨_, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf])
      (by rw [m2]; exact himg1)


/-- The registers of the division's scan at `j`. -/
abbrev dsRegs (r0 : Reg64s) (a b c : UInt64) (j : Nat) (D : Div) : Reg64s :=
  { r0 with
    rax := a, rbx := b, rdi := c, rcx := .ofBitVec (BitVec.ofNat 64 j),
    rdx := .ofBitVec (BitVec.ofNat 64 D.v2), rsi := .ofBitVec (BitVec.ofNat 64 D.v3),
    r13 := .ofBitVec ((BitVec.ofInt 32 D.w1).setWidth 64), r14 := .ofBitVec ((BitVec.ofInt 32 D.w2).setWidth 64) }

/-- One step of the division's scan (`divStep`), instructions 431-479. -/
theorem step_ds (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (v1 : Nat)
    (hr8 : r0.r8.toBitVec = E.lab) (hr11 : r0.r11.toBitVec = E.hits)
    (hrbp : r0.rbp.toBitVec = BitVec.ofNat 64 v1) (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i))
    (j : Nat) (D : Div) (hj : j < E.P.n) (hD : Proofs.RefineSg.DivOK E.P.n v1 j D)
    (cont : ∀ d : MachineData, (∃ a b c, d.regs = dsRegs r0 a b c j (Proofs.RefineSg.divStep S.hits j D)) →
      d.zmms = z → d.df = df → E.Img { S with lab := (Proofs.RefineSg.divStep S.hits j D).lab } d.dmem →
      At 442 d Q)
    (d : MachineData) (hd : ∃ a b c, d.regs = dsRegs r0 a b c j D) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { S with lab := D.lab } d.dmem) : At 431 d Q := by
  have hn := h.n_lt
  obtain ⟨a, b, c, hd⟩ := hd
  obtain ⟨lab, v1', v2, v3, w1, w2⟩ := D
  obtain ⟨e1, v12, v23, v3j, ⟨hl1, hl2⟩, hw1, hw2⟩ := hD
  dsimp only at e1 v12 v23 v3j hl1 hl2 hw1 hw2 himg cont hd
  subst e1
  obtain ⟨l0, l1⟩ := hl1 j hj
  generalize hx : (lab j).toNat = x
  have hxn : x < E.P.n := by omega
  have hxe : lab j = (x : Int) := by omega
  have hl := h.load_lab himg j hj
  simp only [] at hl
  rw [hxe, nat_word x (by omega)] at hl
  have hw := h.load_hits himg x hxn
  rw [← toNat_ofInt32] at hw
  refine At.seq (blk_nds1 d E.lab E.hits j x (BitVec.ofInt 32 w1) (BitVec.ofInt 32 (S.hits x)) (by omega) (by omega)
    (by rw [hd]; exact hr8) (by rw [hd]; exact hr11) (by rw [hd]) (by rw [hd]) hl hw) fun d1 r1 z1 m1 df1 => ?_
  have hstep := fun (e : Prop) [Decidable e] => (rfl : Proofs.RefineSg.divStep S.hits j ⟨lab, v1', v2, v3, w1, w2⟩ =
    Proofs.RefineSg.divStep S.hits j ⟨lab, v1', v2, v3, w1, w2⟩)
  clear hstep
  unfold Proofs.RefineSg.divStep at cont
  dsimp only at cont
  rw [hxe, Int.toNat_natCast] at cont
  have q1 := ofInt32_inj _ _ (hhits x) hw1
  have q2 := ofInt32_inj _ _ (hhits x) hw2
  have hv1n : v1' < E.P.n := by omega
  have hv2n : v2 < E.P.n := by omega
  have hv3n : v3 < E.P.n := by omega
  by_cases c1 : S.hits x = w1
  · rw [if_pos (q1.mpr c1)]
    rw [if_pos c1] at cont
    have himg1 := h.store_lab himg j hj (lab v3)
    have hy3 := h.load_lab himg v3 hv3n
    rw [← toNat_ofInt32] at hy3
    have hy2 := h.load_lab himg1 v2 hv2n
    rw [← toNat_ofInt32] at hy2
    have himg2 := h.store_lab himg1 v3 hv3n (upd lab j (lab v3) v2)
    have himg3 := h.store_lab himg2 v2 hv2n (x : Int)
    rw [BitVec.ofInt_natCast] at himg3
    rw [← m1] at hy3 hy2 himg3
    refine At.seq (blk_nd57 d1 E.lab j x v2 v3 (BitVec.ofInt 32 (lab v3)) (BitVec.ofInt 32 (upd lab j (lab v3) v2))
      (by omega) (by omega) (by omega) (by omega) (by rw [r1, hd]; exact hr8) (by rw [r1, hd]) (by rw [r1, hd])
      (by rw [r1, hd]) (by rw [r1]) hy3 (by rw [m1, h.load_lab himg j hj]; rfl) hy2
      (by rw [m1, h.load_lab himg1 v3 hv3n]; rfl) (by rw [m1, h.load_lab himg2 v2 hv2n]; rfl))
      fun d2 r2 z2 m2 df2 => ?_
    refine cont d2 ⟨_, _, _, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) ?_
    rw [m2]; dsimp only; exact himg3
  rw [if_neg (fun e => c1 (q1.mp e))]
  rw [if_neg c1] at cont
  refine At.seq (blk_nds2 d1 (BitVec.ofInt 32 w2) (BitVec.ofInt 32 (S.hits x)) (by rw [r1]) (by rw [r1, hd]))
    fun d2 r2 z2 m2 df2 => ?_
  by_cases c2 : S.hits x = w2
  · rw [if_pos (q2.mpr c2)]
    rw [if_pos c2] at cont
    have himg1 := h.store_lab himg j hj (lab v3)
    have hy3 := h.load_lab himg v3 hv3n
    rw [← toNat_ofInt32] at hy3
    have himg2 := h.store_lab himg1 v3 hv3n (x : Int)
    rw [BitVec.ofInt_natCast] at himg2
    rw [← m1, ← m2] at hy3 himg2
    refine At.seq (blk_nd58 d2 E.lab j x v3 (BitVec.ofInt 32 (lab v3)) (by omega) (by omega) (by omega)
      (by rw [r2, r1, hd]; exact hr8) (by rw [r2, r1, hd]) (by rw [r2, r1, hd]) (by rw [r2, r1]) hy3
      (by rw [m2, m1, h.load_lab himg j hj]; rfl) (by rw [m2, m1, h.load_lab himg1 v3 hv3n]; rfl))
      fun d3 r3 z3 m3 df3 => ?_
    refine cont d3 ⟨_, _, _, by rw [r3, r2, r1, hd]⟩ (by rw [z3, z2, z1, hz]) (by rw [df3, df2, df1, hdf]) ?_
    rw [m3]; dsimp only; exact himg2
  rw [if_neg (fun e => c2 (q2.mp e))]
  rw [if_neg c2] at cont
  refine At.seq (blk_nds3 d2 (BitVec.ofInt 32 w1) (BitVec.ofInt 32 (S.hits x)) (by rw [r2, r1]) (by rw [r2, r1, hd]))
    fun d3 r3 z3 m3 df3 => ?_
  rw [toInt32 (hhits x), toInt32 hw1]
  by_cases c3 : S.hits x < w1
  · rw [if_pos c3]
    rw [if_pos c3] at cont
    have himg1 := h.store_lab himg j hj (lab v2)
    have hy2 := h.load_lab himg v2 hv2n
    rw [← toNat_ofInt32] at hy2
    have hy1 := h.load_lab himg1 v1' hv1n
    rw [← toNat_ofInt32] at hy1
    have himg2 := h.store_lab himg1 v2 hv2n (upd lab j (lab v2) v1')
    have himg3 := h.store_lab himg2 v1' hv1n (x : Int)
    rw [BitVec.ofInt_natCast] at himg3
    rw [← m1, ← m2, ← m3] at hy2 hy1 himg3
    refine At.seq (blk_nd59 d3 E.lab j x v1' v2 (BitVec.ofInt 32 (lab v2)) (BitVec.ofInt 32 (upd lab j (lab v2) v1'))
      (BitVec.ofInt 32 w1) (BitVec.ofInt 32 (S.hits x)) (by omega) (by omega) (by omega) (by omega)
      (by rw [r3, r2, r1, hd]; exact hr8) (by rw [r3, r2, r1, hd]) (by rw [r3, r2, r1, hd])
      (by rw [r3, r2, r1, hd]; exact hrbp) (by rw [r3, r2, r1]) (by rw [r3, r2, r1]) (by rw [r3, r2, r1, hd]) hy2
      (by rw [m3, m2, m1, h.load_lab himg j hj]; rfl) hy1
      (by rw [m3, m2, m1, h.load_lab himg1 v2 hv2n]; rfl) (by rw [m3, m2, m1, h.load_lab himg2 v1' hv1n]; rfl))
      fun d4 r4 z4 m4 df4 => ?_
    refine cont d4 ⟨_, _, _, by rw [r4, r3, r2, r1, hd]⟩ (by rw [z4, z3, z2, z1, hz])
      (by rw [df4, df3, df2, df1, hdf]) ?_
    rw [m4]; dsimp only; exact himg3
  rw [if_neg c3]
  rw [if_neg c3] at cont
  refine At.seq (blk_nds4 d3 (BitVec.ofInt 32 w2) (BitVec.ofInt 32 (S.hits x)) (by rw [r3, r2, r1])
    (by rw [r3, r2, r1, hd])) fun d4 r4 z4 m4 df4 => ?_
  rw [toInt32 (hhits x), toInt32 hw2]
  by_cases c4 : S.hits x < w2
  · rw [if_pos c4]
    rw [if_pos c4] at cont
    have himg1 := h.store_lab himg j hj (lab v2)
    have hy2 := h.load_lab himg v2 hv2n
    rw [← toNat_ofInt32] at hy2
    have himg2 := h.store_lab himg1 v2 hv2n (x : Int)
    rw [BitVec.ofInt_natCast] at himg2
    rw [← m1, ← m2, ← m3, ← m4] at hy2 himg2
    refine At.seq (blk_nd60 d4 E.lab j x v2 (BitVec.ofInt 32 (lab v2)) (BitVec.ofInt 32 (S.hits x)) (by omega)
      (by omega) (by omega) (by rw [r4, r3, r2, r1, hd]; exact hr8) (by rw [r4, r3, r2, r1, hd])
      (by rw [r4, r3, r2, r1, hd]) (by rw [r4, r3, r2, r1]) (by rw [r4, r3, r2, r1]) hy2
      (by rw [m4, m3, m2, m1, h.load_lab himg j hj]; rfl) (by rw [m4, m3, m2, m1, h.load_lab himg1 v2 hv2n]; rfl))
      fun d5 r5 z5 m5 df5 => ?_
    refine cont d5 ⟨_, _, _, by rw [r5, r4, r3, r2, r1, hd]⟩ (by rw [z5, z4, z3, z2, z1, hz])
      (by rw [df5, df4, df3, df2, df1, hdf]) ?_
    rw [m5]; dsimp only; exact himg2
  rw [if_neg c4]
  rw [if_neg c4] at cont
  exact cont d4 ⟨_, _, _, by rw [r4, r3, r2, r1, hd]⟩ (by rw [z4, z3, z2, z1, hz]) (by rw [df4, df3, df2, df1, hdf])
    (by rw [m4, m3, m2, m1]; exact himg)


/-- The division's scan, `divScan` from `j` (instruction 431) to its end (instruction 480). -/
theorem loop_ds (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (v1 : Nat)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr11 : r0.r11.toBitVec = E.hits)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hrbp : r0.rbp.toBitVec = BitVec.ofNat 64 v1) (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i))
    (hptn : ∀ i, NautyVerified.Word.InInt (S.ptn i)) (hlast : S.ptn (E.P.n - 1) ≤ E.P.level) (R : Div × Nat)
    (cont : ∀ d : MachineData, (∃ a b c, d.regs = dsRegs r0 a b c R.2 R.1) → d.zmms = z → d.df = df →
      E.Img { S with lab := R.1.lab } d.dmem → At 480 d Q) :
    ∀ f j (D : Div) (d : MachineData), j < E.P.n → E.P.n - j ≤ f → Proofs.RefineSg.DivOK E.P.n v1 j D →
      divScan E.P S.ptn S.hits f j D = R →
      (∃ a b c, d.regs = dsRegs r0 a b c j D) → d.zmms = z → d.df = df →
      E.Img { S with lab := D.lab } d.dmem → At 431 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  intro f
  induction f with
  | zero => intro j D d hj hf; omega
  | succ f ih =>
    intro j D d hj hf hD hR hd hz hdf himg
    rw [Proofs.RefineSg.divScan_succ] at hR
    have hD1 := Proofs.RefineSg.divStep_ok (by omega) hhits hD hj
    refine step_ds h S r0 z df Q v1 hr8 hr11 hrbp hhits j D hj hD ?_ d hd hz hdf himg
    rintro d1 ⟨a, b, c, hd1⟩ hz1 hdf1 himg1
    have hp := h.load_ptn himg1 j hj
    rw [← toNat_ofInt32] at hp
    refine At.seq (blk_ndnext d1 E.ptn j (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (S.ptn j)) (by omega)
      (by rw [hd1]; exact hr9) (by rw [hd1]) (by rw [hd1]; exact hr15) hp) fun d2 r2 z2 m2 df2 => ?_
    rw [toInt32 (hptn _), toInt_ofInt32 _ hlv.1 hlv.2]
    by_cases hgt : E.P.level < S.ptn j
    · rw [if_pos hgt]
      rw [if_pos hgt] at hR
      have hj1 : j + 1 < E.P.n := by
        rcases Nat.lt_or_ge (j + 1) E.P.n with e | e
        · exact e
        · rw [show j = E.P.n - 1 by omega] at hgt; omega
      exact ih (j + 1) _ d2 hj1 (by omega) hD1 hR ⟨a, b, c, by rw [r2, hd1]⟩ (by rw [z2, hz1])
        (by rw [df2, hdf1]) (by rw [m2]; exact himg1)
    · rw [if_neg hgt]
      rw [if_neg hgt] at hR
      subst hR
      exact cont d2 ⟨a, b, c, by rw [r2, hd1]⟩ (by rw [z2, hz1]) (by rw [df2, hdf1]) (by rw [m2]; exact himg1)


/-- `pushSmaller` after a nontrivial split (instruction 519), back to `.Lnd`. -/
theorem nsplit_tail {s4 t : St} {v1 v2 v3 i hc : Nat} {d : MachineData}
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s4.longcode)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s4.nactive))
    (himg : E.Img s4 d.dmem) (hv12 : v1 < v2) (hv23 : v2 < v3) (hv3 : v3 ≤ E.P.n)
    (ht : pushSmaller E.P v1 v2 v3 s4 = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 403 d' Q) : At 519 d Q := by
  have hn := h.n_lt
  unfold pushSmaller enqueue at ht
  split at ht
  case isFalse => cases ht
  rename_i hna
  simp only [Option.some.injEq] at ht
  subst ht
  generalize hX : (if v2 - v1 ≤ v3 - v2 ∧ !isElt s4.active v1 then v1 else v2) = X at cont
  refine At.seq (blk_nd470 d v1 v2 v3 (by omega) (by omega) (by omega) hrdx hrbp hrsi) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  rw [← m1] at himg
  have push : ∀ (x : Nat) (d2 : MachineData), x < E.P.n → X = x →
      Fn E hc d2.regs d2.zmms d2.df → d2.regs.r12 = d1.regs.r12 → d2.regs.rbx = d1.regs.rbx →
      d2.regs.rax.toBitVec = BitVec.ofNat 64 x → d2.zmms.zmm9 = d1.zmms.zmm9 →
      E.Img { s4 with active := addElt s4.active x } d2.dmem → At 543 d2 Q := by
    intro x d2 hx eX F2 e12 ebx hrax ez9 himg2
    rw [eX] at cont
    have himg3 := h.store_act himg2 s4.nactive hna (x : Int)
    rw [BitVec.ofInt_natCast] at himg3
    refine At.seq (blk_ndpush d2 E.A E.act s4.nactive x (by omega) (by omega)
      (by rw [ez9, z1, hz9]) F2.rdi hrax (h.l56 himg2)
      (by rw [h.load_act himg2 s4.nactive hna]; rfl)) fun d3 r3 z3 m3 df3 => ?_
    refine cont d3 ⟨by rw [r3, z3, df3]; exact F2, ?_, ?_, by rw [z3], ?_⟩
    · rw [r3]; simp only; rw [e12, r1]; exact h12
    · rw [r3]; simp only; rw [ebx, r1]; exact hrbx
    · rw [m3]; exact Ctx.img_congr rfl himg3
  have hm64 : ∀ c, c < E.P.n → c / 64 < E.P.m := by intro c hc; have := h.n_le; omega
  have v2path : X = v2 → ∀ d2 : MachineData, Fn E hc d2.regs d2.zmms d2.df → d2.regs.r12 = d1.regs.r12 →
      d2.regs.rbx = d1.regs.rbx → d2.regs.rdx.toBitVec = BitVec.ofNat 64 v2 → d2.zmms.zmm9 = d1.zmms.zmm9 →
      d2.dmem = d1.dmem → At 535 d2 Q := by
    intro eX d2 F2 e12 ebx hrdx2 ez9 em
    refine At.seq (blk_nd486 d2 v2 (by omega) hrdx2) fun d3 r3 z3 m3 df3 => ?_
    have lw := h.load_word himg (v2 / 64) (hm64 v2 (by omega))
    rw [← em, ← m3] at lw
    refine At.seq (blk_ndor2 d3 E.A E.active (s4.active (v2 / 64)) v2 (by omega) (by rw [r3]; exact F2.rdi)
      (by rw [r3]) (by rw [r3]) (by rw [r3]; exact hrdx2) (by rw [m3, em]; exact h.l16 himg) lw)
      fun d4 r4 z4 m4 df4 => ?_
    refine push v2 d4 (by omega) eX (by rw [r4, z4, df4, r3, z3, df3]; exact F2) (by rw [r4, r3, e12])
      (by rw [r4, r3, ebx]) (by rw [r4]) (by rw [z4, z3, ez9]) ?_
    rw [m4, m3, em]
    exact h.store_word himg (v2 / 64) (hm64 v2 (by omega)) _ _ rfl
  by_cases hlt : v3 - v2 < v2 - v1
  · rw [if_pos hlt]
    exact v2path (by rw [← hX, if_neg (by omega)]) d1 F1 rfl rfl (by rw [r1]; exact hrdx) rfl rfl
  · rw [if_neg hlt]
    refine At.seq (blk_nd476 d1 v1 (by omega) (by rw [r1]; exact hrbp)) fun d2 r2 z2 m2 df2 => ?_
    have lw := h.load_word himg (v1 / 64) (hm64 v1 (by omega))
    rw [← m2] at lw
    refine At.seq (blk_ndtest d2 E.A E.active (s4.active (v1 / 64)) v1 (by omega) (by rw [r2]; exact F1.rdi)
      (by rw [r2]) (by rw [r2]) (by rw [m2]; exact h.l16 himg) lw) fun d3 r3 z3 m3 df3 => ?_
    by_cases hw : (s4.active (v1 / 64) &&& bit v1) = 0#64
    · rw [if_pos hw]
      have eX : X = v1 := by
        rw [← hX, if_pos]
        refine ⟨by omega, ?_⟩
        simp [isElt, hw]
      rw [← m3] at lw
      refine At.seq (blk_nd483 d3 E.active (s4.active (v1 / 64)) v1 (by omega) (by rw [r3]) (by rw [r3])
        (by rw [r3, r2]) (by rw [r3, r2, r1]; exact hrbp) lw) fun d4 r4 z4 m4 df4 => ?_
      refine push v1 d4 (by omega) eX (by rw [r4, z4, df4, r3, z3, df3, r2, z2, df2]; exact F1)
        (by rw [r4, r3, r2]) (by rw [r4, r3, r2]) (by rw [r4]) (by rw [z4, z3, z2]) ?_
      rw [m4, m3, m2]
      exact h.store_word himg (v1 / 64) (hm64 v1 (by omega)) _ _ rfl
    · rw [if_neg hw]
      exact v2path (by rw [← hX, if_neg]; simp [isElt, hw]) d3 (by rw [r3, z3, df3, r2, z2, df2]; exact F1)
        (by rw [r3, r2]) (by rw [r3, r2]) (by rw [r3, r2, r1]; exact hrdx) (by rw [z3, z2]) (by rw [m3, m2])

end

end NautyVerified.Hybrid.SgAsm
