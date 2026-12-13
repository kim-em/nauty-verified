import SgNCell
import SgBlocksL

/-!
# `sortindirect`'s insertion sort on the extra fragments (instructions 532-549)

`loop_ish` is `insShift` (the inner loop `L75`), `loop_iss` is `insSort` (the outer loop `L76`),
both on `lab[x0..]` with the keys `hits[lab[.]]`. The helpers address `lab` relative to the
segment base `lab + 4 * x0` (in `r9`).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem ixa (B : BitVec 64) (a b : Nat) :
    B + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) = B + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

theorem i32_toInt {x : Int} (hx : NautyVerified.Word.InInt x) : (BitVec.ofInt 32 x).toInt = x := toInt32 hx

theorem some_isSome {α : Type} {o : Option α} {a : α} (h : o = some a) : o.isSome := by rw [h]; rfl

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `lab[x0 + k]` relative to the segment base, as a small natural. -/
theorem Ctx.Ok.ld_labN {s : St} {m : DataMem} (hm : E.Img s m) (x0 k : Nat) (hk : x0 + k < E.P.n) (v : Nat)
    (hv : s.lab (x0 + k) = v) (hv' : v < 2 ^ 31) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * x0) + BitVec.ofNat 64 (4 * k)) 4 =
      some ((BitVec.ofNat 32 v).toNat : Int) := by
  rw [ixa]; have := h.load_lab hm (x0 + k) hk; rw [hv, nat_word v hv'] at this; exact this

/-- `lab[x0 + k]` relative to the segment base, as a word. -/
theorem Ctx.Ok.ld_labW {s : St} {m : DataMem} (hm : E.Img s m) (x0 k : Nat) (hk : x0 + k < E.P.n) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * x0) + BitVec.ofNat 64 (4 * k)) 4 =
      some ((BitVec.ofInt 32 (s.lab (x0 + k))).toNat : Int) := by
  rw [ixa, toNat_ofInt32]; exact h.load_lab hm (x0 + k) hk

theorem Ctx.Ok.st_labx {s : St} {m : DataMem} (hm : E.Img s m) (x0 k : Nat) (hk : x0 + k < E.P.n) (x : Int) :
    E.Img { s with lab := upd s.lab (x0 + k) x }
      (Mem.storeInt m (E.lab + BitVec.ofNat 64 (4 * x0) + BitVec.ofNat 64 (4 * k)) 4 (BitVec.ofInt 32 x).toInt) := by
  rw [ixa]; exact h.store_lab hm (x0 + k) hk x

theorem Ctx.Ok.ld_hitsW {s : St} {m : DataMem} (hm : E.Img s m) (x : Nat) (hx : x < E.P.n) :
    Mem.loadInt m (E.hits + BitVec.ofNat 64 (4 * x)) 4 = some ((BitVec.ofInt 32 (s.hits x)).toNat : Int) := by
  rw [toNat_ofInt32]; exact h.load_hits hm x hx

/-- `insShift` from `j` (instruction 539) to its exit (instruction 546). -/
theorem loop_ish (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (x0 : Nat) (T : Int)
    (hT : NautyVerified.Word.InInt T)
    (hr9 : r0.r9.toBitVec = E.lab + BitVec.ofNat 64 (4 * x0)) (hr11 : r0.r11.toBitVec = E.hits)
    (hrbx : r0.rbx.toBitVec = (BitVec.ofInt 32 T).setWidth 64)
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (R : Nat × (Nat → Int))
    (cont : ∀ d : MachineData, (∃ a, d.regs = { r0 with rdx := .ofBitVec (BitVec.ofNat 64 R.1), rsi := a }) →
      d.zmms = z → d.df = df → E.Img { S with lab := R.2 } d.dmem → At 546 d Q) :
    ∀ f j (lab : Nat → Int) (d : MachineData), 1 ≤ j → j ≤ f → x0 + j < E.P.n →
      Proofs.RefineSg.LabOK E.P.n lab → insShift S.hits x0 T f j lab = R →
      (∃ a, d.regs = { r0 with rdx := .ofBitVec (BitVec.ofNat 64 j), rsi := a }) → d.zmms = z → d.df = df →
      E.Img { S with lab } d.dmem → At 539 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero => intro j lab d h1 h2; omega
  | succ f ih =>
    intro j lab d h1 h2 h3 hL hR ⟨a, hd⟩ hz hdf himg
    simp only [insShift] at hR
    obtain ⟨l0, l1⟩ := hL.1 (x0 + j - 1) (by omega)
    generalize hy : (lab (x0 + j - 1)).toNat = y at hR
    have hyn : y < E.P.n := by omega
    have hl := h.ld_labN himg x0 (j - 1) (by omega) y (by show lab _ = _; rw [show x0 + (j - 1) = x0 + j - 1 by omega]; omega) (by omega)
    have hw := h.ld_hitsW himg y hyn
    rw [← hr9] at hl
    refine At.seq (blk_is2 d _ _ j y (BitVec.ofInt 32 T) (BitVec.ofInt 32 (S.hits y)) h1 (by omega) (by omega)
      (by rw [hd]) (by rw [hd]; exact hr11) (by rw [hd]) (by rw [hd]; exact hrbx) hl hw) fun d1 r1 z1 m1 df1 => ?_
    rw [i32_toInt (hhits y), i32_toInt hT]
    by_cases hle : S.hits y ≤ T
    · rw [if_pos hle]
      rw [if_neg (by omega)] at hR
      subst hR
      exact cont d1 ⟨_, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
    rw [if_neg hle]
    rw [if_pos (by omega)] at hR
    have himg1 := h.st_labx himg x0 j h3 (y : Int)
    rw [BitVec.ofInt_natCast, ← hr9] at himg1
    rw [← m1] at himg1
    refine At.seq (blk_is3 d1 _ j y h1 (by omega) (by omega) (by rw [r1, hd]) (by rw [r1, hd]) (by rw [r1])
      (by rw [m1, hr9]; exact some_isSome (h.ld_labW himg x0 j h3))) fun d2 r2 z2 m2 df2 => ?_
    have hL1 : Proofs.RefineSg.LabOK E.P.n (upd lab (x0 + j) (y : Int)) :=
      hL.upd hn (x0 + j) (by omega) (by omega)
    have e1 : upd lab (x0 + j) (lab (x0 + j - 1)) = upd lab (x0 + j) (y : Int) := by rw [← hy]; congr 1; omega
    rw [e1] at hR
    by_cases h0 : j - 1 = 0
    · rw [if_pos h0]
      rw [if_pos h0] at hR
      subst hR
      refine cont d2 ⟨_, by rw [r2, r1, hd, h0]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) ?_
      rw [m2]; exact himg1
    · rw [if_neg h0]
      rw [if_neg h0] at hR
      exact ih (j - 1) _ d2 (by omega) (by omega) (by omega) hL1 hR ⟨_, by rw [r2, r1, hd]⟩
        (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) (by rw [m2]; exact himg1)

/-- `insSort` from `i` (instruction 533) back to the pop (instruction 523). -/
theorem loop_iss (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (x0 nn : Nat)
    (hs : x0 + nn ≤ E.P.n)
    (hr9 : r0.r9.toBitVec = E.lab + BitVec.ofNat 64 (4 * x0)) (hr11 : r0.r11.toBitVec = E.hits)
    (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 nn)
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (R : Nat → Int)
    (cont : ∀ d : MachineData, (∃ a b c e g, d.regs = { r0 with rcx := g, rax := a, rbx := b, rdx := c, rsi := e }) →
      d.zmms = z → d.df = df → E.Img { S with lab := R } d.dmem → At 523 d Q) :
    ∀ f i (lab : Nat → Int) (d : MachineData), 1 ≤ i → i ≤ nn → nn ≤ f + i →
      Proofs.RefineSg.LabOK E.P.n lab → insSort S.hits x0 nn f i lab = R →
      (∃ a b c e, d.regs = { r0 with rcx := .ofBitVec (BitVec.ofNat 64 i), rax := a, rbx := b, rdx := c, rsi := e }) →
      d.zmms = z → d.df = df → E.Img { S with lab } d.dmem → At 533 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero =>
    intro i lab d h1 h1' h2 hL hR ⟨a, b, c, e, hd⟩ hz hdf himg
    simp only [insSort] at hR
    subst hR
    refine At.seq (blk_isc d i nn (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hr12)) fun d1 r1 z1 m1 df1 => ?_
    rw [if_pos (by omega)]
    exact cont d1 ⟨a, b, c, e, _, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ f ih =>
    intro i lab d h1 h1' h2 hL hR ⟨a, b, c, e, hd⟩ hz hdf himg
    simp only [insSort] at hR
    refine At.seq (blk_isc d i nn (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hr12)) fun d1 r1 z1 m1 df1 => ?_
    by_cases hi : nn ≤ i
    · rw [if_pos hi]
      rw [if_neg (by omega)] at hR
      subst hR
      exact cont d1 ⟨a, b, c, e, _, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
    rw [if_neg hi]
    rw [if_pos (by omega)] at hR
    obtain ⟨l0, l1⟩ := hL.1 (x0 + i) (by omega)
    generalize htx : (lab (x0 + i)).toNat = tx
    have htxn : tx < E.P.n := by omega
    have hte : lab (x0 + i) = (tx : Int) := by omega
    rw [hte, Int.toNat_natCast] at hR
    have hl := h.ld_labN himg x0 i (by omega) tx hte (by omega)
    have hw := h.ld_hitsW himg tx htxn
    rw [← hr9, ← m1] at hl
    rw [← m1] at hw
    refine At.seq (blk_is1 d1 _ _ i tx (BitVec.ofInt 32 (S.hits tx)) (by omega) (by omega) (by rw [r1, hd])
      (by rw [r1, hd]; exact hr11) (by rw [r1, hd]) hl hw) fun d2 r2 z2 m2 df2 => ?_
    generalize hr : insShift S.hits x0 (S.hits tx) i i lab = r at hR
    have hok := Proofs.RefineSg.insShift_ok hn S.hits x0 (S.hits tx) i i lab hL (by omega)
    rw [hr] at hok
    let r0' : Reg64s :=
      { r0 with rcx := .ofBitVec (BitVec.ofNat 64 i), rax := .ofBitVec (BitVec.ofNat 64 tx),
                rbx := .ofBitVec ((BitVec.ofInt 32 (S.hits tx)).setWidth 64), rdx := c, rsi := e }
    refine loop_ish h S r0' z df Q x0 (S.hits tx) (hhits tx) hr9 hr11 rfl hhits r ?_ i i lab d2 h1 (Nat.le_refl _) (by omega) hL hr
      ⟨e, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) (by rw [m2, m1]; exact himg)
    rintro d3 ⟨a3, hd3⟩ hz3 hdf3 himg3
    have himg4 := h.st_labx himg3 x0 r.1 (by omega) (tx : Int)
    rw [BitVec.ofInt_natCast, ← hr9] at himg4
    refine At.seq (blk_is4 d3 _ i r.1 tx (by omega) (by omega) (by omega) (by rw [hd3]) (by rw [hd3])
      (by rw [hd3]) (by rw [hd3]) (by rw [hr9]; exact some_isSome (h.ld_labW himg3 x0 r.1 (by omega))))
      fun d4 r4 z4 m4 df4 => ?_
    exact ih (i + 1) _ d4 (by omega) (by omega) (by omega) (hok.1.upd hn _ (by omega) (by omega)) hR
      ⟨_, _, _, _, by rw [r4, hd3]⟩ (by rw [z4, hz3]) (by rw [df4, hdf3]) (by rw [m4]; exact himg4)

end

end NautyVerified.Hybrid.SgAsm
