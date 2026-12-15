import SgSort
import SgBmHits
import SgBmPure
import SgBmBlocks
import SgBmBlocks2
import SgBmBits

/-!
# `part_bm`: the bitmap sort `.Lbm` (979) meets `BmPart`

The asm finds the minimum `a` and maximum `c` of `hcl[0..hc-1]`; when the words
`a / 64 .. c / 64` number more than 64 it goes to the shellsort (`.Lshell`, 207) with nothing
changed but scratch registers. Otherwise it sets bit `x - base` (`base = 64 (a / 64)`) of the
bitmap for each value `x`, then reads the words in order, zeroing each nonzero one and writing
its set bits (lowest first, by `tzcnt`) back into `hcl`. `SgBmPure.bmSort_eq` says that this
writes `shellsort hcl hc` and leaves the bitmap zero.

`tzcnt` is only reached with a nonzero word (the bit loop runs while the word is nonzero, and
it is entered only after `je` has skipped zero words), and the flags it leaves undefined are
universally quantified and never read (`blk_bb`).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg
open NautyVerified.Hybrid.SgBm

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem ld_nat (v : Int) (h0 : 0 ≤ v) (h1 : v < 2 ^ 31) :
    v % 2 ^ 32 = ((BitVec.ofNat 32 v.toNat).toNat : Int) := by
  rw [BitVec.toNat_ofNat]; omega

/-- `Srt` again after scratch-register changes and a new `hcl`. -/
theorem Srt.scratch {E : Ctx} {triv : Bool} {s : St} {hc : Nat} {d d' : MachineData} (hS : Srt E triv s hc d)
    (y : Nat → Int) (hr : ∃ a b c dd si r : UInt64, d'.regs = { d.regs with
        rax := a, rbx := b, rcx := c, rdx := dd, rsi := si, r13 := r })
    (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) (himg : E.Img { s with hcl := y } d'.dmem) :
    Srt E triv { s with hcl := y } hc d' := by
  obtain ⟨a, b, c, dd, si, r, hd'⟩ := hr
  exact {
    rdi := by rw [hd']; exact hS.rdi
    rsp := by rw [hd']; exact hS.rsp
    z := by rw [hz]; exact hS.z
    df := by rw [hdf]; exact hS.df
    r8 := by rw [hd']; exact hS.r8
    r9 := by rw [hd']; exact hS.r9
    r10 := by rw [hd']; exact hS.r10
    r11 := by rw [hd']; exact hS.r11
    r12 := by rw [hd']; exact hS.r12
    r15 := by rw [hd']; exact hS.r15
    rbp := by rw [hd']; exact hS.rbp
    r14 := by rw [hd']; exact hS.r14
    z8 := by rw [hz]; exact hS.z8
    z9 := by rw [hz]; exact hS.z9
    img := himg }

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok) (s : St) (hc : Nat) (r0 : Reg64s) (z0 : RegZmms)
  (df0 : Bool) (Q : MachineState → Prop)
  (hhc : hc ≤ E.P.n) (hr12 : r0.r12.toBitVec = E.hcl) (hrbp : r0.rbp.toBitVec = BitVec.ofNat 64 hc)
  (hrdi : r0.rdi.toBitVec = E.A)

include h hhc hr12 hrbp

/-- `.Lbmm`: the minimum `a` and maximum `c` of `hcl[0..hc-1]`, from `i`. -/
theorem loop_bmm (hrng : ∀ k < hc, 0 ≤ s.hcl k ∧ s.hcl k < E.P.n) (m0 : DataMem) (hm0 : E.Img s m0)
    (cont : ∀ (a c : Nat) (d : MachineData), (∃ si : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 a), rcx := .ofBitVec (BitVec.ofNat 64 c),
        rdx := .ofBitVec (BitVec.ofNat 64 hc), rsi := si }) → d.zmms = z0 → d.dmem = m0 → d.df = df0 →
      (∀ t < hc, a ≤ (s.hcl t).toNat ∧ (s.hcl t).toNat ≤ c) → a ≤ c → a < E.P.n → c < E.P.n → At 992 d Q) :
    ∀ f i a c (d : MachineData), hc ≤ f + i → i < hc →
      (∃ si : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 a), rcx := .ofBitVec (BitVec.ofNat 64 c),
        rdx := .ofBitVec (BitVec.ofNat 64 i), rsi := si }) → d.zmms = z0 → d.dmem = m0 → d.df = df0 →
      (∀ t < i, a ≤ (s.hcl t).toNat ∧ (s.hcl t).toNat ≤ c) → a ≤ c → a < E.P.n → c < E.P.n → At 983 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero => intro i a c d hf hi; omega
  | succ f ih =>
    intro i a c d hf hi ⟨si, hd⟩ hz hm hdf hI hac ha hc'
    obtain ⟨w0, w1⟩ := hrng i hi
    have hv := h.load_hcl hm0 i (by omega)
    rw [ld_nat _ w0 (by omega)] at hv
    refine At.seq (blk_bmm d E.hcl a c i hc (s.hcl i).toNat (by omega) (by omega) (by omega) (by omega)
      (by omega) (by rw [hd]) (by rw [hd]) (by rw [hd]) (by rw [hd]; exact hrbp) (by rw [hd]; exact hr12)
      (by rw [hm]; exact hv)) fun d2 r2 z2 m2 df2 => ?_
    have hI' : ∀ t < i + 1, (if (s.hcl i).toNat < a then (s.hcl i).toNat else a) ≤ (s.hcl t).toNat ∧
        (s.hcl t).toNat ≤ (if c < (s.hcl i).toNat then (s.hcl i).toNat else c) := by
      intro t ht
      by_cases hti : t < i
      · have := hI t hti; constructor <;> split <;> omega
      · have : t = i := by omega
        subst this; constructor <;> split <;> omega
    have hac' : (if (s.hcl i).toNat < a then (s.hcl i).toNat else a) ≤
        (if c < (s.hcl i).toNat then (s.hcl i).toNat else c) := by split <;> split <;> omega
    have ha' : (if (s.hcl i).toNat < a then (s.hcl i).toNat else a) < E.P.n := by split <;> omega
    have hc'' : (if c < (s.hcl i).toNat then (s.hcl i).toNat else c) < E.P.n := by split <;> omega
    by_cases hlt : i + 1 < hc
    · rw [if_pos hlt]
      exact ih (i + 1) _ _ d2 (by omega) hlt ⟨_, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [m2, hm])
        (by rw [df2, hdf]) hI' hac' ha' hc''
    · rw [if_neg hlt]
      have he : i + 1 = hc := by omega
      rw [he] at r2 hI'
      exact cont _ _ d2 ⟨_, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [m2, hm]) (by rw [df2, hdf]) hI' hac' ha' hc''

include hrdi

/-- `.Lbset`: bit `x - base` of the bitmap for each `x` in `hcl[i..hc-1]`. -/
theorem loop_bset (base dd : Nat) (hbase : base < 2 ^ 31)
    (hrng : ∀ k < hc, 0 ≤ s.hcl k ∧ s.hcl k < E.P.n)
    (hin : ∀ k < hc, base ≤ (s.hcl k).toNat ∧ ((s.hcl k).toNat - base) / 64 < 64)
    (bmF : Nat → BitVec 64)
    (cont : ∀ d : MachineData, (∃ si b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 base), rcx := .ofBitVec (BitVec.ofNat 64 dd),
        rdx := .ofBitVec (BitVec.ofNat 64 hc), rsi := si, rbx := b, r13 := r }) → d.zmms = z0 → d.df = df0 →
      E.ImgB s bmF d.dmem → At 1010 d Q) :
    ∀ f i bm (d : MachineData), i + f = hc → i < hc → bmSet s.hcl base f i bm = bmF →
      (∃ si b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 base), rcx := .ofBitVec (BitVec.ofNat 64 dd),
        rdx := .ofBitVec (BitVec.ofNat 64 i), rsi := si, rbx := b, r13 := r }) → d.zmms = z0 → d.df = df0 →
      E.ImgB s bm d.dmem → At 999 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero => intro i bm d hf hi; omega
  | succ f ih =>
    intro i bm d hf hi hs ⟨si, b, r, hd⟩ hz hdf hm
    obtain ⟨w0, w1⟩ := hrng i hi
    obtain ⟨i0, i1⟩ := hin i hi
    have hv := h.load_hclB hm i (by omega)
    rw [ld_nat _ w0 (by omega)] at hv
    have hw := h.load_bm hm (((s.hcl i).toNat - base) / 64) i1
    refine At.seq (blk_bset d E.hcl E.A base i hc (s.hcl i).toNat (bm (((s.hcl i).toNat - base) / 64)) i0
      (by omega) (by omega) (by omega) i1 (by rw [hd]) (by rw [hd]) (by rw [hd]; exact hrbp)
      (by rw [hd]; exact hr12) (by rw [hd]; exact hrdi) hv hw) fun d2 r2 z2 m2 df2 => ?_
    have hm2 : E.ImgB s (orBit bm ((s.hcl i).toNat - base)) d2.dmem := by
      rw [m2]; exact h.store_bm hm _ i1 _
    simp only [bmSet] at hs
    by_cases hlt : i + 1 < hc
    · rw [if_pos hlt]
      exact ih (i + 1) _ d2 (by omega) hlt hs ⟨_, _, _, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [df2, hdf]) hm2
    · rw [if_neg hlt]
      have hf0 : f = 0 := by omega
      subst hf0
      simp only [bmSet] at hs
      subst hs
      have he : i + 1 = hc := by omega
      rw [he] at r2
      exact cont d2 ⟨_, _, _, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [df2, hdf]) hm2

/-- `.Lbb`: the set bits of `w`, lowest first, written to `hcl[o..]` as `c + tzcnt w`. -/
theorem loop_bb (c dd k : Nat) (bm : Nat → BitVec 64) (oF : Nat) (yF : Nat → Int)
    (cont : ∀ d : MachineData, (∃ b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 c), rcx := .ofBitVec (BitVec.ofNat 64 dd),
        rdx := .ofBitVec (BitVec.ofNat 64 k), rsi := .ofBitVec (BitVec.ofNat 64 oF), rbx := b, r13 := r }) →
      d.zmms = z0 → d.df = df0 → E.ImgB { s with hcl := yF } bm d.dmem → At 1025 d Q) :
    ∀ f (w : BitVec 64) o y (d : MachineData), (∀ j, w.getLsbD j → 64 - f ≤ j) → w ≠ 0 →
      bmBits c f w o y = (oF, yF) → o + (bitsOut c f w).length ≤ hc → (∀ v ∈ bitsOut c f w, v < E.P.n) →
      (∃ b : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 c), rcx := .ofBitVec (BitVec.ofNat 64 dd),
        rdx := .ofBitVec (BitVec.ofNat 64 k), rsi := .ofBitVec (BitVec.ofNat 64 o), rbx := b,
        r13 := .ofBitVec w }) → d.zmms = z0 → d.df = df0 → E.ImgB { s with hcl := y } bm d.dmem → At 1017 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero => intro w o y d hw h0; exact absurd (fuel_zero hw) h0
  | succ f ih =>
    intro w o y d hw h0 hs hL hV ⟨b, hd⟩ hz hdf hm
    simp only [bmBits, if_neg h0] at hs
    simp only [bitsOut, if_neg h0, List.length_cons, List.mem_cons] at hL hV
    have hv0 := hV _ (Or.inl rfl)
    have hld := h.load_hclB hm o (by omega)
    have himg := h.store_hclB hm o (by omega) ((c + w.ctz.toNat : Nat) : Int)
    refine At.seq (blk_bb d E.hcl w c o (by omega) (by omega) (by rw [hd]) (by rw [hd]) (by rw [hd]; exact hr12)
      (by rw [hd]) (by rw [hld]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hm2 : E.ImgB { s with hcl := upd y o ((c + w.ctz.toNat : Nat) : Int) } bm d2.dmem := by
      rw [m2]; exact himg
    by_cases hw0 : w &&& (w - 1) = 0
    · rw [if_pos hw0]
      rw [hw0] at hs r2
      have : bmBits c f 0 (o + 1) (upd y o ((c + w.ctz.toNat : Nat) : Int)) =
          (o + 1, upd y o ((c + w.ctz.toNat : Nat) : Int)) := by cases f <;> simp [bmBits]
      rw [this] at hs
      simp only [Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact cont d2 ⟨_, _, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [df2, hdf]) hm2
    · rw [if_neg hw0]
      exact ih _ _ _ d2 (clear_fuel h0 hw) hw0 hs (by omega) (fun v hv => hV v (Or.inr hv))
        ⟨_, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [df2, hdf]) hm2

/-- `.Lbw`: the words `k..K-1` of the bitmap, each nonzero one zeroed and its bits written. -/
theorem loop_bw (base dd : Nat) (hbase : base < 2 ^ 31) (hdd : dd < 64)
    (bmF : Nat → BitVec 64) (oF : Nat) (yF : Nat → Int)
    (cont : ∀ d : MachineData, (∃ a si b r : UInt64, d.regs = { r0 with
        rax := a, rcx := .ofBitVec (BitVec.ofNat 64 dd), rdx := .ofBitVec (BitVec.ofNat 64 (dd + 1)), rsi := si,
        rbx := b, r13 := r }) →
      d.zmms = z0 → d.df = df0 → E.ImgB { s with hcl := yF } bmF d.dmem → At 1030 d Q) :
    ∀ f k bm o y (d : MachineData), k + f = dd + 1 → k ≤ dd →
      bmWords base f k (bm, o, y) = (bmF, oF, yF) → o + (wordsOut base bm f k).length ≤ hc →
      (∀ v ∈ wordsOut base bm f k, v < E.P.n) →
      (∃ b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 (base + 64 * k)), rcx := .ofBitVec (BitVec.ofNat 64 dd),
        rdx := .ofBitVec (BitVec.ofNat 64 k), rsi := .ofBitVec (BitVec.ofNat 64 o), rbx := b, r13 := r }) →
      d.zmms = z0 → d.df = df0 → E.ImgB { s with hcl := y } bm d.dmem → At 1012 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero => intro k bm o y d hf hk; omega
  | succ f ih =>
    intro k bm o y d hf hk hs hL hV ⟨b, r, hd⟩ hz hdf hm
    simp only [wordsOut, List.length_append, List.mem_append] at hL hV
    have hw := h.load_bm hm k (by omega)
    -- the tail: `.Lbwn`, then the next word or the end
    have tail : ∀ (bm' : Nat → BitVec 64) (o' : Nat) (y' : Nat → Int) (d3 : MachineData),
        bmWords base f (k + 1) (bm', o', y') = (bmF, oF, yF) →
        o' + (wordsOut base bm' f (k + 1)).length ≤ hc → (∀ v ∈ wordsOut base bm' f (k + 1), v < E.P.n) →
        (∃ b r : UInt64, d3.regs = { r0 with
          rax := .ofBitVec (BitVec.ofNat 64 (base + 64 * k)), rcx := .ofBitVec (BitVec.ofNat 64 dd),
          rdx := .ofBitVec (BitVec.ofNat 64 k), rsi := .ofBitVec (BitVec.ofNat 64 o'), rbx := b, r13 := r }) →
        d3.zmms = z0 → d3.df = df0 → E.ImgB { s with hcl := y' } bm' d3.dmem → At 1025 d3 Q := by
      intro bm' o' y' d3 hs3 hL3 hV3 ⟨b3, r3, hd3⟩ hz3 hdf3 hm3
      refine At.seq (blk_bwn d3 (base + 64 * k) k dd (by omega) (by omega) (by omega) (by rw [hd3])
        (by rw [hd3]) (by rw [hd3])) fun d4 r4 z4 m4 df4 => ?_
      rw [show base + 64 * k + 64 = base + 64 * (k + 1) by omega] at r4
      by_cases hle : k + 1 ≤ dd
      · rw [if_pos hle]
        exact ih (k + 1) bm' o' y' d4 (by omega) hle hs3 hL3 hV3 ⟨_, _, by rw [r4, hd3]⟩ (by rw [z4, hz3])
          (by rw [df4, hdf3]) (by rw [m4]; exact hm3)
      · rw [if_neg hle]
        have hf0 : f = 0 := by omega
        subst hf0
        simp only [bmWords, Prod.mk.injEq] at hs3
        obtain ⟨rfl, rfl, rfl⟩ := hs3
        have hk' : k = dd := by omega
        subst hk'
        exact cont d4 ⟨_, _, _, _, by rw [r4, hd3]⟩ (by rw [z4, hz3]) (by rw [df4, hdf3])
          (by rw [m4]; exact hm3)
    refine At.seq (blk_bw d E.A k (bm k) (by omega) (by rw [hd]) (by rw [hd]; exact hrdi) hw)
      fun d2 r2 z2 m2 df2 => ?_
    by_cases h0 : bm k = 0
    · rw [if_pos h0]
      simp only [bmWords, if_pos h0] at hs
      rw [h0, bitsOut_zero] at hL hV
      exact tail bm o y d2 hs (by simpa using hL) (fun v hv => hV v (Or.inr hv)) ⟨_, _, by rw [r2, hd]⟩
        (by rw [z2, hz]) (by rw [df2, hdf]) (by rw [m2]; exact hm)
    · rw [if_neg h0]
      simp only [bmWords, if_neg h0] at hs
      refine At.seq (blk_bw0 d2 E.A k (by omega) (by rw [r2, hd]) (by rw [r2, hd]; exact hrdi)
        (by rw [m2, hw]; rfl)) fun d3 r3 z3 m3 df3 => ?_
      have hm3 : E.ImgB { s with hcl := y } (upd bm k 0) d3.dmem := by
        rw [m3, m2]; exact h.store_bm hm k (by omega) 0
      have hcg : wordsOut base (upd bm k 0) f (k + 1) = wordsOut base bm f (k + 1) :=
        wordsOut_congr base f (k + 1) _ _ fun j hj => by simp only [upd]; rw [if_neg (by omega)]
      have hbe := bmBits_eq (base + 64 * k) 64 (bm k) o y
      refine loop_bb h s hc r0 z0 df0 Q hhc hr12 hrbp hrdi (base + 64 * k) dd k (upd bm k 0)
        (bmBits (base + 64 * k) 64 (bm k) o y).1 (bmBits (base + 64 * k) 64 (bm k) o y).2 ?_ 64 (bm k) o y d3
        (all_ge _) h0 rfl (by omega) (fun v hv => hV v (Or.inl hv)) ⟨_, by rw [r3, r2, hd]⟩ (by rw [z3, z2, hz])
        (by rw [df3, df2, hdf]) hm3
      intro d4 ⟨b4, r4', hd4⟩ hz4 hdf4 hm4
      refine tail (upd bm k 0) _ _ d4 hs (by rw [hcg, hbe]; simp only; omega)
        (by rw [hcg]; exact fun v hv => hV v (Or.inr hv)) ⟨_, _, hd4⟩ hz4 hdf4 hm4

end

/-- The bitmap sort `.Lbm` (979) meets its contract `BmPart`. -/
theorem part_bm [Kraken.WellFormedLayout sg] : BmPart := by
  intro E h triv s hc d hhc h8 _hR hrng hdist hS Q shell sorted
  have hn := h.n_lt
  have hn0 : 0 < hc := by omega
  obtain ⟨x0, x1⟩ := hrng 0 hn0
  have hv0 := h.load_hcl hS.img 0 (by omega)
  rw [ld_nat _ x0 (by omega), show E.hcl + BitVec.ofNat 64 (4 * 0) = E.hcl by simp] at hv0
  refine At.seq (blk_b0 d E.hcl (s.hcl 0).toNat (by omega) hS.r12 hv0) fun d1 r1 z1 m1 df1 => ?_
  refine loop_bmm h s hc d.regs d.zmms d.df Q hhc hS.r12 hS.rbp hrng d.dmem hS.img ?_ hc 1 _ _ d1 (by omega)
    (by omega) ⟨_, by rw [r1]⟩ z1 m1 df1 (fun t ht => by obtain rfl : t = 0 := by omega
                                                         omega) (Nat.le_refl _) (by omega) (by omega)
  intro a c d2 ⟨si2, hd2⟩ hz2 hm2 hdf2 hI hac ha hc'
  refine At.seq (blk_brange d2 a c (by omega) (by omega) hac (by rw [hd2]) (by rw [hd2])) fun d3 r3 z3 m3 df3 => ?_
  by_cases hbig : 63 < c / 64 - a / 64
  · rw [if_pos hbig]
    have := hS.scratch s.hcl (d' := d3) ⟨_, _, _, _, _, _, by rw [r3, hd2]⟩ (by rw [z3, hz2]) (by rw [df3, hdf2])
      (by rw [m3, hm2]; exact hS.img)
    exact shell d3 this
  rw [if_neg hbig]
  have hlo : a / 64 < 2 ^ 25 := by omega
  refine At.seq (blk_bbase d3 (a / 64) hlo (by rw [r3])) fun d4 r4 z4 m4 df4 => ?_
  have hS0 : E.ImgB s (fun _ => 0) d4.dmem := by rw [m4, m3, hm2]; exact Ctx.imgB_of_img hS.img
  generalize hbase : 64 * (a / 64) = base at r4
  generalize hdd : c / 64 - a / 64 = dd at r3 r4 hbig
  have hin : ∀ k < hc, base ≤ (s.hcl k).toNat ∧ ((s.hcl k).toNat - base) / 64 < 64 := by
    intro k hk; have := hI k hk; constructor <;> omega
  have hz0 : ∀ k < dd + 1, (fun _ => (0 : BitVec 64)) k = 0 := fun _ _ => rfl
  have hr0 : ∀ i < hc, (base : Int) ≤ s.hcl i ∧ s.hcl i < base + 64 * (dd + 1) := by
    intro i hi; have := hI i hi; have := hrng i hi; constructor <;> omega
  have heq := bmSort_eq s.hcl hc base (dd + 1) (fun _ => 0) hz0 hr0 hdist
  unfold bmSort at heq
  obtain ⟨hperm, -⟩ := wordsOut_perm s.hcl hc base (dd + 1) (fun _ => 0) hz0 hr0 hdist
  refine loop_bset h s hc d.regs d.zmms d.df Q hhc hS.r12 hS.rbp hS.rdi base dd (by omega) hrng hin
    (bmSet s.hcl base hc 0 fun _ => 0) ?_ hc 0 _ d4 (by omega) hn0 rfl ⟨_, _, _, by rw [r4, r3, hd2]⟩
    (by rw [z4, z3, hz2]) (by rw [df4, df3, hdf2]) hS0
  intro d5 ⟨si5, b5, r5', hd5⟩ hz5 hdf5 hm5
  refine At.seq (blk_bz d5) fun d6 r6 z6 m6 df6 => ?_
  have hL : 0 + (wordsOut base (bmSet s.hcl base hc 0 fun _ => 0) (dd + 1) 0).length ≤ hc := by
    rw [hperm.length_eq, length_vals]; omega
  have hV : ∀ v ∈ wordsOut base (bmSet s.hcl base hc 0 fun _ => 0) (dd + 1) 0, v < E.P.n := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_vals.mp (hperm.mem_iff.mp hv)
    exact (hrng i hi).2
  refine loop_bw h s hc d.regs d.zmms d.df Q hhc hS.r12 hS.rbp hS.rdi base dd (by omega) (by omega) (fun _ => 0) hc
    (shellsort s.hcl hc) ?_ (dd + 1) 0 _ 0 s.hcl d6 (by omega) (by omega) heq hL hV
    ⟨_, _, by rw [r6, hd5]; rfl⟩ (by rw [z6, hz5]) (by rw [df6, hdf5]) (by rw [m6]; exact hm5)
  intro d7 ⟨a7, si7, b7, r7, hd7⟩ hz7 hdf7 hm7
  refine At.seq (blk_bend d7) fun d8 r8 z8 m8 df8 => ?_
  exact sorted d8 (hS.scratch _ ⟨_, _, _, _, _, _, by rw [r8, hd7]⟩ (by rw [z8, hz7]) (by rw [df8, hdf7])
    (by rw [m8]; exact Ctx.imgB_zero.mp hm7))

end NautyVerified.Hybrid.SgAsm
