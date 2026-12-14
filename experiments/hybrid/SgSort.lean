import SgHitsN
import SgBlocksF

/-!
# `part_sort`: the sort of `hcl[0..hitcells-1]` (Knuth's shellsort, or the bitmap sort `BmPart`)
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-- Knuth's gaps `1, 4, 13, 40, ...`. -/
def knuth : Nat → Nat
  | 0 => 0
  | m + 1 => 3 * knuth m + 1

theorem knuth_pos : ∀ m, 1 ≤ m → 1 ≤ knuth m
  | m + 1, _ => by simp only [knuth]; omega

theorem shellsort_small (x : Nat → Int) (len : Nat) (h : len ≤ 1) : shellsort x len = x := by
  rcases (by omega : len = 0 ∨ len = 1) with rfl | rfl <;> rfl

theorem shellShift_lt (h' : Nat) (v : Int) (f j : Nat) (x : Nat → Int) (hj : j < h') :
    shellShift h' v f j x = (j, x) := by
  cases f <;> simp only [shellShift]; rw [if_neg (by omega)]

theorem shellPass_ge (h' len f i : Nat) (x : Nat → Int) (hi : len ≤ i) : shellPass h' len f i x = x := by
  cases f <;> simp only [shellPass]; rw [if_neg (by omega)]

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

variable (S0 : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (len : Nat)
  (hlen : len ≤ E.P.n) (hr12 : r0.r12.toBitVec = E.hcl) (hrbp : r0.rbp.toBitVec = BitVec.ofNat 64 len)

include hlen hr12 hrbp

/-- `.Lsj`: `for (; j >= h && x[j-h] > v; j -= h) x[j] = x[j-h];`, entered with `j >= h` and `rbx = j - h`. -/
theorem loop_sj (h' : Nat) (hh : 1 ≤ h') (hh' : h' < 2 ^ 31) (v : Int) (hv : I32 v) (i : Nat) (hi : i < len) (jf : Nat)
    (xf : Nat → Int)
    (cont : ∀ d : MachineData, (∃ b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 h'), rcx := .ofBitVec (BitVec.ofNat 64 i),
        rdx := .ofBitVec (BitVec.ofNat 64 jf), rsi := .ofBitVec ((BitVec.ofInt 32 v).setWidth 64), rbx := b,
        r13 := r }) → d.zmms = z → d.df = df → E.Img { S0 with hcl := xf } d.dmem → (∀ k < E.P.n, I32 (xf k)) →
      jf ≤ i → At 232 d Q) :
    ∀ f j (x : Nat → Int) (d : MachineData), shellShift h' v f j x = (jf, xf) → h' ≤ j → j ≤ i → j / h' + 1 ≤ f →
      (∀ k < E.P.n, I32 (x k)) →
      (∃ r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 h'), rcx := .ofBitVec (BitVec.ofNat 64 i),
        rdx := .ofBitVec (BitVec.ofNat 64 j), rsi := .ofBitVec ((BitVec.ofInt 32 v).setWidth 64),
        rbx := .ofBitVec (BitVec.ofNat 64 (j - h')), r13 := r }) →
      d.zmms = z → d.df = df → E.Img { S0 with hcl := x } d.dmem → At 224 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero => intro j x d _ _ _ hf; exact absurd hf (Nat.not_succ_le_zero _)
  | succ f ih =>
    intro j x d hs hhj hji hf hx ⟨r, hd⟩ hz hdf himg
    simp only [shellShift] at hs
    have hw := h.load_hcl himg (j - h') (by omega)
    rw [← toNat_ofInt32] at hw
    obtain ⟨w0, w1⟩ := hx (j - h') (by omega)
    refine At.seq (blk_sj d E.hcl (j - h') (BitVec.ofInt 32 v) (BitVec.ofInt 32 (x (j - h'))) (by omega)
      (by rw [hd]) (by rw [hd]; exact hr12) (by rw [hd]) hw) fun d2 r2 z2 m2 df2 => ?_
    rw [toInt_ofInt32 _ w0 w1, toInt_ofInt32 _ hv.1 hv.2]
    by_cases hle : x (j - h') ≤ v
    · rw [if_pos hle]
      rw [if_neg (by omega)] at hs
      simp only [Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact cont d2 ⟨_, _, by rw [r2, hd]⟩ (by rw [z2, hz]) (by rw [df2, hdf]) (by rw [m2]; exact himg) hx hji
    · rw [if_neg hle]
      rw [if_pos ⟨by omega, by omega⟩] at hs
      have hl := h.load_hcl himg j (by omega)
      have himg3 := h.store_hcl himg j (by omega) (x (j - h'))
      have hx3 : ∀ k < E.P.n, I32 (upd x j (x (j - h')) k) := by
        intro k hk
        simp only [upd]
        split
        · exact ⟨w0, w1⟩
        · exact hx k hk
      refine At.seq (blk_sjmove d2 E.hcl j (j - h') h' (BitVec.ofInt 32 (x (j - h'))) (by omega) (by omega) hh'
        (by rw [r2, hd]) (by rw [r2, hd]) (by rw [r2, hd]) (by rw [r2, hd]; exact hr12) (by rw [r2])
        (by rw [m2, hl]; rfl)) fun d3 r3 z3 m3 df3 => ?_
      by_cases hlt : j - h' < h'
      · rw [if_pos hlt]
        rw [shellShift_lt h' v f (j - h') _ hlt] at hs
        simp only [Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact cont d3 ⟨_, _, by rw [r3, r2, hd]⟩ (by rw [z3, z2, hz]) (by rw [df3, df2, hdf])
          (by rw [m3, m2]; exact himg3) hx3 (by omega)
      · rw [if_neg hlt]
        have hdiv : (j - h') / h' + 1 = j / h' := (Nat.div_eq_sub_div (by omega) (by omega)).symm
        rw [sub32 (j - h') h' (by omega) (by omega), setWidth_ofNat' (j - h' - h') (by omega)] at r3
        refine ih (j - h') _ d3 hs (by omega) (by omega) (by omega) hx3 ⟨_, by rw [r3, r2, hd]⟩
          (by rw [z3, z2, hz]) (by rw [df3, df2, hdf]) (by rw [m3, m2]; exact himg3)


/-- `.Lsi`: one pass `for (i = h; i < len; ++i) ...`, from `i`, entered with `h <= i < len`. -/
theorem loop_si (h' : Nat) (hh : 1 ≤ h') (hh' : h' < 2 ^ 31) (xf : Nat → Int)
    (cont : ∀ d : MachineData, (∃ c dd si b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 h'), rcx := c, rdx := dd, rsi := si, rbx := b, r13 := r }) →
      d.zmms = z → d.df = df → E.Img { S0 with hcl := xf } d.dmem → (∀ k < E.P.n, I32 (xf k)) → At 237 d Q) :
    ∀ f i (x : Nat → Int) (d : MachineData), shellPass h' len f i x = xf → len ≤ f + i → h' ≤ i → i < len →
      (∀ k < E.P.n, I32 (x k)) →
      (∃ dd si b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 h'), rcx := .ofBitVec (BitVec.ofNat 64 i), rdx := dd, rsi := si, rbx := b,
        r13 := r }) → d.zmms = z → d.df = df → E.Img { S0 with hcl := x } d.dmem → At 219 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero => intro i x d _ hf _ hil; omega
  | succ f ih =>
    intro i x d hs hf hhi hil hx ⟨dd, si, b, r, hd⟩ hz hdf himg
    have hi31 : i < 2 ^ 31 := by omega
    simp only [shellPass] at hs
    rw [if_pos hil] at hs
    have hv := h.load_hcl himg i (by omega)
    rw [← toNat_ofInt32] at hv
    obtain ⟨v0, v1⟩ := hx i (by omega)
    refine At.seq (blk_si d E.hcl i h' (BitVec.ofInt 32 (x i)) hhi hi31 (by rw [hd]) (by rw [hd])
      (by rw [hd]; exact hr12) hv) fun d2 r2 z2 m2 df2 => ?_
    generalize hr : shellShift h' (x i) (i / h' + 1) i x = rr at hs
    obtain ⟨jf, xf'⟩ := rr
    dsimp only at hs
    refine loop_sj h S0 r0 z df Q len hlen hr12 hrbp h' hh hh' (x i) ⟨v0, v1⟩ i hil jf xf' ?_
      (i / h' + 1) i x d2 hr hhi (Nat.le_refl _) (Nat.le_refl _) hx ⟨r, by rw [r2, hd]⟩ (by rw [z2, hz])
      (by rw [df2, hdf]) (by rw [m2]; exact himg)
    rintro d3 ⟨b3, r3', hd3⟩ hz3 hdf3 himg3 hx3 hji
    have hl := h.load_hcl himg3 jf (by omega)
    have himg4 := h.store_hcl himg3 jf (by omega) (x i)
    have hx4 : ∀ k < E.P.n, I32 (upd xf' jf (x i) k) := by
      intro k hk
      simp only [upd]
      split
      · exact ⟨v0, v1⟩
      · exact hx3 k hk
    refine At.seq (blk_sjend d3 E.hcl jf i len (BitVec.ofInt 32 (x i)) (by omega) (by omega) (by omega) (by rw [hd3])
      (by rw [hd3]) (by rw [hd3]; exact hrbp) (by rw [hd3]; exact hr12) (by rw [hd3]) (by rw [hl]; rfl))
      fun d4 r4 z4 m4 df4 => ?_
    by_cases hil' : i + 1 < len
    · rw [if_pos hil']
      exact ih (i + 1) _ d4 hs (by omega) (by omega) hil' hx4 ⟨_, _, _, _, by rw [r4, hd3]⟩ (by rw [z4, hz3])
        (by rw [df4, hdf3]) (by rw [m4]; exact himg4)
    · rw [if_neg hil']
      rw [shellPass_ge h' len f (i + 1) _ (by omega)] at hs
      subst hs
      exact cont d4 ⟨_, _, _, _, _, by rw [r4, hd3]⟩ (by rw [z4, hz3]) (by rw [df4, hdf3]) (by rw [m4]; exact himg4) hx4


/-- `.Lhpass`: the passes `for (; h > 0; h /= 3)`. -/
theorem loop_passes (xf : Nat → Int)
    (cont : ∀ d : MachineData, (∃ a c dd si b r : UInt64, d.regs = { r0 with
        rax := a, rcx := c, rdx := dd, rsi := si, rbx := b, r13 := r }) →
      d.zmms = z → d.df = df → E.Img { S0 with hcl := xf } d.dmem → At 245 d Q) :
    ∀ F m (x : Nat → Int) (d : MachineData), shellPasses len F (knuth m) x = xf → 1 ≤ m → knuth m < F →
      knuth m ≤ len → (∀ k < E.P.n, I32 (x k)) →
      (∃ c dd si b r : UInt64, d.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 (knuth m)), rcx := c, rdx := dd, rsi := si, rbx := b, r13 := r }) →
      d.zmms = z → d.df = df → E.Img { S0 with hcl := x } d.dmem → At 215 d Q := by
  have hn := h.n_lt
  intro F
  induction F with
  | zero => intro m _ _ _ _ hF; omega
  | succ F ih =>
    intro m x d hs hm hF hml hx ⟨c, dd, si, b, r, hd⟩ hz hdf himg
    have hk1 := knuth_pos m hm
    simp only [shellPasses] at hs
    rw [if_pos (by omega)] at hs
    generalize hp : shellPass (knuth m) len len (knuth m) x = xp at hs
    have after : ∀ d2 : MachineData, (∃ c dd si b r : UInt64, d2.regs = { r0 with
        rax := .ofBitVec (BitVec.ofNat 64 (knuth m)), rcx := c, rdx := dd, rsi := si, rbx := b, r13 := r }) →
        d2.zmms = z → d2.df = df → E.Img { S0 with hcl := xp } d2.dmem → (∀ k < E.P.n, I32 (xp k)) →
        At 237 d2 Q := by
      rintro d2 ⟨c2, dd2, si2, b2, r2', hd2⟩ hz2 hdf2 himg2 hx2
      refine At.seq (blk_hdown d2 (knuth m) (by omega) (by rw [hd2])) fun d3 r3 z3 m3 df3 => ?_
      obtain _ | m' := m
      · omega
      by_cases h1 : knuth (m' + 1) = 1
      · rw [if_pos h1]
        have hm0 : knuth m' = 0 := by simp only [knuth] at h1; omega
        rw [show knuth (m' + 1) / 3 = 0 by omega] at hs
        have : shellPasses len F 0 xp = xp := by cases F <;> simp [shellPasses]
        rw [this] at hs
        subst hs
        exact cont d3 ⟨_, _, _, _, _, _, by rw [r3, hd2]⟩ (by rw [z3, hz2]) (by rw [df3, hdf2])
          (by rw [m3]; exact himg2)
      · rw [if_neg h1]
        have hm' : 1 ≤ m' := by
          rcases m' with _ | m''
          · simp [knuth] at h1
          · omega
        have hk' := knuth_pos m' hm'
        have e1 : knuth (m' + 1) / 3 = knuth m' := by simp only [knuth]; omega
        have e2 : (knuth (m' + 1) - 1) / 3 = knuth m' := by simp only [knuth]; omega
        rw [e1] at hs
        refine blk_hdown2 d3 (knuth (m' + 1)) (by omega) (by omega) (by rw [r3, hd2]) Q
          fun d4 ⟨c4, hd4⟩ hz4 hm4 hdf4 => ?_
        rw [e2] at hd4
        have hlt : knuth m' < knuth (m' + 1) := by simp only [knuth]; omega
        exact ih m' xp d4 hs hm' (by omega) (by omega) hx2 ⟨c4, _, _, _, _, by rw [hd4, r3, hd2]⟩
          (by rw [hz4, z3, hz2]) (by rw [hdf4, df3, hdf2]) (by rw [hm4, m3]; exact himg2)
    refine At.seq (blk_hpass d (knuth m) len (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrbp))
      fun d1 r1 z1 m1 df1 => ?_
    by_cases hle : len ≤ knuth m
    · rw [if_pos hle]
      rw [shellPass_ge _ _ _ _ _ hle] at hp
      subst hp
      exact after d1 ⟨_, dd, si, b, r, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg) hx
    · rw [if_neg hle]
      exact loop_si h S0 r0 z df Q len hlen hr12 hrbp (knuth m) hk1 (by omega) xp after len (knuth m) x d1 hp
        (by omega) (Nat.le_refl _) (by omega) hx ⟨dd, si, b, r, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf])
        (by rw [m1]; exact himg)

/-- `.Lhup`: `h = 1; while (h < len / 3) h = 3 * h + 1;`. -/
theorem loop_hup (h0 : Nat)
    (cont : ∀ m0 (d : MachineData), knuth m0 = h0 → 1 ≤ m0 → h0 ≤ len →
      (∃ c : UInt64, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 h0), rcx := c }) →
      d.zmms = z → d.df = df → E.Img S0 d.dmem → At 215 d Q) :
    ∀ f m (d : MachineData), shellStart len f (knuth m) = h0 → 1 ≤ m → len / 3 < f + knuth m → knuth m ≤ len →
      (∃ c : UInt64, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 (knuth m)), rcx := c }) →
      d.zmms = z → d.df = df → E.Img S0 d.dmem → At 209 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero =>
    intro m d hs hm hf hml ⟨c, hd⟩ hz hdf himg
    simp only [shellStart] at hs
    refine At.seq (blk_hup d (knuth m) len (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrbp))
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_pos (by omega)]
    subst hs
    exact cont m d1 rfl hm hml ⟨_, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ f ih =>
    intro m d hs hm hf hml ⟨c, hd⟩ hz hdf himg
    have hk1 := knuth_pos m hm
    simp only [shellStart] at hs
    refine At.seq (blk_hup d (knuth m) len (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrbp))
      fun d1 r1 z1 m1 df1 => ?_
    by_cases hlt : len < 3 * knuth m + 3
    · rw [if_pos hlt]
      rw [if_neg (by omega)] at hs
      subst hs
      exact cont m d1 rfl hm hml ⟨_, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
    · rw [if_neg hlt]
      rw [if_pos (by omega)] at hs
      refine At.seq (blk_hup2 d1 (knuth m) (by omega) (by rw [r1, hd])) fun d2 r2 z2 m2 df2 => ?_
      exact ih (m + 1) d2 hs (by omega) (by simp only [knuth]; omega) (by simp only [knuth]; omega)
        ⟨_, by rw [r2, r1, hd]; rfl⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) (by rw [m2, m1]; exact himg)

end

/-- `.Lshell` to `.Lsorted`: Knuth's shellsort of `hcl[0..hc-1]`, for `2 ≤ hc`. -/
theorem part_shell [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok) {triv : Bool} {s : St} {hc : Nat}
    {d : MachineData} (hhc : hc ≤ E.P.n) (h2 : 2 ≤ hc)
    (hR : ∀ i < E.P.n, I32 (s.hcl i)) (hS : Srt E triv s hc d) (Q : MachineState → Prop)
    (cont : ∀ d', Srt E triv { s with hcl := shellsort s.hcl hc } hc d' → At 245 d' Q) :
    At 207 d Q := by
  have hn := h.n_lt
  have fin : ∀ d' : MachineData, (∃ a c dd si b r : UInt64, d'.regs = { d.regs with
        rax := a, rcx := c, rdx := dd, rsi := si, rbx := b, r13 := r }) →
      d'.zmms = d.zmms → d'.df = d.df → E.Img { s with hcl := shellsort s.hcl hc } d'.dmem → At 245 d' Q := by
    rintro d' ⟨a, c, dd, si, b, r, hd'⟩ hz' hdf' himg'
    exact cont d' {
      rdi := by rw [hd']; exact hS.rdi
      rsp := by rw [hd']; exact hS.rsp
      z := by rw [hz']; exact hS.z
      df := by rw [hdf']; exact hS.df
      r8 := by rw [hd']; exact hS.r8
      r9 := by rw [hd']; exact hS.r9
      r10 := by rw [hd']; exact hS.r10
      r11 := by rw [hd']; exact hS.r11
      r12 := by rw [hd']; exact hS.r12
      r15 := by rw [hd']; exact hS.r15
      rbp := by rw [hd']; exact hS.rbp
      r14 := by rw [hd']; exact hS.r14
      z8 := by rw [hz']; exact hS.z8
      z9 := by rw [hz']; exact hS.z9
      img := himg' }
  refine At.seq (blk_srt1 d) fun d2 r2 z2 m2 df2 => ?_
  have himg : E.Img { s with hcl := s.hcl } d2.dmem := by rw [m2]; exact hS.img
  refine loop_hup h { s with hcl := s.hcl } d.regs d.zmms d.df Q hc hhc hS.r12 hS.rbp (shellStart hc hc 1) ?_ hc 1 d2
    rfl (Nat.le_refl _) (by simp only [knuth]; omega) (by simp only [knuth]; omega) ⟨_, by rw [r2]; rfl⟩
    (by rw [z2]) (by rw [df2]) himg
  intro m0 d3 hm0 hm1 hml ⟨c3, hd3⟩ hz3 hdf3 himg3
  refine loop_passes h s d.regs d.zmms d.df Q hc hhc hS.r12 hS.rbp (shellsort s.hcl hc) fin (hc + 1) m0 s.hcl d3
    (by rw [hm0]; rfl) hm1 (by omega) (by omega) hR ⟨c3, _, _, _, _, by rw [hd3, hm0]⟩ hz3 hdf3 himg3

/-- `Srt` depends only on the registers, vectors, memory and direction flag. -/
theorem Srt.of_eq {E : Ctx} {triv : Bool} {s : St} {hc : Nat} {d d' : MachineData} (hS : Srt E triv s hc d)
    (hr : d'.regs = d.regs) (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    Srt E triv s hc d' where
  rdi := by rw [hr]; exact hS.rdi
  rsp := by rw [hr]; exact hS.rsp
  z := by rw [hz]; exact hS.z
  df := by rw [hdf]; exact hS.df
  r8 := by rw [hr]; exact hS.r8
  r9 := by rw [hr]; exact hS.r9
  r10 := by rw [hr]; exact hS.r10
  r11 := by rw [hr]; exact hS.r11
  r12 := by rw [hr]; exact hS.r12
  r15 := by rw [hr]; exact hS.r15
  rbp := by rw [hr]; exact hS.rbp
  r14 := by rw [hr]; exact hS.r14
  z8 := by rw [hz]; exact hS.z8
  z9 := by rw [hz]; exact hS.z9
  img := by rw [hm]; exact hS.img

/-- The contract of the bitmap sort `.Lbm` (933), for 8 or more hit cells with distinct values in
    `[0, n)`: it either goes to the shellsort at `.Lshell` (207) in a state with the same `Srt`
    (its window is over 64 words), or reaches `.Lsorted` (245) with `hcl[0..hc-1]` in the order
    the shellsort gives. It is proved as `part_bm` (`SgBm*`). -/
def BmPart [Kraken.WellFormedLayout sg] : Prop :=
  ∀ (E : Ctx), E.Ok → ∀ (triv : Bool) (s : St) (hc : Nat) (d : MachineData), hc ≤ E.P.n → 8 ≤ hc →
    (∀ i < E.P.n, I32 (s.hcl i)) → (∀ k < hc, 0 ≤ s.hcl k ∧ s.hcl k < E.P.n) →
    (∀ a b, a < b → b < hc → s.hcl a ≠ s.hcl b) → Srt E triv s hc d → ∀ Q : MachineState → Prop,
    (∀ d', Srt E triv s hc d' → At 207 d' Q) →
    (∀ d', Srt E triv { s with hcl := shellsort s.hcl hc } hc d' → At 245 d' Q) → At 933 d Q

/-- `.Lsort` to `.Lsorted`: `hcl[0..hc-1]` sorted, by the bitmap sort for 8 or more hit cells
    (`BmPart`), else by the shellsort. -/
theorem part_sort [Kraken.WellFormedLayout sg] (hbm : BmPart) {E : Ctx} (h : E.Ok) {triv : Bool} {s : St}
    {hc : Nat} {d : MachineData} (hhc : hc ≤ E.P.n)
    (hR : ∀ i < E.P.n, I32 (s.hcl i)) (hrng : ∀ k < hc, 0 ≤ s.hcl k ∧ s.hcl k < E.P.n)
    (hdist : ∀ a b, a < b → b < hc → s.hcl a ≠ s.hcl b) (hS : Srt E triv s hc d) (Q : MachineState → Prop)
    (cont : ∀ d', Srt E triv { s with hcl := shellsort s.hcl hc } hc d' → At 245 d' Q) :
    At 202 d Q := by
  have hn := h.n_lt
  refine At.seq (blk_srt0 d hc (by omega) hS.rbp) fun d1 r1 z1 m1 df1 => ?_
  have hS1 : Srt E triv s hc d1 := hS.of_eq r1 z1 m1 df1
  by_cases hle : hc ≤ 1
  · rw [if_pos hle]
    have := cont d1
    rw [shellsort_small _ _ hle] at this
    exact this hS1
  rw [if_neg hle]
  refine At.seq (blk_srt8 d1 hc (by omega) hS1.rbp) fun d2 r2 z2 m2 df2 => ?_
  have hS2 : Srt E triv s hc d2 := hS1.of_eq r2 z2 m2 df2
  by_cases h8 : 8 ≤ hc
  · rw [if_pos h8]
    exact hbm E h triv s hc d2 hhc h8 hR hrng hdist hS2 Q
      (fun d' hS' => part_shell h hhc (by omega) hR hS' Q cont) cont
  · rw [if_neg h8]
    exact part_shell h hhc (by omega) hR hS2 Q cont

end NautyVerified.Hybrid.SgAsm
