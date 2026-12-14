import SgSortS

/-!
# The extra fragments' `CELLSTART`s and pushes (instructions 841-888): `fragRun`, `frags`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem fragRun_le (lab hits : Nat → Int) (jm1 l : Nat) (w3 : Int) :
    ∀ f k (cst : Nat → Int), k ≤ jm1 →
      k ≤ (fragRun lab hits jm1 l w3 f k cst).1 ∧ (fragRun lab hits jm1 l w3 f k cst).1 ≤ jm1 := by
  intro f
  induction f with
  | zero => intro k cst hk; simp only [fragRun]; omega
  | succ f ih =>
    intro k cst hk
    simp only [fragRun]
    split
    · rename_i hc
      have := ih (k + 1) (upd cst (lab (k + 1)).toNat l) (by omega)
      omega
    · simp only; omega

theorem mash_lt (l : Nat) (i : Int) : mash l i < 32768 := by unfold mash; omega

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.ld_labY {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (y : Nat)
    (hy : s.lab i = y) (hy' : y < 2 ^ 31) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 y).toNat : Int) := by
  have := h.load_lab hm i hi; rw [hy, nat_word y hy'] at this; exact this

/-- `fragRun` from `k` (instruction 863) to the fragment's end (instruction 872). -/
theorem loop_fr (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (jm1 l : Nat)
    (w3 : Int) (hw3 : NautyVerified.Word.InInt w3) (hj : jm1 < E.P.n) (hl : l < E.P.n)
    (hr8 : r0.r8.toBitVec = E.lab) (hr10 : r0.r10.toBitVec = E.cst) (hr11 : r0.r11.toBitVec = E.hits)
    (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 jm1) (hrdx : r0.rdx.toBitVec = (BitVec.ofInt 32 w3).setWidth 64)
    (hrsi : r0.rsi.toBitVec = BitVec.ofNat 64 l)
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i))
    (R : Nat × (Nat → Int))
    (cont : ∀ d : MachineData, (∃ c, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 R.1), rcx := c }) →
      d.zmms = z → d.df = df → E.Img { S with cst := R.2 } d.dmem → At 872 d Q) :
    ∀ f k (cst : Nat → Int) (d : MachineData), k ≤ jm1 → jm1 ≤ f + k →
      fragRun S.lab S.hits jm1 l w3 f k cst = R →
      (∃ c, d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 k), rcx := c }) → d.zmms = z → d.df = df →
      E.Img { S with cst } d.dmem → At 863 d Q := by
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

/-- The registers of the fragments loop: `k`, `longcode`, `bigsize`, `nactive`, `bigpos`. -/
abbrev fRegs (r0 : Reg64s) (k L bs na : Nat) (bp : Int) (c e g : UInt64) : Reg64s :=
  { r0 with
    rax := .ofBitVec (BitVec.ofNat 64 k), rbx := .ofBitVec (BitVec.ofNat 64 L),
    rbp := .ofBitVec (BitVec.ofNat 64 bs), r13 := .ofBitVec (BitVec.ofNat 64 na),
    r14 := .ofBitVec ((BitVec.ofInt 32 bp).setWidth 64), rcx := c, rdx := e, rsi := g }

/-- `frags` from `k` (instruction 841) to the exchange (instruction 889). -/
theorem loop_frags (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (jm1 : Nat)
    (hj : jm1 < E.P.n) (hA : r0.rdi.toBitVec = E.A) (hr8 : r0.r8.toBitVec = E.lab)
    (hr9 : r0.r9.toBitVec = E.ptn) (hr10 : r0.r10.toBitVec = E.cst) (hr11 : r0.r11.toBitVec = E.hits)
    (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 jm1)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64) (R : St × Nat × Int × Int)
    (cont : ∀ d : MachineData, (∃ c e g, d.regs = fRegs r0 R.2.1 R.1.longcode R.2.2.1.toNat R.1.nactive R.2.2.2 c e g) →
      d.zmms = z → d.df = df → E.Img R.1 d.dmem → (-1 ≤ R.2.2.2 ∧ R.2.2.2 < 2 ^ 31) →
      (0 ≤ R.2.2.2 → R.2.2.2 < R.1.nactive ∧ 0 ≤ R.1.act R.2.2.2.toNat ∧ R.1.act R.2.2.2.toNat < E.P.n) →
      R.1.nactive ≤ E.P.n → At 889 d Q) :
    ∀ f (s : St) (k : Nat) (bs bp : Int) (d : MachineData), (∀ i < E.P.n, 0 ≤ s.lab i ∧ s.lab i < E.P.n) →
      (∀ i, NautyVerified.Word.InInt (s.hits i)) → s.longcode < 32768 → s.nactive ≤ E.P.n →
      0 ≤ bs → bs < 2 ^ 31 → -1 ≤ bp → bp < 2 ^ 31 →
      (0 ≤ bp → bp < s.nactive ∧ 0 ≤ s.act bp.toNat ∧ s.act bp.toNat < E.P.n) → k ≤ jm1 → jm1 ≤ f + k →
      frags E.P jm1 f (s, k, bs, bp) = some R →
      (∃ c e g, d.regs = fRegs r0 k s.longcode bs.toNat s.nactive bp c e g) → d.zmms = z → d.df = df →
      E.Img s d.dmem → At 841 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  intro f
  induction f with
  | zero =>
    intro s k bs bp d hlab hhits hlc hna hb0 hb1 hp0 hp1 hpa hk hf hR ⟨c, e, g, hd⟩ hz hdf himg
    simp only [frags, Option.some.injEq] at hR
    subst hR
    refine At.seq (blk_g1 d k jm1 (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hr12))
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_pos (by omega)]
    exact cont d1 ⟨c, e, g, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
        ⟨hp0, hp1⟩ hpa hna
  | succ f ih =>
    intro s k bs bp d hlab hhits hlc hna hb0 hb1 hp0 hp1 hpa hk hf hR ⟨c, e, g, hd⟩ hz hdf himg
    simp only [frags] at hR
    refine At.seq (blk_g1 d k jm1 (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hr12))
      fun d1 r1 z1 m1 df1 => ?_
    by_cases hkj : jm1 ≤ k
    · rw [if_pos hkj]
      rw [if_neg (by omega), Option.some.injEq] at hR
      subst hR
      exact cont d1 ⟨c, e, g, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
        ⟨hp0, hp1⟩ hpa hna
    rw [if_neg hkj]
    rw [if_pos (by omega)] at hR
    by_cases hna' : E.P.n ≤ s.nactive
    · simp [enqueue, show ¬ s.nactive < E.P.n by omega] at hR
    replace hna' : s.nactive < E.P.n := by omega
    simp only [enqueue, if_pos hna'] at hR
    obtain ⟨l0, l1⟩ := hlab (k + 1) (by omega)
    have hFb := fragRun_le s.lab s.hits jm1 (k + 1) (s.hits (s.lab (k + 1)).toNat) (jm1 - (k + 1)) (k + 1)
      s.cst (by omega)
    generalize hFR : fragRun s.lab s.hits jm1 (k + 1) (s.hits (s.lab (k + 1)).toNat) (jm1 - (k + 1)) (k + 1)
      s.cst = FR at hR hFb
    obtain ⟨k', cst'⟩ := FR
    dsimp only at hR hFb
    rw [show (k' : Int) - ((k + 1 : Nat) : Int) + 1 = ((k' - (k + 1) + 1 : Nat) : Int) by omega,
      show ((s.nactive + 1 : Nat) : Int) - 1 = ((s.nactive : Nat) : Int) by omega] at hR
    generalize hy : (s.lab (k + 1)).toNat = y at hR hFR
    have hyn : y < E.P.n := by omega
    -- `ptn[k] = level; ++numcells`
    have himg1 := h.store_ptn himg k (by omega) E.P.level
    have himg2 := h.store_numcells himg1 (i32 (s.numcells + 1))
    rw [ofInt_i32_succ] at himg2
    refine At.seq (blk_g2 d1 E.A E.ptn (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 s.numcells) k (by omega)
      (by rw [r1, hd]; exact hA) (by rw [r1, hd]; exact hr9) (by rw [r1, hd]) (by rw [r1, hd]; exact hr15)
      (by rw [m1]; exact some_isSome (h.load_ptn himg k (by omega)))
      (by rw [m1]; have := h.l148 himg1; exact this)) fun d2 r2 z2 m2 df2 => ?_
    rw [← m1, ← m2] at himg2
    -- `active |= bit l`
    refine At.seq (blk_fb2 d2 (k + 1) (by omega) (by rw [r2])) fun d3 r3 z3 m3 df3 => ?_
    have hm64 : (k + 1) / 64 < E.P.m := by have := h.n_le; omega
    have lw := h.load_word himg2 ((k + 1) / 64) hm64
    rw [← m3] at lw
    refine At.seq (blk_g3 d3 E.A E.active _ (k + 1) (by omega) (by rw [r3, r2, r1, hd]; exact hA) (by rw [r3])
      (by rw [r3]) (by rw [m3]; exact h.l16 himg2) lw) fun d4 r4 z4 m4 df4 => ?_
    have himg3 : E.Img { s with ptn := upd s.ptn k E.P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1) } d4.dmem := by
      rw [m4, m3]; exact h.store_word himg2 ((k + 1) / 64) hm64 _ _ rfl
    -- `act[nactive++] = l`, `w3 = hits[lab[l]]`
    have himg4 := h.store_act himg3 s.nactive hna' ((k + 1 : Nat) : Int)
    rw [BitVec.ofInt_natCast] at himg4
    have hly := h.ld_labY himg4 (k + 1) (by omega) y (by show s.lab (k + 1) = _; omega) (by omega)
    have hw := h.ld_hitsW himg4 y hyn
    refine At.seq (blk_g4 d4 E.A E.act E.lab E.hits (k + 1) s.nactive y s.longcode (s.hits y) (by omega) (by omega)
      (by omega) (by omega) (by rw [r4, r3, r2, r1, hd]; exact hA) (by rw [r4, r3, r2, r1, hd]; exact hr8)
      (by rw [r4, r3, r2, r1, hd]; exact hr11) (by rw [r4, r3, r2]) (by rw [r4, r3, r2, r1, hd])
      (by rw [r4, r3, r2, r1, hd]) (h.l56 himg3) (some_isSome (h.load_act himg3 s.nactive hna')) hly hw)
      fun d5 r5 z5 m5 df5 => ?_
    -- the fragment's run
    refine loop_fr h { s with ptn := upd s.ptn k E.P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (s.hits y) }
      d5.regs d5.zmms d5.df Q jm1 (k + 1) (s.hits y) (hhits y) hj (by omega)
      (by rw [r5, r4, r3, r2, r1, hd]; exact hr8) (by rw [r5, r4, r3, r2, r1, hd]; exact hr10)
      (by rw [r5, r4, r3, r2, r1, hd]; exact hr11) (by rw [r5, r4, r3, r2, r1, hd]; exact hr12) (by rw [r5])
      (by rw [r5, r4, r3, r2]) hlab hhits (k', cst') (fun d6 hd6 z6 df6 m6 => ?_) (jm1 - (k + 1)) (k + 1) s.cst d5
      (by omega) (by omega) hFR ⟨d5.regs.rcx, by rw [r5]⟩ rfl rfl (by rw [m5]; exact Ctx.img_congr rfl himg4)
    obtain ⟨c6, hd6⟩ := hd6
    dsimp only at hd6 m6
    have hl6 := h.ld_labY m6 (k + 1) (by omega) y (by show s.lab (k + 1) = _; omega) (by omega)
    refine At.seq (blk_g5 d6 E.lab k' (k + 1) y (by omega) (by omega) (by omega)
      (by rw [hd6, r5, r4, r3, r2, r1, hd]; exact hr8) (by rw [hd6]) (by rw [hd6, r5, r4, r3, r2]) hl6)
      fun d7 r7 z7 m7 df7 => ?_
    have hcs : (Mem.loadInt d7.dmem (E.cst + BitVec.ofNat 64 (4 * y)) 4).isSome := by
      rw [m7]; exact some_isSome (h.load_cst m6 y hyn)
    have hR7 : ∀ d8 : MachineData, ∀ x : Nat,
        d8.dmem = Mem.storeInt d7.dmem (E.cst + BitVec.ofNat 64 (4 * y)) 4 (BitVec.ofNat 32 x).toInt →
        E.Img { s with ptn := upd s.ptn k E.P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (s.hits y), cst := upd cst' y (x : Int) } d8.dmem := by
      intro d8 x hm8
      have := h.store_cst m6 y hyn (x : Int)
      rw [BitVec.ofInt_natCast, ← m7, ← hm8] at this
      exact Ctx.img_congr rfl this
    have hmash := mash_lt s.longcode (s.hits y)
    by_cases hs1 : k' - (k + 1) + 1 = 1
    · rw [if_pos hs1]
      rw [if_pos (show ((k' - (k + 1) + 1 : Nat) : Int) = 1 by omega), if_neg (show ¬ (((k' - (k + 1) + 1 : Nat) : Int) ≠ 1 ∧ ((k' - (k + 1) + 1 : Nat) : Int) > bs) by omega)] at hR
      refine At.seq (blk_g6 d7 E.A E.cst y E.P.n (by omega) (by omega)
        (by rw [r7, hd6, r5, r4, r3, r2, r1, hd]; exact hA) (by rw [r7, hd6, r5, r4, r3, r2, r1, hd]; exact hr10)
        (by rw [r7]) (by rw [m7]; exact h.l132 m6) hcs) fun d8 r8 z8 m8 df8 => ?_
      refine ih { s with ptn := upd s.ptn k E.P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (s.hits y), cst := upd cst' y (E.P.n : Int) }
        k' bs bp d8 hlab hhits hmash ?_ hb0 hb1 hp0 hp1 ?_ (by omega) (by omega) hR
        ⟨.ofBitVec (BitVec.ofNat 64 E.P.n), .ofBitVec (BitVec.ofNat 64 y), .ofBitVec (BitVec.ofNat 64 (k + 1)),
          by rw [r8, r7, hd6, r5, r4, r3, r2, r1, hd]⟩
        (by rw [z8, z7, z6, z5, z4, z3, z2, z1, hz]) (by rw [df8, df7, df6, df5, df4, df3, df2, df1, hdf])
        (hR7 d8 E.P.n m8)
      · show s.nactive + 1 ≤ E.P.n; omega
      · intro h0; have := hpa h0; simp only [upd]; rw [if_neg (by omega)]; omega
    · rw [if_neg hs1]
      rw [if_neg (show ¬ (((k' - (k + 1) + 1 : Nat) : Int) = 1) by omega)] at hR
      refine At.seq (blk_g7 d7 E.cst y (k + 1) (k' - (k + 1) + 1) bs.toNat (by omega) (by omega) (by omega)
        (by omega) (by rw [r7, hd6, r5, r4, r3, r2, r1, hd]; exact hr10) (by rw [r7]) (by rw [r7, hd6, r5, r4, r3, r2])
        (by rw [r7]) (by rw [r7, hd6, r5, r4, r3, r2, r1, hd]) hcs) fun d8 r8 z8 m8 df8 => ?_
      have himg8 := hR7 d8 (k + 1) m8
      by_cases hbs : k' - (k + 1) + 1 ≤ bs.toNat
      · rw [if_pos hbs]
        rw [if_neg (show ¬ (((k' - (k + 1) + 1 : Nat) : Int) ≠ 1 ∧ ((k' - (k + 1) + 1 : Nat) : Int) > bs) by omega)] at hR
        refine ih { s with ptn := upd s.ptn k E.P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (s.hits y), cst := upd cst' y (k + 1 : Int) }
          k' bs bp d8 hlab hhits hmash ?_ hb0 hb1 hp0 hp1 ?_ (by omega) (by omega) hR
          ⟨.ofBitVec (BitVec.ofNat 64 (k' - (k + 1) + 1)), .ofBitVec (BitVec.ofNat 64 y),
            .ofBitVec (BitVec.ofNat 64 (k + 1)), by rw [r8, r7, hd6, r5, r4, r3, r2, r1, hd]⟩
          (by rw [z8, z7, z6, z5, z4, z3, z2, z1, hz]) (by rw [df8, df7, df6, df5, df4, df3, df2, df1, hdf]) himg8
        · show s.nactive + 1 ≤ E.P.n; omega
        · intro h0; have := hpa h0; simp only [upd]; rw [if_neg (by omega)]; omega
      · rw [if_neg hbs]
        rw [if_pos (show (((k' - (k + 1) + 1 : Nat) : Int) ≠ 1 ∧ ((k' - (k + 1) + 1 : Nat) : Int) > bs) by omega)] at hR
        refine At.seq (blk_g8 d8 (k' - (k + 1) + 1) (s.nactive + 1) (by omega) (by omega) (by omega)
          (by rw [r8, r7]) (by rw [r8, r7, hd6, r5])) fun d9 r9 z9 m9 df9 => ?_
        refine ih { s with ptn := upd s.ptn k E.P.level, numcells := i32 (s.numcells + 1), active := addElt s.active (k + 1), act := upd s.act s.nactive ((k + 1 : Nat) : Int), nactive := s.nactive + 1, longcode := mash s.longcode (s.hits y), cst := upd cst' y (k + 1 : Int) }
          k' _ _ d9 hlab hhits hmash ?_ (by omega) (by omega) (by omega) (by omega) ?_
          (by omega) (by omega) hR ⟨.ofBitVec (BitVec.ofNat 64 (k' - (k + 1) + 1)), .ofBitVec (BitVec.ofNat 64 y),
            .ofBitVec (BitVec.ofNat 64 (k + 1)), ?_⟩
          (by rw [z9, z8, z7, z6, z5, z4, z3, z2, z1, hz]) (by rw [df9, df8, df7, df6, df5, df4, df3, df2, df1, hdf])
          (by rw [m9]; exact himg8)
        · show s.nactive + 1 ≤ E.P.n; omega
        · intro h0; simp only [upd, Int.toNat_natCast, if_pos]; omega
        · rw [r9, r8, r7, hd6, r5, r4, r3, r2, r1, hd]
          simp only [fRegs, Int.toNat_natCast, swI _ (by omega : (0 : Int) ≤ ((s.nactive : Nat) : Int)) (by omega)]
          rfl
end

end NautyVerified.Hybrid.SgAsm
