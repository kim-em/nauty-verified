import SgFragT

/-!
# The extra fragments of a nontrivial split: `extra` (instructions 508-919)

`sortindirect` on the extra fragments, the push of the second fragment, the extra fragments'
`CELLSTART`s and pushes, and the exchange of the largest fragment with `v1` in `active`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem u64_eq {u : UInt64} {x : BitVec 64} (h : u.toBitVec = x) : u = .ofBitVec x := by
  cases u; cases h; rfl

theorem Fn_of {E : Ctx} {hc : Nat} {r r' : Reg64s} {z z' : RegZmms} {df df' : Bool} (hF : Fn E hc r z df)
    (h1 : r'.rdi = r.rdi) (h2 : r'.rsp = r.rsp) (h3 : r'.r8 = r.r8) (h4 : r'.r11 = r.r11)
    (h5 : r'.r9.toBitVec = E.ptn) (h6 : r'.r10.toBitVec = E.cst)
    (h7 : r'.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hz : (z'.zmm0, z'.zmm1, z'.zmm2, z'.zmm3, z'.zmm4, z'.zmm5, z'.zmm10) =
      (z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5, z.zmm10)) (hdf : df' = df) : Fn E hc r' z' df' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hF
  simp only [Prod.mk.injEq] at hz
  obtain ⟨e0, e1, e2, e3, e4, e5, e10⟩ := hz
  exact ⟨by rw [h1]; exact a1, by rw [h2]; exact a2, by rw [e0, e1, e2, e3, e4, e5]; exact a3, by rw [hdf]; exact a4,
    by rw [h3]; exact a5, h5, h6, by rw [h4]; exact a8, h7, by rw [e10]; exact a10⟩

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `.Lnd`'s extra fragments, from instruction 508 back to `.Lnd`. -/
theorem extra_nd (_hD : Proofs.RefineSg.Dims E.P) {s t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s.longcode) (hlc : s.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s.nactive))
    (himg : E.Img s d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 < j) (hj : j ≤ E.P.n)
    (ht : extra E.P v1 v2 v3 j s = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 359 d' Q) : At 508 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  have hm64 : ∀ c, c < E.P.n → c / 64 < E.P.m := by intro c hc; have := h.n_le; omega
  have hna := hI.nact
  unfold extra at ht
  dsimp only at ht
  split at ht
  · cases ht
  rename_i lab' stk' hsi
  split at ht
  · cases ht
  rename_i s2 hen
  simp only [enqueue] at hen
  by_cases hna2' : E.P.n ≤ s.nactive
  · rw [if_neg (show ¬ s.nactive < E.P.n by omega)] at hen; cases hen
  have hna2 : s.nactive < E.P.n := by omega
  rw [if_pos hna2] at hen
  simp only [Option.some.injEq] at hen
  subst hen
  have hL' := (Proofs.RefineSg.sortIndirect_ok hn s.hits ⟨hI.lab, hI.labI⟩ hI.stk (by omega) hsi).1
  refine At.seq (blk_x0 d s.longcode v3 j (BitVec.ofNat 64 v1) (BitVec.ofNat 64 v2) d.regs.r12.toBitVec (by omega)
    (by omega) (by omega) hrbx hrsi hrcx hrbp hrdx rfl) fun d1 r1 z1 m1 df1 => ?_
  -- from the fragments loop (instruction 841) on
  have k838 : ∀ (s3 : St) (bs0 bp0 : Int) (d8 : MachineData) (R : St × Nat × Int × Int),
      frags E.P (j - 1) (j - v3) (s3, v3 - 1, bs0, bp0) = some R →
      (if R.2.2.2 ≥ 0 ∧ !isElt R.1.active v1 then
        some { R.1 with active := addElt (delElt R.1.active (R.1.act R.2.2.2.toNat).toNat) v1,
                        act := upd R.1.act R.2.2.2.toNat v1 }
      else some R.1) = some t →
      d8.regs.rdi = d.regs.rdi → d8.regs.rsp = d.regs.rsp → d8.regs.r8 = d.regs.r8 → d8.regs.r11 = d.regs.r11 →
      d8.regs.r9.toBitVec = E.ptn → d8.regs.r10.toBitVec = E.cst →
      d8.regs.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 →
      d8.regs.r12.toBitVec = BitVec.ofNat 64 (j - 1) → d8.regs.rax.toBitVec = BitVec.ofNat 64 (v3 - 1) →
      d8.regs.rbx.toBitVec = BitVec.ofNat 64 s3.longcode → d8.regs.rbp.toBitVec = BitVec.ofNat 64 bs0.toNat →
      d8.regs.r13.toBitVec = BitVec.ofNat 64 s3.nactive →
      d8.regs.r14.toBitVec = (BitVec.ofInt 32 bp0).setWidth 64 →
      (∃ a b, d8.zmms = { d1.zmms with zmm6 := a, zmm7 := b }) → d8.df = d.df → E.Img s3 d8.dmem →
      (∀ i < E.P.n, 0 ≤ s3.lab i ∧ s3.lab i < E.P.n) → (∀ i, NautyVerified.Word.InInt (s3.hits i)) →
      s3.longcode < 32768 → s3.nactive ≤ E.P.n → 0 ≤ bs0 → bs0 < 2 ^ 31 → -1 ≤ bp0 → bp0 < 2 ^ 31 →
      (0 ≤ bp0 → bp0 < s3.nactive ∧ 0 ≤ s3.act bp0.toNat ∧ s3.act bp0.toNat < E.P.n) → At 841 d8 Q := by
    intro s3 bs0 bp0 d8 R hfr htR e1 e2 e3 e4 h9 h10 h15 h12' hax hbx hbp h13 h14 ⟨za, zb, hz8⟩ hdf8 himg8
      hlab3 hhits3 hlc3 hna3 hb0 hb1 hp0 hp1 hpa3
    refine loop_frags h d8.regs d8.zmms d8.df Q (j - 1) (by omega) (by rw [e1]; exact hF.rdi)
      (by rw [e3]; exact hF.r8) h9 h10 (by rw [e4]; exact hF.r11) h12' h15 R
      (fun d9 hd9 z9 df9 m9 hbp9 hpa9 hna9 => ?_) (j - v3) s3 (v3 - 1) bs0 bp0 d8 hlab3 hhits3 hlc3 hna3 hb0 hb1
      hp0 hp1 hpa3 (by omega) (by omega) hfr ⟨d8.regs.rcx, d8.regs.rdx, d8.regs.rsi, ?_⟩ rfl rfl himg8
    · obtain ⟨c9, e9, g9, hd9⟩ := hd9
      have htl : t.longcode = R.1.longcode ∧ t.nactive = R.1.nactive := by
        split at htR <;> (simp only [Option.some.injEq] at htR; subst htR; exact ⟨rfl, rfl⟩)
      refine tail_x h R.1 t Q v1 (by omega) R.2.2.2 hbp9 hna9 hpa9 d.regs.r12.toBitVec d9
        (by rw [hd9]; rw [e1]; exact hF.rdi) (by rw [hd9]) (by rw [hd9]) (by rw [z9, hz8, z1]) (by rw [z9, hz8, z1])
        m9 htR (fun d10 hd10 z10 df10 m10 => ?_)
      obtain ⟨a, b, c, e, g, hd10⟩ := hd10
      exact cont d10 ⟨Fn_of hF (by rw [hd10, hd9]; exact e1) (by rw [hd10, hd9]; exact e2)
        (by rw [hd10, hd9]; exact e3) (by rw [hd10, hd9]; exact e4) (by rw [hd10, hd9]; exact h9)
        (by rw [hd10, hd9]; exact h10) (by rw [hd10, hd9]; exact h15) (by rw [z10, z9, hz8, z1])
        (by rw [df10, df9, hdf8]), by rw [hd10]; exact h12, by rw [hd10, hd9, htl.1], by rw [z10, htl.2], m10⟩
    · unfold fRegs
      rw [← u64_eq hax, ← u64_eq hbx, ← u64_eq hbp, ← u64_eq h13, ← u64_eq h14]
  -- from the fragments' setup (instruction 804) on
  have k801 : ∀ d3 : MachineData, d3.regs.rdi = d.regs.rdi → d3.regs.rsp = d.regs.rsp → d3.regs.r8 = d.regs.r8 →
      d3.regs.r11 = d.regs.r11 → (∃ a b, d3.zmms = { d1.zmms with zmm6 := a, zmm7 := b }) → d3.df = d.df →
      E.Img { s with longcode := mash s.longcode v3, lab := lab', stk := stk' } d3.dmem → At 804 d3 Q := by
    intro d3 e1 e2 e3 e4 ⟨za, zb, hz3⟩ hdf3 himg3
    have hA3 : d3.regs.rdi.toBitVec = E.A := by rw [e1]; exact hF.rdi
    have h8 : Mem.loadInt d3.dmem (E.A + 8#64) 8 = some (E.ptn.toNat : Int) := by
      rw [show E.A + 8#64 = E.A + BitVec.ofNat 64 8 from rfl, h.load_struct himg3 8 8 (by decide)]; exact h.p_ptn
    have h48 : Mem.loadInt d3.dmem (E.A + 48#64) 8 = some (E.cst.toNat : Int) := by
      rw [show E.A + 48#64 = E.A + BitVec.ofNat 64 48 from rfl, h.load_struct himg3 48 8 (by decide)]; exact h.p_cst
    have h128 : Mem.loadInt d3.dmem (E.A + 128#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
      rw [show E.A + 128#64 = E.A + BitVec.ofNat 64 128 from rfl, h.load_struct himg3 128 4 (by decide),
        toNat_ofInt32]; exact h.f_level
    refine At.seq (blk_f0 d3 E.A E.ptn E.cst E.act (BitVec.ofNat 64 v1) (BitVec.ofInt 32 E.P.level) v2 v3 j
      (mash s.longcode v3) s.nactive (by omega) (by omega) (by omega) (by omega) hA3 h8 h48 h128 (h.l56 himg3)
      (by rw [hz3, z1]) (by rw [hz3, z1]) (by rw [hz3, z1]) (by rw [hz3, z1]) (by rw [hz3, z1])
      (by rw [hz3, z1]; exact hz9) (some_isSome (h.load_act himg3 s.nactive hna2))) fun d4 r4 z4 m4 df4 => ?_
    have himg4 := h.store_act himg3 s.nactive hna2 (v2 : Int)
    rw [BitVec.ofInt_natCast, ← m4] at himg4
    refine At.seq (blk_fb1 d4 v2 (by omega) (by rw [r4])) fun d5 r5 z5 m5 df5 => ?_
    have lw := h.load_word himg4 (v2 / 64) (hm64 v2 (by omega))
    rw [← m5] at lw
    refine At.seq (blk_fo1 d5 E.A E.active _ v2 (by omega) (by rw [r5, r4]; exact hA3) (by rw [r5]) (by rw [r5])
      (by rw [r5, r4]) (by rw [m5]; exact h.l16 himg4) lw) fun d6 r6 z6 m6 df6 => ?_
    have himg6 : E.Img { s with longcode := mash s.longcode v3, lab := lab', stk := stk', active := addElt s.active v2, act := upd s.act s.nactive (v2 : Int), nactive := s.nactive + 1 } d6.dmem := by
      rw [m6, m5]; exact h.store_word himg4 (v2 / 64) (hm64 v2 (by omega)) _ { s with longcode := mash s.longcode v3, lab := lab', stk := stk', active := addElt s.active v2, act := upd s.act s.nactive (v2 : Int), nactive := s.nactive + 1 } rfl
    refine At.seq (blk_f2 d6 v1 v2 v3 (by omega) (by omega) (by omega) (by rw [r6, r5, r4]) (by rw [r6, r5, r4])
      (by rw [r6, r5, r4])) fun d7 r7 z7 m7 df7 => ?_
    have hmash := mash_lt s.longcode v3
    by_cases hlt : v2 - v1 < v3 - v2
    · rw [if_pos hlt]
      rw [if_neg (by omega)] at ht
      dsimp only at ht
      split at ht
      · cases ht
      rename_i s4 k4 bs4 bp4 hfr
      refine At.seq (blk_f4 d7 (v3 - v2) (mash s.longcode v3) (s.nactive + 1) (by omega) (by omega) (by omega)
        (by omega) (by rw [r7]) (by rw [r7, r6, r5, r4]) (by rw [r7, r6, r5, r4])) fun d8 r8 z8 m8 df8 => ?_
      refine At.seq (blk_f5 d8 v3 (by omega) (by omega) (by rw [r8, r7, r6, r5, r4])) fun d9 r9 z9 m9 df9 => ?_
      refine k838 _ _ _ d9 (s4, k4, bs4, bp4) hfr ht (by rw [r9, r8, r7, r6, r5, r4]; exact e1)
        (by rw [r9, r8, r7, r6, r5, r4]; exact e2) (by rw [r9, r8, r7, r6, r5, r4]; exact e3)
        (by rw [r9, r8, r7, r6, r5, r4]; exact e4) (by rw [r9, r8, r7, r6, r5, r4]) (by rw [r9, r8, r7, r6, r5, r4])
        (by rw [r9, r8, r7, r6, r5, r4]) (by rw [r9, r8, r7, r6, r5, r4]) (by rw [r9])
        (by rw [r9, r8]) (by rw [r9, r8, Int.toNat_natCast]) (by rw [r9, r8, r7, r6, r5, r4]) ?_
        ⟨za, zb, by rw [z9, z8, z7, z6, z5, z4, hz3]⟩ (by rw [df9, df8, df7, df6, df5, df4, hdf3])
        (by rw [m9, m8, m7]; exact Ctx.img_congr rfl himg6) hL'.1 hI.hits (mash_lt (mash s.longcode v3) ((v3 - v2 : Nat) : Int)) (by dsimp only; omega)
        (by omega) (by omega) (show (-1 : Int) ≤ ((s.nactive + 1 : Nat) : Int) - 1 by omega)
        (show ((s.nactive + 1 : Nat) : Int) - 1 < 2 ^ 31 by omega) ?_
      · rw [r9, r8]
        show _ = (BitVec.ofInt 32 (((s.nactive + 1 : Nat) : Int) - 1)).setWidth 64
        rw [swI _ (by omega) (by omega), show (((s.nactive + 1 : Nat) : Int) - 1).toNat = s.nactive + 1 - 1 by omega]
      · intro _
        show ((s.nactive + 1 : Nat) : Int) - 1 < ((s.nactive + 1 : Nat) : Int) ∧
          0 ≤ upd s.act s.nactive (v2 : Int) (((s.nactive + 1 : Nat) : Int) - 1).toNat ∧
          upd s.act s.nactive (v2 : Int) (((s.nactive + 1 : Nat) : Int) - 1).toNat < E.P.n
        simp only [upd, show (((s.nactive + 1 : Nat) : Int) - 1).toNat = s.nactive by omega, if_true]
        omega
    · rw [if_neg hlt]
      rw [if_pos (by omega)] at ht
      dsimp only at ht
      split at ht
      · cases ht
      rename_i s4 k4 bs4 bp4 hfr
      refine At.seq (blk_f3 d7 (v2 - v1) (by omega) (by rw [r7])) fun d8 r8 z8 m8 df8 => ?_
      refine At.seq (blk_f5 d8 v3 (by omega) (by omega) (by rw [r8, r7, r6, r5, r4])) fun d9 r9 z9 m9 df9 => ?_
      exact k838 _ _ _ d9 (s4, k4, bs4, bp4) hfr ht (by rw [r9, r8, r7, r6, r5, r4]; exact e1)
        (by rw [r9, r8, r7, r6, r5, r4]; exact e2) (by rw [r9, r8, r7, r6, r5, r4]; exact e3)
        (by rw [r9, r8, r7, r6, r5, r4]; exact e4) (by rw [r9, r8, r7, r6, r5, r4]) (by rw [r9, r8, r7, r6, r5, r4])
        (by rw [r9, r8, r7, r6, r5, r4]) (by rw [r9, r8, r7, r6, r5, r4]) (by rw [r9])
        (by rw [r9, r8, r7, r6, r5, r4]) (by rw [r9, r8, Int.toNat_natCast]) (by rw [r9, r8, r7, r6, r5, r4])
        (by rw [r9, r8])
        ⟨za, zb, by rw [z9, z8, z7, z6, z5, z4, hz3]⟩ (by rw [df9, df8, df7, df6, df5, df4, hdf3])
        (by rw [m9, m8, m7]; exact Ctx.img_congr rfl himg6) hL'.1 hI.hits hmash (by dsimp only; omega)
        (by omega) (by omega) (by omega) (by omega) (fun h0 => absurd h0 (by omega))
  -- the sort
  by_cases hlen : j - v3 ≤ 1
  · rw [if_pos hlen]
    unfold sortIndirect at hsi
    rw [if_neg (by omega), Option.some.injEq, Prod.mk.injEq] at hsi
    obtain ⟨rfl, rfl⟩ := hsi
    exact k801 d1 (by rw [r1]) (by rw [r1]) (by rw [r1]) (by rw [r1]) ⟨d1.zmms.zmm6, d1.zmms.zmm7, rfl⟩
      (by rw [df1]) (by rw [m1]; exact Ctx.img_congr rfl himg)
  · rw [if_neg hlen]
    unfold sortIndirect at hsi
    rw [if_pos (by omega)] at hsi
    have himgA := h.st_stk0 himg 0 (by omega) v3
    have himgB := h.st_stk1 himgA 0 (by omega) (j - v3)
    refine At.seq (blk_x1 d1 E.A v3 (j - v3) (by omega) (by omega) (by rw [r1]; exact hF.rdi) (by rw [r1]; exact hrsi)
      (by rw [r1]) (by rw [m1]; exact h.ld_stkW0 himg 0 (by omega))
      (by rw [m1]; exact h.ld_stkW1 himgA 0 (by omega))) fun d2 r2 z2 m2 df2 => ?_
    have hS0 : Proofs.RefineSg.StkOK E.P.n s.stk 0 := ⟨fun t h => absurd h (by omega), hI.stk⟩
    have hS1 := hS0.push hn (off := (v3 : Int)) (len := ((j - v3 : Nat) : Int)) (by omega) (by omega) (by omega)
    refine loop_sort h s d2.regs d1.zmms d.df Q (by rw [r2, r1]; exact hF.rdi) (by rw [r2, r1]; exact hF.r8)
      (by rw [r2, r1]; exact hF.r11) hI.hits (lab', stk')
      (fun d3 e1 e2 e3 e4 e5 e6 e7 => k801 d3 (by rw [e1, r2, r1]) (by rw [e2, r2, r1]) (by rw [e3, r2, r1])
        (by rw [e4, r2, r1]) e5 e6 (Ctx.img_congr rfl e7)) _ s.lab _ 1 d2 ⟨hI.lab, hI.labI⟩ hS1 (by omega) hsi
      rfl rfl rfl rfl (by rw [r2]) ⟨d1.zmms.zmm6, d1.zmms.zmm7, by rw [z2]⟩ (by rw [df2, df1])
      (by rw [m2, m1]; exact himgB)

end

end NautyVerified.Hybrid.SgAsm
