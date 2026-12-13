import SgHitsT
import SgBlocksE

/-!
# The nontrivial hit pass: the rows of the splitter cell's members
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem ofInt_i32_succ (x : Int) : BitVec.ofInt 32 (i32 (x + 1)) = BitVec.ofInt 32 x + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_add, i32]
  rw [show (1#32).toNat = 1 from rfl]
  omega

/-- What the nontrivial pass over a row keeps. -/
theorem rowHits_same (P : Par) (hP : P.n ≤ P.vm1sz) : ∀ k p (S : St) hc S2 hc2,
    rowHits P k p (S, hc) = some (S2, hc2) → I16 S.mv1 → (∀ i < P.vm1sz, I16 (S.vm1 i)) → hc ≤ P.n →
    S2.lab = S.lab ∧ S2.ptn = S.ptn ∧ S2.cst = S.cst ∧ S2.mv1 = S.mv1 ∧ S2.longcode = S.longcode ∧
      S2.nactive = S.nactive ∧ (∀ i < P.vm1sz, I16 (S2.vm1 i)) ∧ hc2 ≤ P.n
  | 0, p, S, hc, S2, hc2, ht, _, hv, hh => by
    simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv, hh⟩
  | k + 1, p, S, hc, S2, hc2, ht, hm, hv, hh => by
    simp only [rowHits] at ht
    split at ht
    · exact rowHits_same P hP k _ _ _ _ _ ht hm hv hh
    · split at ht
      · split at ht
        · have := rowHits_same P hP k _ _ _ _ _ ht hm ?_ (by omega)
          · exact this
          · intro i hi
            simp only [upd]
            split
            · exact hm
            · exact hv i hi
        · cases ht
      · have := rowHits_same P hP k _ _ _ _ _ ht hm hv hh; exact this

/-- What the nontrivial pass keeps. -/
theorem cellHits_same (P : Par) (hP : P.n ≤ P.vm1sz) : ∀ f i (S : St) hc S2 hc2,
    cellHits P f i (S, hc) = some (S2, hc2) → I16 S.mv1 → (∀ i < P.vm1sz, I16 (S.vm1 i)) → hc ≤ P.n →
    S2.lab = S.lab ∧ S2.ptn = S.ptn ∧ S2.cst = S.cst ∧ S2.mv1 = S.mv1 ∧ S2.longcode = S.longcode ∧
      S2.nactive = S.nactive ∧ (∀ i < P.vm1sz, I16 (S2.vm1 i)) ∧ hc2 ≤ P.n
  | 0, i, S, hc, S2, hc2, ht, _, hv, hh => by
    simp only [cellHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv, hh⟩
  | f + 1, i, S, hc, S2, hc2, ht, hm, hv, hh => by
    simp only [cellHits] at ht
    split at ht
    · cases ht
    · rename_i st hr
      obtain ⟨S1, hc1⟩ := st
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := rowHits_same P hP _ _ _ _ _ _ hr hm hv hh
      split at ht
      · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
          cellHits_same P hP f _ _ _ _ _ ht (by rw [e4]; exact hm) e7 e8
        exact ⟨g1.trans e1, g2.trans e2, g3.trans e3, g4.trans e4, g5.trans e5, g6.trans e6, g7, g8⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.load_lab {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 = some (s.lab i % 2 ^ 32) :=
  h.load_int hm 0 (by simp [Ctx.regions]) s.lab rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.load_ptn {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * i)) 4 = some (s.ptn i % 2 ^ 32) :=
  h.load_int hm 1 (by simp [Ctx.regions]) s.ptn rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.load_hits {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.hits + BitVec.ofNat 64 (4 * i)) 4 = some (s.hits i % 2 ^ 32) :=
  h.load_int hm 5 (by simp [Ctx.regions]) s.hits rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.store_hits {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with hits := upd s.hits i x }
      (Mem.storeInt m (E.hits + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 5 (by simp [Ctx.regions]) s.hits rfl i (by simp [Ctx.regions]; omega) x _ rfl

/-- `.Lntz`: `ZEROCELL`, from `k`. -/
theorem loop_zero (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (Hf : Nat → Int)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr11 : r0.r11.toBitVec = E.hits)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hptn : ∀ i < E.P.n, I32 (S.ptn i))
    (hlast : S.ptn (E.P.n - 1) ≤ E.P.level)
    (cont : ∀ d : MachineData, (∃ a b : UInt64, d.regs = { r0 with rcx := a, rdx := b }) → d.zmms = z →
      d.df = df → E.Img { S with hits := Hf } d.dmem → At 200 d Q) :
    ∀ f k (H : Nat → Int) (d : MachineData), k + f = E.P.n → k < E.P.n →
      zeroCell E.P S.lab S.ptn f k H = Hf →
      (∃ a : UInt64, d.regs = { r0 with rcx := a, rdx := .ofBitVec (BitVec.ofNat 64 k) }) → d.zmms = z →
      d.df = df → E.Img { S with hits := H } d.dmem → At 194 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  intro f
  induction f with
  | zero => intro k _ _ _ _ hk; omega
  | succ f ih =>
    intro k H d hkf hk hz ⟨a, hd⟩ hzz hdf himg
    obtain ⟨l0, l1⟩ := hlab k hk
    generalize hy : (S.lab k).toNat = y
    have hyn : y < E.P.n := by omega
    have hye : S.lab k = (y : Int) := by omega
    have hl := h.load_lab himg k hk
    simp only [] at hl
    rw [hye, cst_word _ (by omega) (by omega), Int.toNat_natCast] at hl
    have hm := h.load_hits himg y hyn
    have himg1 := h.store_hits himg y hyn 0
    rw [show (BitVec.ofInt 32 (0 : Int)).toInt = 0 from rfl] at himg1
    have hp := h.load_ptn himg1 k hk
    simp only [] at hp
    rw [← toNat_ofInt32] at hp
    obtain ⟨p0, p1⟩ := hptn k hk
    refine At.seq (blk_ntz d E.lab E.hits E.ptn k y (BitVec.ofInt 32 (S.ptn k)) (BitVec.ofInt 32 E.P.level)
      (by omega) (by omega) (by rw [hd]; exact hr8) (by rw [hd]) (by rw [hd]; exact hr11) (by rw [hd]; exact hr9)
      (by rw [hd]; exact hr15) hl (by rw [hm]; rfl) hp) fun d1 r1 z1 m1 df1 => ?_
    rw [toInt_ofInt32 _ hlv.1 hlv.2, toInt_ofInt32 _ p0 p1]
    simp only [zeroCell, hy] at hz
    by_cases hlt : E.P.level < S.ptn k
    · rw [if_pos hlt]
      rw [if_pos hlt] at hz
      have hk1 : k + 1 < E.P.n := by
        by_cases e : k = E.P.n - 1
        · rw [e] at hlt; omega
        · omega
      exact ih (k + 1) _ d1 (by omega) hk1 hz ⟨_, by rw [r1, hd]⟩ (by rw [z1, hzz]) (by rw [df1, hdf])
        (by rw [m1]; exact himg1)
    · rw [if_neg hlt]
      rw [if_neg hlt] at hz
      subst hz
      exact cont d1 ⟨_, _, by rw [r1, hd]⟩ (by rw [z1, hzz]) (by rw [df1, hdf]) (by rw [m1]; exact himg1)


/-- `.Lnti`: the nontrivial pass over the `k` neighbours from `e[p]`. -/
theorem loop_row (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (m1 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 32000)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr10 : r0.r10.toBitVec = E.cst)
    (hr11 : r0.r11.toBitVec = E.hits) (hr12 : r0.r12.toBitVec = E.hcl)
    (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 E.P.n)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hrbx : r0.rbx.toBitVec = E.vm1) (hrdi : r0.rdi.toBitVec = (BitVec.ofInt 32 m1).setWidth 64)
    (S2 : St) (hc2 : Nat)
    (cont : ∀ d : MachineData, (∃ a b c e : UInt64,
        d.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e, rbp := .ofBitVec (BitVec.ofNat 64 hc2) }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S2 d.dmem → At 182 d Q) :
    ∀ k p (S : St) (hc : Nat) (d : MachineData), S.mv1 = m1 →
      (∀ j < E.P.n, 0 ≤ S.cst j ∧ S.cst j ≤ E.P.n) → (∀ i < E.P.vm1sz, I16 (S.vm1 i)) →
      (∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) → (∀ i < E.P.n, I32 (S.ptn i)) →
      S.ptn (E.P.n - 1) ≤ E.P.level →
      p + k ≤ E.P.elen → (∀ i < k, 0 ≤ E.P.e (p + i) ∧ E.P.e (p + i) < E.P.n) → hc ≤ E.P.n →
      rowHits E.P k p (S, hc) = some (S2, hc2) → 1 ≤ k → k < 2 ^ 31 →
      (∃ a b : UInt64, d.regs = { r0 with
          rax := a, rdx := b, rsi := .ofBitVec (E.e + BitVec.ofNat 64 (4 * p)),
          rcx := .ofBitVec (BitVec.ofNat 64 k), rbp := .ofBitVec (BitVec.ofNat 64 hc) }) →
      (∃ w : BitVec 512, d.zmms = { z with zmm7 := w }) → d.df = df → E.Img S d.dmem → At 169 d Q := by
  have hn := h.n_lt
  have hv1 := h.vm1_le
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk _; omega
  | succ k ih =>
    intro p S hc d hS1 hcst hvm hlab hptn hlast hpk he hhc ht _ hk31 ⟨a, b, hd⟩ ⟨w7, hz⟩ hdf himg
    subst hS1
    obtain ⟨he0, he1⟩ := he 0 (by omega)
    simp only [Nat.add_zero] at he0 he1
    generalize hj : (E.P.e p).toNat = j
    have hjn : j < E.P.n := by omega
    have hej : E.P.e p = (j : Int) := by omega
    obtain ⟨hc0, hc1⟩ := hcst j hjn
    generalize hcd : (S.cst j).toNat = c
    have hcn : c ≤ E.P.n := by omega
    have hce : S.cst j = (c : Int) := by omega
    have hle := h.load_e himg p (by omega)
    rw [hej, cst_word _ (by omega) (by omega), Int.toNat_natCast] at hle
    have hlc := h.load_cst himg j hjn
    rw [hce, cst_word _ (by omega) (by omega), Int.toNat_natCast] at hlc
    refine At.seq (blk_nti1 d (E.e + BitVec.ofNat 64 (4 * p)) E.cst j c E.P.n (by omega) (by omega) hn
      (by rw [hd]) (by rw [hd]; exact hr10) (by rw [hd]; exact hr14) hle hlc) fun d1 r1 z1 m1' df1 => ?_
    simp only [rowHits, hj, hce, Int.toNat_natCast] at ht
    have ersi : 4#64 + (E.e + BitVec.ofNat 64 (4 * p)) = E.e + BitVec.ofNat 64 (4 * (p + 1)) := by
      rw [show 4 * (p + 1) = 4 * p + 4 by omega, BitVec.ofNat_add]; bv_omega
    have tail : ∀ (S' : St) (hc' : Nat) (d' : MachineData), rowHits E.P k (p + 1) (S', hc') = some (S2, hc2) →
        S'.mv1 = S.mv1 → S'.cst = S.cst → S'.lab = S.lab → S'.ptn = S.ptn →
        (∀ i < E.P.vm1sz, I16 (S'.vm1 i)) → hc' ≤ E.P.n →
        (∃ a b : UInt64, d'.regs = { r0 with
          rax := a, rdx := b, rsi := .ofBitVec (E.e + BitVec.ofNat 64 (4 * (p + 1))),
          rcx := .ofBitVec (BitVec.ofNat 64 (k + 1)), rbp := .ofBitVec (BitVec.ofNat 64 hc') }) →
        (∃ w : BitVec 512, d'.zmms = { z with zmm7 := w }) → d'.df = df → E.Img S' d'.dmem → At 179 d' Q := by
      intro S' hc' d' ht' h1 h2 h3 h4 h5 h6 ⟨a', b', hd'⟩ ⟨w', hz'⟩ hdf' himg'
      refine At.seq (blk_ntn d' (k + 1) (by omega) (by omega) (by rw [hd'])) fun d2 r2 z2 m2' df2 => ?_
      by_cases hk : k = 0
      · subst hk
        rw [if_neg (by omega)]
        simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at ht'
        obtain ⟨rfl, rfl⟩ := ht'
        exact cont d2 ⟨a', b', _, _, by rw [r2, hd']⟩ ⟨w', by rw [z2, hz']⟩ (by rw [df2, hdf'])
          (by rw [m2']; exact himg')
      · rw [if_pos (by omega)]
        refine ih (p + 1) S' hc' d2 h1 (by rw [h2]; exact hcst) h5 (by rw [h3]; exact hlab) (by rw [h4]; exact hptn)
          (by rw [h4]; exact hlast) (by omega)
          (fun i hi => by rw [show p + 1 + i = p + (i + 1) by omega]; exact he (i + 1) (by omega))
          h6 ht' (by omega) (by omega) ⟨a', b', by rw [r2, hd', Nat.add_sub_cancel]⟩ ⟨w', by rw [z2, hz']⟩
          (by rw [df2, hdf']) (by rw [m2']; exact himg')
    by_cases hcn' : c = E.P.n
    · rw [if_pos hcn']
      rw [if_pos (by omega)] at ht
      exact tail _ hc d1 ht rfl rfl rfl rfl hvm hhc ⟨_, _, by rw [r1, hd, ersi]⟩ ⟨w7, by rw [z1, hz]⟩
        (by rw [df1, hdf]) (by rw [m1']; exact himg)
    · rw [if_neg hcn']
      rw [if_neg (by omega)] at ht
      have hcn2 : c < E.P.n := by omega
      have hl1 := h.load_vm1 himg c (by omega)
      have hu : Mem.loadInt d1.dmem (E.vm1 + BitVec.ofNat 64 (2 * c)) 2 =
          some ((BitVec.ofInt 16 (S.vm1 c)).toNat : Int) := by
        rw [m1', toNat_ofInt16]; exact hl1
      have hI := hvm c (by omega)
      refine At.seq (blk_nti2 d1 E.vm1 c (BitVec.ofInt 32 S.mv1) (BitVec.ofInt 16 (S.vm1 c))
        (by rw [r1, hd]; exact hrbx) (by rw [r1]) (by rw [r1, hd]; exact hrdi) hu) fun d2 r2 z2 m2' df2 => ?_
      by_cases hv : S.vm1 c = S.mv1
      · rw [if_pos (by rw [sw16_ofInt, hv])]
        rw [if_neg (fun hh => hh hv)] at ht
        have hw := h.load_hits himg j hjn
        rw [← toNat_ofInt32] at hw
        refine At.seq (blk_ntinc d2 E.hits j (BitVec.ofInt 32 (S.hits j)) (by rw [r2, r1])
          (by rw [r2, r1, hd]; exact hr11) (by rw [m2', m1']; exact hw)) fun d3 r3 z3 m3 df3 => ?_
        have himg3 := h.store_hits himg j hjn (i32 (S.hits j + 1))
        rw [ofInt_i32_succ] at himg3
        exact tail _ hc d3 ht rfl rfl rfl rfl hvm hhc ⟨_, _, by rw [r3, r2, r1, hd, ersi]⟩
          ⟨w7, by rw [z3, z2, z1, hz]⟩ (by rw [df3, df2, df1, hdf]) (by rw [m3, m2', m1']; exact himg3)
      · rw [if_neg (by rw [sw16_ofInt, ofInt16_inj _ _ hI ⟨by omega, by omega⟩]; exact hv)]
        rw [if_pos hv] at ht
        by_cases hhc' : hc < E.P.n
        · rw [if_pos hhc'] at ht
          have himg2 := h.store_vm1 himg c (by omega) S.mv1
          rw [← sw16_ofInt] at himg2
          have hlh := h.load_hcl himg2 hc hhc'
          have himg3 := h.store_hcl himg2 hc hhc' (c : Int)
          rw [BitVec.ofInt_natCast] at himg3
          refine At.seq (blk_ntnew d2 E.vm1 E.hcl c hc (BitVec.ofInt 32 S.mv1) (by omega) (by omega)
            (by rw [r2, r1, hd]; exact hrbx) (by rw [r2, r1]) (by rw [r2, r1, hd]; exact hrdi)
            (by rw [r2, r1, hd]; exact hr12) (by rw [r2, r1, hd]) (by rw [m2', m1', hl1]; rfl)
            (by rw [m2', m1', hlh]; rfl)) fun d3 r3 z3 m3 df3 => ?_
          refine loop_zero h { S with vm1 := upd S.vm1 c S.mv1, hcl := upd S.hcl hc c } d3.regs d3.zmms d3.df Q
            (zeroCell E.P S.lab S.ptn (E.P.n - c) c S.hits)
            (by rw [r3, r2, r1, hd]; exact hr8) (by rw [r3, r2, r1, hd]; exact hr9) (by rw [r3, r2, r1, hd]; exact hr11)
            (by rw [r3, r2, r1, hd]; exact hr15) hlab hptn hlast ?_ (E.P.n - c) c S.hits d3 (by omega) hcn2 rfl
            ⟨d3.regs.rcx, by rw [r3, r2, r1]⟩ rfl rfl (by rw [m3, m2', m1']; exact himg3)
          rintro d4 ⟨a4, b4, hd4⟩ hz4 hdf4 himg4
          refine At.seq (blk_ntzend d4 (BitVec.ofNat 64 (k + 1))
            (by rw [hz4, z3]; show vx d2.regs.rcx.toBitVec = _; rw [r2, r1, hd])) fun d5 r5 z5 m5 df5 => ?_
          have hw := h.load_hits himg4 j hjn
          rw [← toNat_ofInt32] at hw
          refine At.seq (blk_ntinc d5 E.hits j (BitVec.ofInt 32 (zeroCell E.P S.lab S.ptn (E.P.n - c) c S.hits j))
            (by rw [r5, hd4, r3, r2, r1]) (by rw [r5, hd4, r3, r2, r1, hd]; exact hr11) (by rw [m5]; exact hw))
            fun d6 r6 z6 m6 df6 => ?_
          have himg6 := h.store_hits himg4 j hjn (i32 (zeroCell E.P S.lab S.ptn (E.P.n - c) c S.hits j + 1))
          rw [ofInt_i32_succ] at himg6
          refine tail _ (hc + 1) d6 ht rfl rfl rfl rfl ?_ (by omega) ⟨_, _, by rw [r6, r5, hd4, r3, r2, r1, hd, ersi]⟩
            ⟨_, by rw [z6, z5, hz4, z3, z2, z1, hz]⟩ (by rw [df6, df5, hdf4, df3, df2, df1, hdf])
            (by rw [m6, m5]; exact himg6)
          intro i hi
          simp only [upd]
          split
          · constructor <;> omega
          · exact hvm i hi
        · rw [if_neg hhc'] at ht
          exact absurd ht (by simp)

end

end NautyVerified.Hybrid.SgAsm
