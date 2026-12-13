import SgNExtra

/-!
# The nontrivial division: the `cst` updates of a split, one hit cell (`ntCell`), the loop
over `hcl` (`divide`), and `part_ndiv`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem inf_bv : BitVec.ofNat 64 2000000002 = (BitVec.ofInt 32 infinity).setWidth 64 := by
  unfold infinity; decide

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- Instruction 465: `++numcells`, `ptn[v2-1] = level`, then `pushSmaller` or the extra fragments. -/
theorem ncst_465 (hD : Proofs.RefineSg.Dims E.P) {s4 t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s4)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s4.longcode) (hlc : s4.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s4.nactive))
    (himg : E.Img s4 d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 ≤ j) (hv2j : v2 < j) (hj : j ≤ E.P.n)
    (ht : (let s := { s4 with numcells := i32 (s4.numcells + 1), ptn := upd s4.ptn (v2 - 1) E.P.level }
      if j = v3 then pushSmaller E.P v1 v2 v3 s else extra E.P v1 v2 v3 j s) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 465 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  dsimp only at ht
  have himg1 : E.Img { s4 with numcells := i32 (s4.numcells + 1) }
      (Mem.storeInt d.dmem (E.A + 148#64) 4 (BitVec.ofInt 32 s4.numcells + 1#32).toInt) := by
    have := h.store_numcells himg (i32 (s4.numcells + 1))
    rw [ofInt_i32_succ] at this
    exact this
  have himg2 := h.store_ptn himg1 (v2 - 1) (by omega) E.P.level
  refine At.seq (blk_nd465 d E.A E.ptn (BitVec.ofInt 32 s4.numcells) (BitVec.ofInt 32 E.P.level) v2 j v3 (by omega)
    (by omega) (by omega) (by omega) hF.rdi hF.r9 hrdx hrcx hrsi hF.r15 (h.l148 himg)
    (by rw [h.load_ptn himg1 (v2 - 1) (by omega)]; rfl)) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  have hI' : Proofs.RefineSg.Inv E.P { s4 with
      numcells := i32 (s4.numcells + 1), ptn := upd s4.ptn (v2 - 1) E.P.level } :=
    (hI.wNc (s4.numcells + 1)).wPtn hD (v2 - 1)
  by_cases e : j = v3
  · rw [if_pos e]
    rw [if_pos e] at ht
    exact nsplit_tail h F1 (by rw [r1]; exact h12) (by rw [r1]; exact hrbx) (by rw [r1]; exact hrbp)
      (by rw [r1]; exact hrdx) (by rw [r1]; exact hrsi) (by rw [z1]; exact hz9) (by rw [m1]; exact himg2)
      hv12 (by omega) (by omega) ht Q cont
  · rw [if_neg e]
    rw [if_neg e] at ht
    exact extra_nd h hD hI' F1 (by rw [r1]; exact h12) (by rw [r1]; exact hrbx) hlc (by rw [r1]; exact hrbp)
      (by rw [r1]; exact hrdx) (by rw [r1]; exact hrsi) (by rw [r1]; exact hrcx) (by rw [z1]; exact hz9)
      (by rw [m1]; exact himg2) hv12 hv23 (by omega) hj ht Q cont


/-- Instructions 448-464: the second fragment's `cst` (`n` for a singleton, else `setRun`). -/
theorem ncst_448 (hD : Proofs.RefineSg.Dims E.P) {s3 t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s3)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s3.longcode) (hlc : s3.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s3.nactive))
    (himg : E.Img s3 d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 ≤ j) (hv2j : v2 < j) (hj : j ≤ E.P.n)
    (ht : (let s := if v3 = v2 + 1 then { s3 with cst := upd s3.cst (s3.lab v2).toNat E.P.n }
        else { s3 with cst := setRun s3.lab v2 v3 (v3 - v2) v2 s3.cst }
      let s := { s with numcells := i32 (s.numcells + 1), ptn := upd s.ptn (v2 - 1) E.P.level }
      if j = v3 then pushSmaller E.P v1 v2 v3 s else extra E.P v1 v2 v3 j s) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 448 d Q := by
  have hn := h.n_lt
  have hn' : E.P.n < 2147483648 := by omega
  dsimp only at ht
  refine At.seq (blk_ndc2 d v2 v3 (by omega) (by omega) hrdx hrsi) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  by_cases e2 : v3 = v2 + 1
  · rw [if_pos e2]
    rw [if_pos e2] at ht
    obtain ⟨l0, l1⟩ := hI.lab v2 (by omega)
    generalize hx : (s3.lab v2).toNat = x at ht
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg v2 (by omega)
    rw [show s3.lab v2 = (x : Int) by omega, nat_word x (by omega)] at hl
    have himg1 := h.store_cst himg x hxn (E.P.n : Int)
    rw [BitVec.ofInt_natCast] at himg1
    refine At.seq (blk_ndcs2 d1 E.A E.lab E.cst v2 x E.P.n (by omega) (by omega) (by omega) F1.rdi F1.r8
      (by rw [r1]; exact hrdx) F1.r10 (by rw [m1]; exact hl) (by rw [m1]; exact h.l132 himg)
      (by rw [m1, h.load_cst himg x hxn]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hI1 : Proofs.RefineSg.Inv E.P { s3 with cst := upd s3.cst x E.P.n } :=
      hI.wCst (Proofs.RefineSg.cst_updN hn' x ⟨hI.cst, hI.cstI⟩)
    exact ncst_465 h hD hI1 (by rw [r2, z2, df2]; exact F1) (by rw [r2, r1]; exact h12) (by rw [r2, r1]; exact hrbx)
      hlc (by rw [r2, r1]; exact hrbp) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrsi)
      (by rw [r2, r1]; exact hrcx) (by rw [z2, z1]; exact hz9) (by rw [m2, m1]; exact himg1) hv12 hv23 hv3j hv2j hj
      ht Q cont
  · rw [if_neg e2]
    rw [if_neg e2] at ht
    refine At.seq (blk_ndsr0 d1 v2 (by omega) (by rw [r1]; exact hrdx)) fun d2 r2 z2 m2 df2 => ?_
    have hI1 : Proofs.RefineSg.Inv E.P { s3 with cst := setRun s3.lab v2 v3 (v3 - v2) v2 s3.cst } :=
      hI.wCst (Proofs.RefineSg.setRun_ok hn' s3.lab (by omega) _ _ _ ⟨hI.cst, hI.cstI⟩)
    refine loop_sr h s3 d2.regs d2.zmms d2.df Q v2 v3 (by omega) (by omega) (by rw [r2, r1]; exact hF.r8)
      (by rw [r2, r1]; exact hF.r10) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrsi) hI.lab
      (setRun s3.lab v2 v3 (v3 - v2) v2 s3.cst) ?_ (v3 - v2) v2 s3.cst d2 (by omega) rfl
      ⟨d2.regs.r14, by rw [r2]⟩ rfl rfl (by rw [m2, m1]; exact himg)
    rintro d3 ⟨a, b, hd3⟩ hz3 hdf3 himg3
    exact ncst_465 h hD hI1 (by rw [hd3, hz3, hdf3, r2, z2, df2]; exact F1) (by rw [hd3, r2, r1]; exact h12)
      (by rw [hd3, r2, r1]; exact hrbx) hlc (by rw [hd3, r2, r1]; exact hrbp) (by rw [hd3, r2, r1]; exact hrdx)
      (by rw [hd3, r2, r1]; exact hrsi) (by rw [hd3, r2, r1]; exact hrcx) (by rw [hz3, z2, z1]; exact hz9) himg3
      hv12 hv23 hv3j hv2j hj ht Q cont

/-- Instructions 442-447: the first fragment's `cst` if it is a singleton. -/
theorem ncst_442 (hD : Proofs.RefineSg.Dims E.P) {s2 t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s2)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s2.longcode) (hlc : s2.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s2.nactive))
    (himg : E.Img s2 d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 ≤ j) (hv2j : v2 < j) (hj : j ≤ E.P.n)
    (ht : (let s := if v2 = v1 + 1 then { s2 with cst := upd s2.cst (s2.lab v1).toNat E.P.n } else s2
      let s := if v3 = v2 + 1 then { s with cst := upd s.cst (s.lab v2).toNat E.P.n }
        else { s with cst := setRun s.lab v2 v3 (v3 - v2) v2 s.cst }
      let s := { s with numcells := i32 (s.numcells + 1), ptn := upd s.ptn (v2 - 1) E.P.level }
      if j = v3 then pushSmaller E.P v1 v2 v3 s else extra E.P v1 v2 v3 j s) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 442 d Q := by
  have hn := h.n_lt
  have hn' : E.P.n < 2147483648 := by omega
  dsimp only at ht
  refine At.seq (blk_ndc1 d v1 v2 (by omega) (by omega) hrdx hrbp) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  by_cases e1 : v2 = v1 + 1
  · rw [if_pos e1]
    rw [if_pos e1] at ht
    obtain ⟨l0, l1⟩ := hI.lab v1 (by omega)
    generalize hx : (s2.lab v1).toNat = x at ht
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg v1 (by omega)
    rw [show s2.lab v1 = (x : Int) by omega, nat_word x (by omega)] at hl
    have himg1 := h.store_cst himg x hxn (E.P.n : Int)
    rw [BitVec.ofInt_natCast] at himg1
    refine At.seq (blk_ndcs1 d1 E.A E.lab E.cst v1 x E.P.n (by omega) (by omega) (by omega) F1.rdi F1.r8
      (by rw [r1]; exact hrbp) F1.r10 (by rw [m1]; exact hl) (by rw [m1]; exact h.l132 himg)
      (by rw [m1, h.load_cst himg x hxn]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hI1 : Proofs.RefineSg.Inv E.P { s2 with cst := upd s2.cst x E.P.n } :=
      hI.wCst (Proofs.RefineSg.cst_updN hn' x ⟨hI.cst, hI.cstI⟩)
    exact ncst_448 h hD hI1 (by rw [r2, z2, df2]; exact F1) (by rw [r2, r1]; exact h12) (by rw [r2, r1]; exact hrbx)
      hlc (by rw [r2, r1]; exact hrbp) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrsi)
      (by rw [r2, r1]; exact hrcx) (by rw [z2, z1]; exact hz9) (by rw [m2, m1]; exact himg1) hv12 hv23 hv3j hv2j hj
      ht Q cont
  · rw [if_neg e1]
    rw [if_neg e1] at ht
    exact ncst_448 h hD hI F1 (by rw [r1]; exact h12) (by rw [r1]; exact hrbx) hlc (by rw [r1]; exact hrbp)
      (by rw [r1]; exact hrdx) (by rw [r1]; exact hrsi) (by rw [r1]; exact hrcx) (by rw [z1]; exact hz9)
      (by rw [m1]; exact himg) hv12 hv23 hv3j hv2j hj ht Q cont


/-- One nontrivial hit cell, `.Lnd` past the end test (instruction 360) back to `.Lnd`. -/
theorem cell_nd (hD : Proofs.RefineSg.Dims E.P) {s t : St} {i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s) (hi : i < E.P.n) (hv : 0 ≤ s.hcl i ∧ s.hcl i < E.P.n)
    (hlc : s.longcode < 32768)
    (ht : ntCell E.P (s.hcl i).toNat s = some t) (hT : ND E s i hc d)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 360 d Q := by
  have hn := h.n_lt
  have hn' : E.P.n < 2147483648 := by omega
  obtain ⟨F, h12, hrbx, hz9, himg⟩ := hT
  generalize hv1 : (s.hcl i).toNat = v1 at ht
  have hv1n : v1 < E.P.n := by omega
  have hl := h.load_hcl himg i (by omega)
  rw [show s.hcl i = (v1 : Int) by omega, nat_word v1 (by omega)] at hl
  obtain ⟨l0, l1⟩ := hI.lab v1 hv1n
  generalize hx : (s.lab v1).toNat = x at ht
  have hxn : x < E.P.n := by omega
  have hlx := h.load_lab himg v1 hv1n
  rw [show s.lab v1 = (x : Int) by omega, nat_word x (by omega)] at hlx
  have hw := h.load_hits himg x hxn
  rw [← toNat_ofInt32] at hw
  refine At.seq (blk_ndcell d (E.hcl + BitVec.ofNat 64 (4 * i)) E.lab E.hits v1 x s.longcode
    (BitVec.ofInt 32 (s.hits x)) (by omega) (by omega) (by omega) h12 hrbx F.r8 F.r11 hl hlx hw)
    fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact F
  have e12 : d1.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [r1]; exact ptr4 _ _
  unfold ntCell at ht
  dsimp only at ht
  rw [hx] at ht
  generalize hv2 : sameRun E.P s.lab s.ptn s.hits (s.hits x) (E.P.n - v1) (v1 + 1) = v2 at ht
  have q1 : v1 + 1 ≤ v2 := hv2 ▸ Proofs.RefineSg.sameRun_ge _ _ _ _ _ _
  have q2 : v2 ≤ E.P.n := hv2 ▸ Proofs.RefineSg.sameRun_le hI.last _ _ (by omega) (by omega)
  have hmL := Proofs.RefineSg.mash_lt s.longcode v1
  refine loop_run h s d1.regs d1.zmms d1.df Q (s.hits x) (hI.hits x) v2 F1.r8 F1.r9 F1.r11 (by rw [r1]) F1.r15
    hI.lab hI.ptn hI.hits hI.last ?_ ?_ (E.P.n - v1) (v1 + 1) d1 (by omega) (by omega) (by omega) hv2
    ⟨d1.regs.rax, by rw [r1]⟩ rfl rfl (by rw [m1]; exact himg)
  · intro hle d2 ⟨a, hd2⟩ hz2 hdf2 himg2
    rw [if_pos hle] at ht
    simp only [Option.some.injEq] at ht
    subst ht
    exact cont d2 ⟨by rw [hd2, hz2, hdf2]; exact F1, by rw [hd2]; exact e12, by rw [hd2, r1],
      by rw [hz2, z1]; exact hz9, Ctx.img_congr rfl himg2⟩
  intro hle d2 ⟨a, hd2⟩ hz2 hdf2 himg2
  rw [if_neg hle] at ht
  have q3 : v2 < E.P.n := by
    rcases Nat.lt_or_ge v2 E.P.n with e | e
    · exact e
    · exact absurd (show s.ptn (v2 - 1) ≤ E.P.level by rw [show v2 = E.P.n by omega]; exact hI.last) hle
  refine At.seq (blk_ndscan0 d2 E.A v2 (mash s.longcode v1) (by omega) (by rw [hd2]; exact F1.rdi)
    (by rw [hd2, r1]) (by rw [hd2])) fun d3 r3 z3 m3 df3 => ?_
  obtain ⟨d1', d2', d3'⟩ := Proofs.RefineSg.divScan_ok (P := E.P) (ptn := s.ptn) hn' hI.hits hI.last (v1 := v1)
    (E.P.n - v2) v2 ⟨s.lab, v1, v2, v2, s.hits x, infinity⟩ q3 (Nat.le_refl _)
    ⟨rfl, by dsimp only; omega, Nat.le_refl _, Nat.le_refl _, ⟨hI.lab, hI.labI⟩, hI.hits _,
      by show NautyVerified.Word.InInt infinity; unfold infinity; decide⟩
  have hDiv : Proofs.RefineSg.DivOK E.P.n v1 v2 ⟨s.lab, v1, v2, v2, s.hits x, infinity⟩ :=
    ⟨rfl, by dsimp only; omega, Nat.le_refl _, Nat.le_refl _, ⟨hI.lab, hI.labI⟩, hI.hits _,
      by show NautyVerified.Word.InInt infinity; unfold infinity; decide⟩
  generalize hds : divScan E.P s.ptn s.hits (E.P.n - v2) v2 ⟨s.lab, v1, v2, v2, s.hits x, infinity⟩ = ds
    at ht d1' d2' d3'
  obtain ⟨r, j⟩ := ds
  dsimp only at ht d1' d2' d3'
  have F3 : Fn E hc d3.regs d3.zmms d3.df := by rw [r3, z3, df3, hd2, hz2, hdf2]; exact F1
  refine loop_ds h s d3.regs d3.zmms d3.df Q v1 F3.r8 F3.r9 F3.r11 F3.r15 (by rw [r3, hd2, r1]) hI.hits hI.ptn
    hI.last (r, j) ?_ (E.P.n - v2) v2 _ d3 q3 (Nat.le_refl _) hDiv hds
    ⟨d3.regs.rax, d3.regs.rbx, d3.regs.rdi, by rw [r3, inf_bv, hd2, r1]⟩ rfl rfl (by rw [m3]; exact himg2)
  rintro d4 ⟨a4, b4, c4, hd4⟩ hz4 hdf4 himg4
  dsimp only at hd4 himg4
  have ev1 := d1'.e1
  have := d1'.v12; have := d1'.v23; have := d1'.v3j
  have hmL2 := Proofs.RefineSg.mash_lt (mash s.longcode v1) r.w1
  refine At.seq (blk_nd62 d4 E.A (mash s.longcode v1) j r.v2 r.w1 (by omega) (by omega) (by omega)
    (by rw [hz4, z3]) (by rw [hz4, z3]) (by rw [hd4]) (by rw [hd4]) (by rw [hd4])) fun d5 r5 z5 m5 df5 => ?_
  have F5 : Fn E hc d5.regs d5.zmms d5.df := by
    rw [r5, z5, df5, hd4, hz4, hdf4]
    exact ⟨rfl, F3.rsp, F3.z, F3.df, F3.r8, F3.r9, F3.r10, F3.r11, F3.r15, F3.z10⟩
  have e12' : d5.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [r5, hd4, r3, hd2]; exact e12
  have ez9 : d5.zmms.zmm9 = vx (BitVec.ofNat 64 s.nactive) := by rw [z5, hz4, z3, hz2, z1]; exact hz9
  have hI2 := ((hI.wMash v1).wLab d1'.lab).wMash r.w1 |>.wMash r.v2
  by_cases hjv : j = r.v2
  · rw [if_pos hjv]
    rw [if_pos hjv] at ht
    simp only [Option.some.injEq] at ht
    subst ht
    exact cont d5 ⟨F5, e12', by rw [r5], ez9, by rw [m5]; exact Ctx.img_congr rfl himg4⟩
  rw [if_neg hjv]
  rw [if_neg hjv] at ht
  rw [ev1] at ht
  exact ncst_442 h hD hI2 F5 e12' (by rw [r5]) (by dsimp only; exact Proofs.RefineSg.mash_lt _ _)
    (by rw [r5, hd4, r3, hd2, r1]) (by rw [r5, hd4]) (by rw [r5, hd4]) (by rw [r5, hd4]) ez9
    (by rw [m5]; exact Ctx.img_congr rfl himg4) (by omega) (by omega) (by omega) (by omega) d3' ht Q cont

end

end NautyVerified.Hybrid.SgAsm
