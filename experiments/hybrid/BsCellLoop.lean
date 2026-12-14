import BsCell

/-!
# The cell loop of `bestcell_sg_core`, one cell at a time

`Cl` is what the registers keep in the cell loop (`.Lcl`, 79): the struct pointer, the region
bases, `nnt`, `n`, `rsp`, and the loop's `i`, `maxcnt`, `j`. `cell_tail` runs the stack loop
and the best update from 159 back to the head, `cell_body` one cell from the degree test (84),
following `cellStep`, and `loop_cl` the loop from 79 to the result (183), following `cellLoop`.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd i32)

set_option linter.deprecated false

/-- The cell loop's registers at cell `i` with `maxcnt = mc` and best `j`. -/
structure Cl (E : Ctx) (nnt i : Nat) (mc : Int) (j : Nat) (r : Reg64s) : Prop where
  rdi : r.rdi.toBitVec = E.A
  r8 : r.r8.toBitVec = E.w2
  r9 : r.r9.toBitVec = E.w3
  r10 : r.r10.toBitVec = E.w3 + BitVec.ofNat 64 (4 * (E.P.n / 2))
  r11 : r.r11.toBitVec = E.w1 + BitVec.ofNat 64 (4 * (E.P.n / 2))
  r12 : r.r12.toBitVec = BitVec.ofNat 64 nnt
  rcx : r.rcx.toBitVec = BitVec.ofNat 64 E.P.n
  rsp : r.rsp = E.s0.regs.rsp
  r13 : r.r13.toBitVec = BitVec.ofNat 64 i
  r14 : r.r14.toBitVec = BitVec.ofInt 64 mc
  r15 : r.r15.toBitVec = BitVec.ofNat 64 j
  mc1 : -1 ≤ mc
  mc2 : mc ≤ nnt
  jlt : j < nnt

/-- The registers the cell loop keeps across a cell. -/
def fix0 (r : Reg64s) := (r.rdi, r.r8, r.r9, r.r10, r.r11, r.r12, r.rcx, r.rsp)

def fixd (r : Reg64s) := (fix0 r, r.r13, r.r14, r.r15)

theorem Cl.next {E : Ctx} {nnt i : Nat} {mc : Int} {j : Nat} {r : Reg64s} (hC : Cl E nnt i mc j r) (r' : Reg64s)
    (he : fix0 r' = fix0 r) (i' : Nat) (mc' : Int) (j' : Nat) (h13 : r'.r13.toBitVec = BitVec.ofNat 64 i')
    (h14 : r'.r14.toBitVec = BitVec.ofInt 64 mc') (h15 : r'.r15.toBitVec = BitVec.ofNat 64 j') (b1 : -1 ≤ mc')
    (b2 : mc' ≤ nnt) (b3 : j' < nnt) : Cl E nnt i' mc' j' r' := by
  simp only [fix0, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := he
  exact ⟨by rw [e1]; exact hC.rdi, by rw [e2]; exact hC.r8, by rw [e3]; exact hC.r9, by rw [e4]; exact hC.r10,
    by rw [e5]; exact hC.r11, by rw [e6]; exact hC.r12, by rw [e7]; exact hC.rcx, by rw [e8]; exact hC.rsp,
    h13, h14, h15, b1, b2, b3⟩

theorem Cl.keep {E : Ctx} {nnt i : Nat} {mc : Int} {j : Nat} {r : Reg64s} (hC : Cl E nnt i mc j r) (r' : Reg64s)
    (he : fixd r' = fixd r) : Cl E nnt i mc j r' := by
  simp only [fixd, Prod.mk.injEq] at he
  obtain ⟨e0, e1, e2, e3⟩ := he
  exact hC.next r' e0 i mc j (by rw [e1]; exact hC.r13) (by rw [e2]; exact hC.r14) (by rw [e3]; exact hC.r15) hC.mc1
    hC.mc2 hC.jlt

theorem Cl.rdiA {E : Ctx} {nnt i : Nat} {mc : Int} {j : Nat} {r : Reg64s} (hC : Cl E nnt i mc j r) :
    Cl E nnt i mc j { r with rdi := .ofBitVec E.A } :=
  ⟨rfl, hC.r8, hC.r9, hC.r10, hC.r11, hC.r12, hC.rcx, hC.rsp, hC.r13, hC.r14, hC.r15, hC.mc1, hC.mc2, hC.jlt⟩

/-! ## The model's cell step changes only `HITS` -/

theorem count_fst (P : Par) (s : St) (vi di : Nat) : ∃ w3, (count P s vi di).1 = { s with w3 := w3 } := by
  unfold count
  generalize hitPass P s.w2 di vi (s.w3, 0) = x
  obtain ⟨a, b⟩ := x
  dsimp only
  generalize stackPass P s.w1 b 0 (a, 0) = y
  obtain ⟨c, e⟩ := y
  exact ⟨c, rfl⟩

theorem cellStep_snd (P : Par) (i : Nat) (jm : Nat × Int) (s : St) :
    ∃ w3, (cellStep P i jm s).2 = { s with w3 := w3 } := by
  unfold cellStep
  dsimp only
  split
  · obtain ⟨w, hw⟩ := count_fst P s (P.v (P.lab (s.w1 i).toNat).toNat) (P.d (P.lab (s.w1 i).toNat).toNat).toNat
    generalize count P s (P.v (P.lab (s.w1 i).toNat).toNat) (P.d (P.lab (s.w1 i).toNat).toNat).toNat = x at hw
    obtain ⟨s', cnt⟩ := x
    dsimp only at hw ⊢
    split <;> exact ⟨w, hw⟩
  · exact ⟨s.w3, rfl⟩

section cl
variable [Kraken.WellFormedLayout bs]
variable {E : Ctx} (h : E.Ok) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (nnt : Nat)
include h

/-- From the stack loop (159) of cell `i`, after the hit pass, back to the head (79). -/
theorem cell_tail (s : St) (hF : Facts E.P nnt s) (i : Nat) (mc : Int) (j : Nat) (hi : i < nnt) (hc q : Nat)
    (hq : q < 2 ^ 31) (M : Nat → Int) (hI : HInv E.P nnt q M hc) (res : (Nat → Int) × Nat)
    (hres : stackPass E.P s.w1 hc 0 (M, 0) = res)
    (d : MachineData) (hC : Cl E nnt i mc j d.regs) (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 hc)
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { s with w3 := M } d.dmem)
    (cont : ∀ d' : MachineData,
      Cl E nnt (i + 1) (if (res.2 : Int) > mc then res.2 else mc) (if (res.2 : Int) > mc then i else j) d'.regs →
      d'.zmms = z → d'.df = df → E.Img { s with w3 := res.1 } d'.dmem → (∀ c < nnt, res.1 c = 0) → At 79 d' Q) :
    At 159 d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  have hhc := hI.hc_le
  refine stk_entry h d.regs z df Q s nnt hc hF hhc hC.r9 hC.r10 hC.r11 hrbx res ?_ q hq M hI hres d rfl hz hdf himg
  intro d1 ax dx si hd1 hz1 hdf1 himg1 hK
  have hcnt : res.2 ≤ nnt := by have := hK.cnt_le; omega
  have hm1 := hC.mc1
  have hm2 := hC.mc2
  have hzero := hK.done
  refine At.seq (blk_cmp d1 res.2 mc (by omega) hm1 (by omega) (by rw [hd1] <;> rfl) (by rw [hd1]; exact hC.r14)) ?_
  intro d2 hr2 hz2 hm2' hdf2
  rw [← hm2'] at himg1
  by_cases hle : (res.2 : Int) ≤ mc
  · rw [if_pos hle]
    refine At.seq (blk_clnext d2 i (by omega) (by rw [hr2, hd1]; exact hC.r13)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have hng : ¬ (res.2 : Int) > mc := by omega
    rw [if_neg hng, if_neg hng] at cont
    exact cont d3 (hC.next _ (by rw [hr3, hr2, hd1]; rfl) _ _ _ (by rw [hr3] <;> rfl) (by rw [hr3, hr2, hd1]; exact hC.r14)
        (by rw [hr3, hr2, hd1]; exact hC.r15) hm1 hm2 hC.jlt)
      (by rw [hz3, hz2, hz1]) (by rw [hdf3, hdf2, hdf1]) (by rw [hm3]; exact himg1) hzero
  · rw [if_neg hle]
    refine At.seq (blk_upd d2) ?_
    intro d3 hr3 hz3 hm3 hdf3
    refine At.seq (blk_clnext d3 i (by omega) (by rw [hr3, hr2, hd1]; exact hC.r13)) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have hg : (res.2 : Int) > mc := by omega
    rw [if_pos hg, if_pos hg] at cont
    exact cont d4 (hC.next _ (by rw [hr4, hr3, hr2, hd1]; rfl) _ _ _ (by rw [hr4] <;> rfl)
        (by rw [hr4, hr3, hr2, hd1]; exact (BitVec.ofInt_natCast ..).symm)
        (by rw [hr4, hr3, hr2, hd1]; exact hC.r13) (by omega) (by omega) hi)
      (by rw [hz4, hz3, hz2, hz1]) (by rw [hdf4, hdf3, hdf2, hdf1]) (by rw [hm4, hm3]; exact himg1) hzero

/-- One cell from the degree test (84) back to the head (79), following `cellStep`. -/
theorem cell_body (hD : Dom E.P) (hz6 : z.zmm6 = vx E.A) (hnnt : 0 < nnt) (s : St) (hF : Facts E.P nnt s)
    (hw0 : ∀ c < nnt, s.w3 c = 0) (i : Nat) (mc : Int) (j : Nat) (hi : i < nnt) (hmc : mc < nnt)
    (R : (Nat × Int) × St) (hR : cellStep E.P i (j, mc) s = R)
    (d : MachineData) (hC : Cl E nnt i mc j d.regs) (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img s d.dmem)
    (cont : ∀ d' : MachineData, Cl E nnt (i + 1) R.1.2 R.1.1 d'.regs → d'.zmms = z → d'.df = df →
      E.Img R.2 d'.dmem → (∀ c < nnt, R.2.w3 c = 0) → At 79 d' Q) :
    At 84 d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  obtain ⟨st0, st1⟩ := hF.st i hi
  obtain ⟨st, hst⟩ : ∃ st : Nat, s.w1 i = st := ⟨(s.w1 i).toNat, by omega⟩
  have hstn : st < E.P.n := by omega
  obtain ⟨l0, l1⟩ := hD.lab st hstn
  obtain ⟨k, hk⟩ : ∃ k : Nat, E.P.lab st = k := ⟨(E.P.lab st).toNat, by omega⟩
  have hkn : k < E.P.n := by omega
  obtain ⟨dk0, hdeg⟩ := hD.deg k hkn
  obtain ⟨di, hdi⟩ : ∃ di : Nat, E.P.d k = di := ⟨(E.P.d k).toNat, by omega⟩
  have hdk := (h.dI k).2
  have hs := h.load_w1 himg i (by omega)
  rw [hst, ofInt_nat32] at hs
  have hl := h.load_lab himg st hstn
  rw [hk, ofInt_nat32] at hl
  have hdd := h.load_d himg k hkn
  rw [hdi, ofInt_nat32] at hdd
  have h40 : Mem.loadInt d.dmem (E.A + 40#64) 8 = some (E.w1.toNat : Int) := by
    rw [h.load_struct himg 40 8 (by omega)]; exact h.p_w1
  have h24 : Mem.loadInt d.dmem (E.A + 24#64) 8 = some (E.lab.toNat : Int) := by
    rw [h.load_struct himg 24 8 (by omega)]; exact h.p_lab
  have h8 : Mem.loadInt d.dmem (E.A + 8#64) 8 = some (E.d.toNat : Int) := by
    rw [h.load_struct himg 8 8 (by omega)]; exact h.p_d
  have hm2 := hC.mc2
  refine At.seq (blk_cstart d E.A E.w1 E.lab E.d i st k di mc (by omega) (by omega) (by omega) hC.mc1 (by omega)
    hC.rdi hC.r13 hC.r14 h40 h24 h8 hs hl hdd) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [← hm1] at himg
  have hkk : (E.P.lab (s.w1 i).toNat).toNat = k := by rw [hst, Int.toNat_natCast, hk, Int.toNat_natCast]
  unfold cellStep at hR
  simp only [hkk, hdi, Int.toNat_natCast] at hR
  by_cases hle : (di : Int) ≤ mc
  · -- skip the cell on its degree
    rw [if_pos hle]
    rw [if_neg (by omega)] at hR
    subst hR
    refine At.seq (blk_clnext d1 i (by omega) (by rw [hr1]; exact hC.r13)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    exact cont d2 (hC.next _ (by rw [hr2, hr1]; rfl) _ _ _ (by rw [hr2] <;> rfl) (by rw [hr2, hr1]; exact hC.r14)
        (by rw [hr2, hr1]; exact hC.r15) hC.mc1 hC.mc2 hC.jlt)
      (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2]; exact himg) hw0
  rw [if_neg hle]
  rw [if_pos (by omega)] at hR
  -- the row
  have h0 : Mem.loadInt d1.dmem E.A 8 = some (E.v.toNat : Int) := by rw [h.load_struct0 himg]; exact h.p_v
  have h16 : Mem.loadInt d1.dmem (E.A + 16#64) 8 = some (E.e.toNat : Int) := by
    rw [h.load_struct himg 16 8 (by omega)]; exact h.p_e
  have hv := h.load_v himg k hkn
  refine At.seq (blk_row d1 E.A E.v E.e (BitVec.ofNat 64 (E.P.v k)) k di (by omega) (by rw [hr1]; exact hC.rdi)
    (by rw [hr1] <;> rfl) (by rw [hr1] <;> rfl) h0 h16 hv) ?_
  intro d2 hr2 hz2 hm2 hdf2
  rw [← hm2] at himg
  have hsi : E.e + BitVec.ofNat 64 (E.P.v k) * 4#64 = E.e + BitVec.ofNat 64 (4 * (E.P.v k + 0)) := by
    rw [Nat.add_zero, ofNat_mul]
  -- the count
  obtain ⟨⟨M, hc⟩, hhp⟩ : ∃ x, hitPass E.P s.w2 di (E.P.v k) (s.w3, 0) = x := ⟨_, rfl⟩
  obtain ⟨⟨M', cnt⟩, hsp⟩ : ∃ x, stackPass E.P s.w1 hc 0 (M, 0) = x := ⟨_, rfl⟩
  have hcount : count E.P s (E.P.v k) di = ({ s with w3 := M' }, cnt) := by
    unfold count; rw [hhp]; dsimp only; rw [hsp]
  rw [hcount] at hR
  dsimp only at hR
  have tail : ∀ (d3 : MachineData) (q : Nat), q < 2 ^ 31 → HInv E.P nnt q M hc → Cl E nnt i mc j d3.regs →
      d3.regs.rbx.toBitVec = BitVec.ofNat 64 hc → d3.zmms = z → d3.df = df → E.Img { s with w3 := M } d3.dmem →
      At 159 d3 Q := by
    intro d3 q hq hI hC3 hrbx hz3 hdf3 himg3
    refine cell_tail h z df Q nnt s hF i mc j hi hc q hq M hI (M', cnt) hsp d3 hC3 hrbx hz3 hdf3 himg3 ?_
    intro d4 hC4 hz4 hdf4 himg4 hzero
    dsimp only at hC4 himg4 hzero
    by_cases hg : (cnt : Int) > mc
    · rw [if_pos hg, if_pos hg] at hC4
      rw [if_pos hg] at hR
      subst hR
      exact cont d4 hC4 hz4 hdf4 himg4 hzero
    · rw [if_neg hg, if_neg hg] at hC4
      rw [if_neg hg] at hR
      subst hR
      exact cont d4 hC4 hz4 hdf4 himg4 hzero
  by_cases hd0 : di = 0
  · -- no neighbours
    rw [if_pos hd0]
    subst hd0
    simp only [hitPass, Prod.mk.injEq] at hhp
    obtain ⟨rfl, rfl⟩ := hhp
    exact tail d2 0 (by decide) (HInv.zero E.P nnt s.w3 hw0 0) (hC.keep _ (by rw [hr2, hr1]; rfl))
      (by rw [hr2] <;> rfl) (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg
  rw [if_neg hd0]
  refine loop_nb0 h hD d.regs z df Q s nnt hF hnnt hC.r8 hC.r9 hC.r10 hC.rcx hz6 hw0 k hkn (M, hc) ?_ ?_ di 0 _ _ d2
    (by rw [hdi]; simp) (by omega) hsi (by rw [hr2, hr1] <;> rfl) (by rw [hz2, hz1, hz])
    (by rw [hdf2, hdf1, hdf]) himg (by rw [Nat.add_zero]; exact hhp)
  · intro d3 ax si cur run hd3 hz3 hdf3 himg3 hI3
    exact tail d3 (E.P.d k).toNat (by omega) hI3 (hC.rdiA.keep _ (by rw [hd3]; rfl)) (by rw [hd3] <;> rfl) hz3 hdf3
      himg3
  · intro d3 ax si hd3 hz3 hdf3 himg3 he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact tail d3 0 (by decide) (HInv.zero E.P nnt s.w3 hw0 0) (hC.keep _ (by rw [hd3]; rfl)) (by rw [hd3] <;> rfl)
      hz3 hdf3 himg3

/-- The cell loop from `.Lcl` (79) at cell `i` with `r` cells left, following `cellLoop`, to the
    result (183). -/
theorem loop_cl (hD : Dom E.P) (hz6 : z.zmm6 = vx E.A) (hnnt : 0 < nnt) (res : (Nat × Int) × St)
    (cont : ∀ (d' : MachineData) (i' : Nat), Cl E nnt i' res.1.2 res.1.1 d'.regs → d'.zmms = z → d'.df = df →
      E.Img res.2 d'.dmem → At 183 d' Q) :
    ∀ r i (mc : Int) j (s : St) (d : MachineData), i + r = nnt → Facts E.P nnt s → (∀ c < nnt, s.w3 c = 0) →
      cellLoop E.P nnt r i (j, mc) s = res → Cl E nnt i mc j d.regs → d.zmms = z → d.df = df →
      E.Img s d.dmem → At 79 d Q := by
  have hn := h.n_lt
  intro r
  induction r with
  | zero =>
    intro i mc j s d hir hF hw0 hres hC hz hdf himg
    have ht2 := hF.t2
    refine At.seq (blk_cl1 d i nnt (by omega) (by omega) hC.r13 hC.r12) ?_
    intro d1 hr1 hz1 hm1' hdf1
    rw [if_neg (by omega)]
    simp only [cellLoop] at hres
    subst hres
    exact cont d1 i (hC.keep _ (by rw [hr1])) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1']; exact himg)
  | succ r ih =>
    intro i mc j s d hir hF hw0 hres hC hz hdf himg
    have hm1 := hC.mc1
    have hm2 := hC.mc2
    have ht2 := hF.t2
    refine At.seq (blk_cl1 d i nnt (by omega) (by omega) hC.r13 hC.r12) ?_
    intro d1 hr1 hz1 hm1' hdf1
    rw [← hm1'] at himg
    rw [if_pos (by omega)]
    have hC1 := hC.keep d1.regs (by rw [hr1])
    refine At.seq (blk_cl2 d1 mc nnt hm1 (by omega) (by omega) hC1.r14 hC1.r12) ?_
    intro d2 hr2 hz2 hm2' hdf2
    rw [← hm2'] at himg
    have hC2 := hC1.keep d2.regs (by rw [hr2])
    simp only [cellLoop] at hres
    by_cases hge : (nnt : Int) ≤ mc
    · rw [if_neg (by omega)]
      rw [if_pos hge] at hres
      subst hres
      exact cont d2 i hC2 (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg
    · rw [if_pos (by omega)]
      rw [if_neg hge] at hres
      obtain ⟨⟨⟨j', mc'⟩, s'⟩, hcs⟩ : ∃ x, cellStep E.P i (j, mc) s = x := ⟨_, rfl⟩
      rw [hcs] at hres
      dsimp only at hres
      obtain ⟨w, hw⟩ := cellStep_snd E.P i (j, mc) s
      rw [hcs] at hw
      dsimp only at hw
      refine cell_body h z df Q nnt hD hz6 hnnt s hF hw0 i mc j (by omega) (by omega) _ hcs d2 hC2
        (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg ?_
      intro d3 hC3 hz3 hdf3 himg3 hw3
      exact ih (i + 1) mc' j' s' d3 (by omega) (by subst hw; exact ⟨hF.t2, hF.st, hF.sz, hF.gd⟩) hw3 hres hC3 hz3
        hdf3 himg3

end cl

end NautyVerified.Hybrid.BsAsm
