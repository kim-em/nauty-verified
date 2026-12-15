import Track4.Fn.T3Refine.TrivCell

/-!
# The trivial pass's in-chunk pieces with explicit posts (iteration 12)

Since the out-step run left `t3_refine` (`t3_rout`), the trivial pass is composed in the dense
program (`TrivD.lean`). Its pieces inside chunk054 (`t3Prog`) are stated here, under any layout,
with explicit postconditions:
* `tp_step` (`.Lt_part`, 141): load `lab[c1]`, test it; an in-step back to `.Lt_part` or on to
  `.Lt_parted` (155), or `.Lt_out`'s `jmp t3_rout` (`tA 155 + 4473`);
* `t_parted` (`.Lt_parted`, 155): `trivSplitE`'s bookkeeping, to `.Lt_cell` (the old
  `t_splitcell`'s second half);
* `tc_step` (`.Lt_cell`, `kTCell`): one listed cell, to `.Lmain` (the end), back to `.Lt_cell`
  (a singleton), or to `.Lt_part` (141, a nonsingleton cell, `c1 = cell1`, `c2 = cell2`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

variable [WellFormedLayout t3Prog]

/-- `tp_step`'s exits. -/
def TPPost (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (lab : Nat → Int) (c1 : Nat) (c2 : Int) (q : MachineState) : Prop :=
  (adj P.par v (lab c1).toNat = true ∧ ((c1 : Int) + 1 ≤ c2) ∧ q.pc = tA 141 ∧
      TvC t P v { s0 with lab := lab } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofNat 64 (c1 + 1) ∧
      q.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2) ∨
  (adj P.par v (lab c1).toNat = true ∧ c2 < (c1 : Int) + 1 ∧ q.pc = tA 155 ∧
      TvC t P v { s0 with lab := lab } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofNat 64 (c1 + 1) ∧
      q.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2) ∨
  (adj P.par v (lab c1).toNat = false ∧ q.pc = tA 155 + 4473 ∧
      TvC t P v { s0 with lab := lab } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofNat 64 c1 ∧
      q.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2 ∧
      q.data.regs.rcx.toBitVec = BitVec.ofNat 64 (lab c1).toNat)

set_option maxHeartbeats 2000000 in
/-- **`.Lt_part`** (141): one test of `lab[c1]`. -/
theorem tp_step (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (hF : Fx P) (hv : v < P.n) (hcell : cell2 < P.n)
    (lab : Nat → Int) (c1 : Nat) (c2 : Int) (d : MachineData)
    (hc : TvC t P v { s0 with lab := lab } fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2)
    (h2 : (c1 : Int) ≤ c2) (h3 : c2 ≤ cell2) (hl : TvLabOk P lab) :
    Eventually (step1 t3Prog.toExecutable) (TPPost t P v s0 fr cell1 cell2 next lab c1 c2)
      ⟨d, tA 141⟩ := by
  have hn := hF.nlt
  have hc1 : c1 < P.n := by omega
  have hL : (lab c1).toNat < P.n := by have := hl c1 hc1; omega
  refine tp_load t P v _ fr cell1 cell2 next d hn c1 hc1 hc hl hrsi
    (THide.mk fun d0 hc0 g1 g2 hrcx => ?_)
  refine tp_bits t P v _ fr cell1 cell2 next d0 hn _ hL hc0 hrcx
    (THide.mk fun d' hc' e1 e2 e3 hrax => ?_)
  refine tp_test t P v _ fr cell1 cell2 next d' hF hv c1 _ hL hc' (by rw [e1, g1]; exact hrsi)
    hrax (by rw [e3]; exact hrcx) (THide.mk fun hadj d'' hc'' e4 e5 => ?_)
    (THide.mk fun hadj d'' hc'' e4 e5 e6 => ?_)
  · refine tp_cmpA t P v _ fr cell1 cell2 next d'' hn (c1 + 1) c2 (by omega) (by omega)
      (by omega) hc'' e4 (by rw [e5, e2, g2, hrdx]) (THide.mk fun hlt d3 hc3 f1 f2 => ?_)
      (THide.mk fun hle d3 hc3 f1 f2 => ?_)
    · exact .done _ (Or.inr (Or.inl ⟨hadj, by omega, rfl, hc3, by rw [f1]; exact e4,
        by rw [f2, e5, e2, g2]; exact hrdx⟩))
    · exact .done _ (Or.inl ⟨hadj, by omega, rfl, hc3, by rw [f1]; exact e4,
        by rw [f2, e5, e2, g2]; exact hrdx⟩)
  · sym => kstep 1; tactic =>
    exact .done _ (Or.inr (Or.inr ⟨hadj, rfl,
      hc''.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      by rw [e4, e1, g1]; exact hrsi, by rw [e5, e2, g2]; exact hrdx,
      by rw [e6, e3]; exact hrcx⟩))

/-- `t_parted`'s exit: `.Lt_cell` with `trivSplitE`'s state and `prev`. -/
def TPartedPost (t : MachineData) (P : TP) (v : Nat) (r : St × Nat) (next : Int)
    (q : MachineState) : Prop :=
  q.pc = tA kTCell ∧ TvInv P r.1 ∧ r.2 < P.n ∧ ∃ fr' : SF → Int, TvB t P v r.1 fr' q.data ∧
    q.data.regs.r8.toBitVec = BitVec.ofInt 64 next ∧ q.data.regs.r11.toBitVec = BitVec.ofNat 64 r.2

set_option maxHeartbeats 2000000 in
/-- **`.Lt_parted`** (155): `split` left `c1 = c2 + 1`; `trivSplitE`'s bookkeeping, to
`.Lt_cell`. -/
theorem t_parted (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d1 : MachineData)
    (hF : Fx P) (hc12 : cell1 ≤ cell2) (hc2 : cell2 < P.n) (hnext : I32 next)
    (hinv : TvInv P s) (lab : Nat → Int) (c1 c2 : Int)
    (hfin : (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }).1.numcells < 2147483648)
    (hc1x : TvC t P v { s with lab := lab } fr cell1 cell2 next d1)
    (e1 : d1.regs.rsi.toBitVec = BitVec.ofInt 64 c1) (e2 : d1.regs.rdx.toBitVec = BitVec.ofInt 64 c2)
    (heq : c1 = c2 + 1) (hlo : (cell1 : Int) ≤ c1) (hhi : c2 ≤ cell2) (hlab : TvLabOk P lab) :
    Eventually (step1 t3Prog.toExecutable)
      (TPartedPost t P v (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }) next)
      ⟨d1, tA 155⟩ := by
  have hn := hF.nlt
  have hc1n : cell1 < P.n := by omega
  have hEnd : THide (TvInv P (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }).1 →
      (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }).2 < P.n →
      ∀ (fr' : SF → Int) (d' : MachineData),
      TvB t P v (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }).1 fr' d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next →
      d'.regs.r11.toBitVec =
        BitVec.ofNat 64 (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }).2 →
      Eventually (step1 t3Prog.toExecutable)
        (TPartedPost t P v (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }) next)
        ⟨d', tA kTCell⟩) :=
    THide.mk fun hi hp fr' d' hb h8 h11 => .done _ ⟨rfl, hi, hp, fr', hb, h8, h11⟩
  generalize TPartedPost t P v (trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab }) next = Q at hEnd ⊢
  refine tq_cond t P v _ fr cell1 cell2 next d1 hn hc1n hc2 c1 c2 ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ hc1x e1 e2 (THide.mk fun hno d2 hc2x e3 => ?_)
    (THide.mk fun hyes d2 hc2x e3 e4 => ?_)
  · have hr : trivSplitE P.par cell1 cell2 next c1 c2 { s with lab := lab } =
        ({ s with lab := lab }, cell1) := by
      rw [trivSplitE, if_neg hno]
    rw [hr] at hEnd
    refine tq_next t P v _ fr d2 hc2x.b (THide.mk fun d3 hb3 e5 e6 => ?_)
    exact hEnd.out (tinv_lab hinv hlab) hc1n fr d3 hb3 (by rw [e5]; exact hc2x.r10)
      (by rw [e6]; exact e3)
  · obtain ⟨c2n, rfl⟩ : ∃ k : Nat, c2 = k := ⟨c2.toNat, by omega⟩
    obtain ⟨c1n, rfl⟩ : ∃ k : Nat, c1 = k := ⟨c1.toNat, by omega⟩
    have hc1' : c1n < P.n := by omega
    have hc2' : c2n < P.n := by omega
    have hnc := tv_trivSplitE_nc_pos P.par cell1 cell2 next _ _ { s with lab := lab } hyes
    have hs1 : TvInv P { s with lab := lab } := tinv_lab hinv hlab
    have erdx : d2.regs.rdx.toBitVec = BitVec.ofNat 64 c2n := by
      rw [e4, e2, BitVec.ofInt_natCast]
    have ersi : d2.regs.rsi.toBitVec = BitVec.ofNat 64 c1n := by
      rw [e3, e1, BitVec.ofInt_natCast]
    refine tq_bump t P v { s with lab := lab } fr cell1 cell2 next d2 hn hF.levlt c2n hc2'
      hs1.scr.lc ⟨hs1.nc, by have h := hfin; rw [hnc] at h; exact h⟩ hc2x erdx (THide.mk fun d3 hc3 e5 e6 => ?_)
    refine tq_act1 t P v _ _ cell1 cell2 next d3 hn cell1 hc1n hc3 hc3.r8
      (THide.mk fun d4 hc4 e7 e8 hrbx hrax => ?_)
    refine tq_test t P v _ _ cell1 cell2 next d4 hF hc1n hc4 hrbx hrax
      (THide.mk fun hact d5 hc5 e9 e10 => ?_) (THide.mk fun hact d5 hc5 e9 e10 => ?_)
    · have hr : trivSplitE P.par cell1 cell2 next c1n c2n { s with lab := lab } =
          (tvLinkSE (tvAddS (tvBumpS P { s with lab := lab } c2n) c1n (c1n : Int) (cell2 : Int)) cell1
            cell2 c1n c2n next, c1n) := by
        have hact' : isElt s.active cell1 = true := hact
        simp only [trivSplitE, if_pos hyes, Int.toNat_natCast, hact', true_or, ↓reduceIte]
        rfl
      rw [hr] at hEnd
      exact t_add_c1 t P v _ _ cell1 cell2 next d5 hF hc1n hc2 c1n c2n hc1' hc2' (by omega)
        (by omega) hnext hc5 (by rw [e9, e7, e5]; exact ersi) (by rw [e10, e8, e6]; exact erdx)
        (THide.mk fun fr' d6 hb6 e11 e12 =>
          hEnd.out (tinv_link hn hF.levlt hs1 _ _ _ hc1' hc1n hc2 hc2' hnext) hc1' fr' d6 hb6 e11 e12)
    · have hact' : isElt s.active cell1 = false := hact
      refine tq_size t P v _ _ cell1 cell2 next d5 hn hc1n hc2 c1n c2n (by omega) (by omega) hc5
        (by rw [e9, e7, e5]; exact ersi) (by rw [e10, e8, e6]; exact erdx)
        (THide.mk fun hge d6 hc6 e11 e12 => ?_) (THide.mk fun hge d6 hc6 e11 e12 => ?_)
      · have hr : trivSplitE P.par cell1 cell2 next c1n c2n { s with lab := lab } =
            (tvLinkSE (tvAddS (tvBumpS P { s with lab := lab } c2n) c1n (c1n : Int) (cell2 : Int)) cell1
              cell2 c1n c2n next, c1n) := by
          simp only [trivSplitE, if_pos hyes, Int.toNat_natCast, hact', hge, or_true, ↓reduceIte]
          rfl
        rw [hr] at hEnd
        exact t_add_c1 t P v _ _ cell1 cell2 next d6 hF hc1n hc2 c1n c2n hc1' hc2' (by omega)
          (by omega) hnext hc6 (by rw [e11, e9, e7, e5]; exact ersi)
          (by rw [e12, e10, e8, e6]; exact erdx)
          (THide.mk fun fr' d7 hb7 e13 e14 =>
            hEnd.out (tinv_link hn hF.levlt hs1 _ _ _ hc1' hc1n hc2 hc2' hnext) hc1' fr' d7 hb7 e13 e14)
      · have hr : trivSplitE P.par cell1 cell2 next c1n c2n { s with lab := lab } =
            (tvLinkSE (tvAddS (tvBumpS P { s with lab := lab } c2n) cell1 (c2n : Int) (cell1 : Int)) cell1
              cell2 c1n c2n next, c1n) := by
          simp only [trivSplitE, if_pos hyes, Int.toNat_natCast, hact', hge, Bool.false_eq_true,
            false_or, ↓reduceIte]
          rfl
        rw [hr] at hEnd
        exact t_add_cell1 t P v _ _ cell1 cell2 next d6 hF hc1n hc2 c1n c2n hc1' hc2' (by omega)
          (by omega) hnext hc6
          (by rw [e11, e9, e7, e5]; exact ersi) (by rw [e12, e10, e8, e6]; exact erdx)
          (THide.mk fun fr' d7 hb7 e13 e14 =>
            hEnd.out (tinv_link hn hF.levlt hs1 _ _ _ hc1' hc1n hc2 hc2' hnext) hc1' fr' d7 hb7 e13 e14)

end Track3.Refine
