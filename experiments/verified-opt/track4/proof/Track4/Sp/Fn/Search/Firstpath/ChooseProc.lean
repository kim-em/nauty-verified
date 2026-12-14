import Track4.Sp.Fn.Search.Firstpath.ChooseCall
import Track4.Sp.Fn.Search.Firstpath.Choose2
import Track4.Sp.Fn.Search.Firstpath.ChoosePure
import NautyVerified.Spec.Fmptn

/-!
# `firstpathnode0`: the target cell (index 58 to 89)

`choose_proc`: from `AtCode` (index 58), `tc = -1`; below `n` cells the `maketargetcell` call
(`seg_c1`, `mtc_call`, `seg_c2`); at `L403123` (index 89, `AtChoose`) the state is HexGraphIso's
`chooseTarget true` up to `firsttc[level]` (stored by `seg_hook`).
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)

/-- The frame slots other than `tcsz`, `tc`. -/
abbrev FP.rest2 : List FP := (FP.all.erase .tcsz).erase .tc

theorem frame2 (a : BitVec 64) (b : FP → Int) :
    (frameR a).At b = cell 4 (a + 64#64) (b .tcsz) ⋆ (cell 4 (a + 68#64) (b .tc) ⋆
      (frameR a).cells FP.rest2 b) := by
  rw [Region.At, show (frameR a).all = FP.all from rfl,
    (frameR a).cells_focus b (f := .tcsz) (show FP.tcsz ∈ FP.all by decide)
      (show FP.all.Nodup by decide),
    (frameR a).cells_focus b (f := .tc) (show FP.tc ∈ FP.all.erase .tcsz by decide)
      (show (FP.all.erase .tcsz).Nodup by decide)]
  rfl

theorem rest2_congr (a : BitVec 64) (b : FP → Int) (x y : Int) :
    (frameR a).cells FP.rest2 (setF (setF b .tcsz x) .tc y) = (frameR a).cells FP.rest2 b :=
  Region.cells_congr _ fun f hf => by
    have h1 : f ≠ .tcsz ∧ f ≠ .tc := by revert f; decide
    rw [setF_ne _ _ h1.2, setF_ne _ _ h1.1]

/-- Below `n` cells, `maketargetcell` (hint `-1`) finds a cell inside the partition. -/
theorem mtc_bounds {n : Nat} {ctx : Hex.SparseGraph n} {level nc : Nat} {st : Search n}
    (hp : Track4.Sp.NautyState.PartFacts n level nc st) (h1 : 1 ≤ level) (hlt : nc < n) :
    (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level 100 (-1)).1 < n ∧
      (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level 100 (-1)).2.2 ≤ n ∧
      ∃ x < n, level < st.ptn[x]! := by
  obtain ⟨x, hx, hgt⟩ := exists_gt_of_bcount (hp.count ▸ hlt)
  have hlast : st.ptn[n - 1]! ≤ level := Nat.le_trans hp.ptnLast h1
  have ht := sparse_targetcell_lt ctx st.lab st.ptn level 100 (-1)
    (sp_lab_perm hp.labSize hp.labSurj) hp.ptnSize hlast (hp.count ▸ hlt)
  simp only [Track4.Sp.Hx.maketargetcell, Track4.Sp.Hx.targetcell]
  generalize Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph ctx) st.lab st.ptn level 100 (-1) = i at ht ⊢
  have hi1 : i + 1 < n := by
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact h
    · have : i = n - 1 := by omega
      subst this; omega
  have hc := NautyVerified.Spec.cellEnd_spec hp.ptnSize hi1 hlast
  exact ⟨ht.1, by omega, x, hx, hgt⟩

theorem rcx_level {x : UInt64} {c : BitVec 64} (hc : c = BitVec.setWidth 64 (BitVec.ofNat 32 x.toNat)) :
    c.setWidth 32 = x.toBitVec.setWidth 32 := by
  subst hc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat]
  omega

/-- The cell count after `refine`. -/
abbrev ncvOf {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) : Nat :=
  (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc).numcells

/-- HexGraphIso's `chooseTarget true` at the node. -/
abbrev ctOf {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Int × VSet n × Nat × Search n :=
  Track4.Sp.Hx.chooseTarget true ctx 100 level (ncvOf ctx level nc st) (st3 ctx level nc st)

/-- At `L403123` (index 89): the target cell is chosen (`ct`); the statics hold `st4`, which
is `ct`'s state but for `firsttc[level]`. Below `n` cells the slot `tcsz` holds the cell's size
and the node's target cell its words. -/
def AtChoose (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (st4 : Search n)
    (ct : Int × VSet n × Nat × Search n), ct = ctOf ctx level nc st ∧
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx st4 pre nsp chain ⋆ (Heap ⋆ Z)) s ∧ Saved E b ∧
    b .nc = ncvOf ctx level nc st ∧ b .tcThis = nd.1.toInt ∧ b .v08 = ((2 * level : Nat) : Int) ∧
    b .tc = ct.1 ∧ { st4 with firsttc := st4.firsttc.set! level ct.1 } = ct.2.2.2 ∧
    (ncvOf ctx level nc st ≠ n →
      b .tcsz = ct.2.2.1 ∧ ∃ tw, SetRep tw S.M ct.2.1 ∧ nd.2.2 = words tw) ∧
    -1 ≤ ct.1 ∧ ct.1 < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r13 = E.t.regs.rdi ∧ s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 level ∧ s.regs.r12 = E.t.regs.r12 ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofInt 32 ct.1 ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n

set_option maxHeartbeats 4000000 in
/-- **The target cell** (index 58 to 89). -/
theorem choose_proc {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 520 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hpf : Track4.Sp.NautyState.PartFacts n level (ncvOf ctx level nc st) (st3 ctx level nc st))
    (hA : AtCode E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', AtChoose E S ctx st pre nsp chain0 level nc Z s' → Tabs s' →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s', (letI := chunk020_layout; chunk020.toExecutable.addrOf 89)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 58)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hrsp, hdf, hr15, hr13, hr14,
    hrbx, hrbp, hr12⟩ := hA
  have hmem : nd ∈ chain := List.mem_of_getElem? hnd
  have hncn : ncvOf ctx level nc st ≤ n := hpf.numcellsLe
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx (st3 ctx level nc st) pre nsp chain ⋆
        (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hn0 := hS.n0
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run020 (seg_c0 E b s S ctx (st3 ctx level nc st) pre nsp chain (ncvOf ctx level nc st)
    (Heap ⋆ Z) hrsp hbnc hncn hB) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrbx1, hrbp1, hr121, hr131, hr141, hr151, hr91, hrcx1, hB1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hr91 hrcx1 hB1 hT1
  subst hpc1
  by_cases hn : ncvOf ctx level nc st = n
  · rw [ite_cond_eq_true _ _ (eq_true hn)]
    refine hk s1 ⟨setF b .tc (-1), chain, nd, st3 ctx level nc st,
      (-1, VSet.empty, 0, { st3 ctx level nc st with
        firsttc := (st3 ctx level nc st).firsttc.set! level (-1) }),
      by simp only [ctOf]; rw [hn]; exact (chooseTarget_true_eq ctx 100 level _).symm,
      hnd, hok, htake, hB1, hsv.set _ (by decide),
      by rw [setF_ne _ _ (by decide)]; exact hbnc, by rw [setF_ne _ _ (by decide)]; exact hbtc,
      by rw [setF_ne _ _ (by decide)]; exact hbv8, setF_self _ _ _, rfl, fun h => absurd hn h,
      Int.le_refl _, by simp only; omega, hrsp1, by rw [hdf1, hdf], by rw [hr151]; exact hr15,
      by rw [hr131]; exact hr13, by rw [hr141]; exact hr14, by rw [hrbx1]; exact hrbx,
      by rw [hrbp1]; exact hrbp, by rw [hr121]; exact hr12, hr91, hrcx1⟩ hT1
  · rw [ite_cond_eq_false _ _ (eq_false hn)]
    have hlt : ncvOf ctx level nc st < n := Nat.lt_of_le_of_ne hncn hn
    obtain ⟨hmt1, hmt2, hx⟩ := mtc_bounds (ctx := ctx) hpf hl1 hlt
    obtain ⟨vs, hmA⟩ := body_area64 E (setF b .tc (-1)) hED hED' hB1
    refine run020 (seg_c1 E (setF b .tc (-1)) s1 S ctx (st3 ctx level nc st) pre nsp chain
      (Heap ⋆ Z) vs hrsp1 hrcx1 hmA) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hrsp2, hrdi2, hrsi2, hrdx2, hrcx2, hr82, hr92, hrbp2, hrbx2, hr122,
      hr132, hr142, hr152, hdf2, vs', -, h0, h1, h2, h3, h4, h5, h6, hm2⟩ hT2
    simp only at hpc2 hrsp2 hrdi2 hrsi2 hrdx2 hrcx2 hr82 hr92 hrbp2 hrbx2 hr122
    simp only at hr132 hr142 hr152 hdf2 hm2 hT2
    subst hpc2
    show Eventually (Proc.step sparseImage) G (⟨⟨s2, mret + 12066⟩, os, none⟩ : Proc)
    rw [mtc_target]
    rw [frame2] at hm2
    have hm2' : s2.dmem =⋆ RetCell mret s2.regs.rsp.toBitVec ⋆
        (NautyStatics S ctx (st3 ctx level nc st) pre nsp chain ⋆
        (CellsAt 8 (s2.regs.rsp.toBitVec + 8) vs' 8 ⋆ (Reserve 312 s2.regs.rsp.toBitVec ⋆
          (cell 4 (E.a + 64#64) (setF b .tc (-1) .tcsz) ⋆ (cell 4 (E.a + 68#64) (setF b .tc (-1) .tc) ⋆
            (Heap ⋆ ((frameR E.a).cells FP.rest2 (setF b .tc (-1)) ⋆ (Low E 64 312 ⋆ Z)))))))) := by
      rw [hrsp2, show E.a - BitVec.ofNat 64 72 + 8 = E.a - BitVec.ofNat 64 64 by bv_omega]
      exact fp_conv (by ac_rfl) hm2
    refine mtc_call hD S ctx (st3 ctx level nc st) pre nsp chain (level - 1) nd hnd level (E.a + 64#64)
      (E.a + 68#64) _ _ vs' _ mret os s2 G ?_ (by rw [hdf2, hdf1, hdf]) hm2' h0 h1 h2 h3 h4 h5 h6
      hrdi2 (by rw [hrsi2, hr131, hr13]; exact hrdi) (by rw [hrdx2, hr141, hr14]; exact hrsi)
      (by rw [rcx_level hrcx2, hrbx1, hrbx, hrdx]) (by rw [hr82, hr151]; exact hr15) hr92 hT2 hl1 hln
      hx (hok nd hmem).2 ?_
    · rw [hrsp2]; simp only [Env.a]; bv_omega
    intro os' s3 hos hrsp3 hdf3 hsv3 hT3 tw' hrep hm3
    subst hos
    obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv3
    generalize hmt : Track4.Sp.Hx.maketargetcell ctx (st3 ctx level nc st).lab
      (st3 ctx level nc st).ptn level 100 (-1) = mt at hm3 hrep hmt1 hmt2
    have hB3 : Body E (setF (setF (setF b .tc (-1)) .tcsz mt.2.2) .tc mt.1)
        (NautyStatics S ctx (st3 ctx level nc st) pre nsp (chain.set (level - 1) (nd.1, nd.2.1, words tw'))
          ⋆ (Heap ⋆ Z)) s3 := by
      show s3.dmem =⋆ (frameR E.a).At _ ⋆ (Outer E ⋆ _)
      rw [body_call E 64 312 (by omega) hED', frame2, rest2_congr, setF_self,
        setF_ne _ _ (by decide), setF_self, show (64 : Nat) + 8 = 72 from rfl]
      rw [hrsp2, show E.a - BitVec.ofNat 64 72 + 8 = E.a - BitVec.ofNat 64 64 by bv_omega] at hm3
      exact fp_conv (by ac_rfl) hm3
    refine run020 (seg_c2 E _ s3 S ctx (st3 ctx level nc st) pre nsp _ mt.2.2 mt.1 (Heap ⋆ Z)
      (by rw [hrsp3, hrsp2]; bv_omega) (by rw [setF_ne _ _ (by decide), setF_self]) hmt2
      (setF_self _ _ _) hmt1 hB3) hT3 ?_
    rintro ⟨s4, pc4⟩ ⟨hpc4, hrsp4, hdf4, hrbx4, hrbp4, hr124, hr134, hr144, hr154, hr94, hrcx4, hB4⟩ hT4
    simp only at hpc4 hrsp4 hdf4 hrbx4 hrbp4 hr124 hr134
    simp only at hr144 hr154 hr94 hrcx4 hB4 hT4
    subst hpc4
    have hlen : level - 1 < chain.length := (List.getElem?_eq_some_iff.1 hnd).1
    refine hk s4 ⟨_, chain.set (level - 1) (nd.1, nd.2.1, words tw'), (nd.1, nd.2.1, words tw'),
      { st3 ctx level nc st with tctotal := (st3 ctx level nc st).tctotal + mt.2.2 },
      ((mt.1 : Int), mt.2.1, mt.2.2, { st3 ctx level nc st with
        tctotal := (st3 ctx level nc st).tctotal + mt.2.2,
        firsttc := (st3 ctx level nc st).firsttc.set! level (mt.1 : Int) }),
      by simp only [ctOf]; rw [chooseTarget_true_ne ctx 100 level _ _ hn, hmt],
      List.getElem?_set_self hlen, ?_, (List.take_set_of_le (Nat.le_refl _)).trans htake, hB4,
      (hsv.set _ (by decide)).set _ (by decide) |>.set _ (by decide),
      by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbnc,
      by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbtc,
      by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbv8,
      setF_self _ _ _, rfl,
      fun _ => ⟨by rw [setF_ne _ _ (by decide), setF_self], tw', hrep, rfl⟩,
      by simp only; omega, by simp only; omega, hrsp4, by rw [hdf4, hdf3],
      by rw [hr154, s15, hr152, hr151]; exact hr15, by rw [hr134, s13, hr132, hr131]; exact hr13,
      by rw [hr144, s14, hr142, hr141]; exact hr14, by rw [hrbx4, sbx, hrbx2, hrbx1]; exact hrbx,
      by rw [hrbp4, sbp, hrbp2, hrbp1]; exact hrbp, by rw [hr124, s12, hr122, hr121]; exact hr12,
      hr94, hrcx4⟩ hT4
    intro x hx'
    rcases List.mem_or_eq_of_mem_set hx' with h | h
    · exact hok x h
    · subst h; exact hok nd hmem

end Track4.Sp.Search.Firstpath
