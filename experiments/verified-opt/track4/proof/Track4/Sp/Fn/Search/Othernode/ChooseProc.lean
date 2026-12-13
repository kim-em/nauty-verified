import Track4.Sp.Fn.Search.Othernode.ChooseT
import Track4.Sp.Fn.Search.Othernode.ChooseH
import Track4.Sp.Fn.Search.Othernode.CompareProc
import Track4.Sp.Fn.Search.Firstpath.ChooseProc

/-!
# `othernode0`: `chooseTarget false` in the process (index 76 to 442 / 109)

* Pure: `chooseTarget_false_no`, `chooseTarget_false_unh`, `chooseTarget_false_h`, `omtc_bounds`.
* `OChosen`: the node after `chooseTarget false` (`ct`).
* `ounh_proc` (540 to 83, the unhinted call), `ohint_proc` (607 to 83, the hinted call),
  `otail_proc` (83 to 442 or 109: `usernodeproc = 0`, then the `eqlev_first == level` test).
* `ochoose_proc`: `OAtC` (76) to `OChosen` at `L4028e0` (442) if `eqlev_first == level`, else at
  `L4023a3` (109).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Hx (chooseTarget maketargetcell)
open NautyVerified.Spec (SetRep)
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv st2 mtc_call' rcx_level ncvOf)

variable {n : Nat}

theorem chooseTarget_false_no (ctx : Hex.SparseGraph n) (tl level nc : Nat) (st : Search n)
    (h : ¬ (nc < n ∧ (st.eqlevFirst = level ∨ 0 ≤ st.compCanon))) :
    chooseTarget false ctx tl level nc st = (-1, VSet.empty, 0, st) := by
  unfold chooseTarget
  have : (decide (nc < n) && (st.eqlevFirst == level || decide (st.compCanon ≥ 0))) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  simp [Id.run, this]
  try rfl

theorem chooseTarget_false_unh (ctx : Hex.SparseGraph n) (tl level nc : Nat) (st : Search n)
    (hnc : nc < n) (hc : 0 ≤ st.compCanon) :
    chooseTarget false ctx tl level nc st =
      (((maketargetcell ctx st.lab st.ptn level tl (-1)).1 : Int),
        (maketargetcell ctx st.lab st.ptn level tl (-1)).2.1,
        (maketargetcell ctx st.lab st.ptn level tl (-1)).2.2,
        { st with tctotal := st.tctotal + (maketargetcell ctx st.lab st.ptn level tl (-1)).2.2 }) := by
  unfold chooseTarget
  have hn : ¬ st.compCanon < 0 := by omega
  simp [Id.run, hnc, hc, hn]
  try rfl

set_option maxRecDepth 20000 in
theorem chooseTarget_false_h (ctx : Hex.SparseGraph n) (tl level nc : Nat) (st : Search n)
    (hnc : nc < n) (he : st.eqlevFirst = level) (hc : st.compCanon < 0) :
    chooseTarget false ctx tl level nc st =
      (((maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).1 : Int),
        (maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).2.1,
        (maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).2.2,
        { (if st.firsttc[level]! = ((maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).1 : Int)
            then st else { st with eqlevFirst := level - 1 }) with
          tctotal := st.tctotal +
            (maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).2.2 }) := by
  unfold chooseTarget
  by_cases hq : st.firsttc[level]! =
      ((maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).1 : Int)
  · rw [if_pos hq]
    have c1 : (decide (nc < n) && (st.eqlevFirst == level || decide (st.compCanon ≥ 0))) = true := by
      rw [he, beq_self_eq_true, Bool.true_or, Bool.and_true]; exact decide_eq_true hnc
    have c2 : (!false && decide (st.compCanon < 0)) = true := by
      rw [Bool.not_false, Bool.true_and]; exact decide_eq_true hc
    have c3 : (Int.ofNat (maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).1 !=
        st.firsttc[level]!) = false := by
      rw [bne_eq_false_iff_eq]; exact hq.symm
    simp only [Id.run, Bool.false_eq_true, ite_false, c1, ite_true, c2, c3, Bool.and_false]
    rfl
  · have hq' : ¬ ((maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).1 : Int) = st.firsttc[level]! :=
      fun e => hq e.symm
    rw [if_neg hq]
    have c1 : (decide (nc < n) && (st.eqlevFirst == level || decide (st.compCanon ≥ 0))) = true := by
      rw [he, beq_self_eq_true, Bool.true_or, Bool.and_true]; exact decide_eq_true hnc
    have c2 : (!false && decide (st.compCanon < 0)) = true := by
      rw [Bool.not_false, Bool.true_and]; exact decide_eq_true hc
    have c3 : (Int.ofNat (maketargetcell ctx st.lab st.ptn level tl st.firsttc[level]!).1 !=
        st.firsttc[level]!) = true := by
      rw [bne_iff_ne]; exact hq'
    simp only [Id.run, Bool.false_eq_true, ite_false, c1, ite_true, c2, c3, Bool.and_self]
    rfl

/-- `mtc_bounds` for any hint below `n`. -/
theorem omtc_bounds {ctx : Hex.SparseGraph n} {level nc : Nat} {st : Search n} (hint : Int)
    (hh : hint < n)
    (hp : Track4.Sp.NautyState.PartFacts n level nc st) (h1 : 1 ≤ level) (hlt : nc < n) :
    (maketargetcell ctx st.lab st.ptn level 100 hint).1 < n ∧
      (maketargetcell ctx st.lab st.ptn level 100 hint).2.2 ≤ n ∧
      ∃ x < n, level < st.ptn[x]! := by
  obtain ⟨x, hx, hgt⟩ := Track4.Sp.NautyState.exists_gt_of_bcount (hp.count ▸ hlt)
  have hlast : st.ptn[n - 1]! ≤ level := Nat.le_trans hp.ptnLast h1
  have ht := sparse_targetcell_lt ctx st.lab st.ptn level 100 hint
    (sp_lab_perm hp.labSize hp.labSurj) hp.ptnSize hlast (hp.count ▸ hlt)
  simp only [maketargetcell, Track4.Sp.Hx.targetcell]
  generalize Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph ctx) st.lab st.ptn level 100 hint = i at ht ⊢
  have hi1 : i + 1 < n := by
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact h
    · have : i = n - 1 := by omega
      subst this; omega
  have hc := NautyVerified.Spec.cellEnd_spec hp.ptnSize hi1 hlast
  exact ⟨ht.1, by omega, x, hx, hgt⟩


/-! ## The frame slots `maketargetcell` writes -/

/-- The frame slots other than `tcsz`, `tc`. -/
abbrev OP.rest2 : List OP := (OP.all.erase .tcsz).erase .tc

theorem oframe2 (a : BitVec 64) (b : OP → Int) :
    (oframeR a).At b = cell 4 (a + 64#64) (b .tcsz) ⋆ (cell 4 (a + 68#64) (b .tc) ⋆
      (oframeR a).cells OP.rest2 b) := by
  rw [Region.At, show (oframeR a).all = OP.all from rfl,
    (oframeR a).cells_focus b (f := .tcsz) (show OP.tcsz ∈ OP.all by decide)
      (show OP.all.Nodup by decide),
    (oframeR a).cells_focus b (f := .tc) (show OP.tc ∈ OP.all.erase .tcsz by decide)
      (show (OP.all.erase .tcsz).Nodup by decide)]
  rfl

theorem orest2_congr (a : BitVec 64) (b : OP → Int) (x y : Int) :
    (oframeR a).cells OP.rest2 (setF (setF b .tcsz x) .tc y) = (oframeR a).cells OP.rest2 b :=
  Region.cells_congr _ fun f hf => by
    have h1 : f ≠ .tcsz ∧ f ≠ .tc := by revert f; decide
    rw [setF_ne _ _ h1.2, setF_ne _ _ h1.1]

/-! ## The states -/

/-- At `L402a85` (540) or `L402b8c` (607): before a `maketargetcell` call. The statics hold
`st`; `code` the refinement code (`eax`), `nc` the cell count (slot `nc`, `r9d = n`). -/
def OAtM (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = nc ∧ b .code = code ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
    s.regs.r14.toBitVec = nd.1 ∧ s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r15 = 0 ∧
    s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n

theorem OAtM.congr {E : Env} {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain0 : List TcNode} {level nc code : Nat} {Z : Mem 64 → Prop}
    {s s' : MachineData} (h : OAtM E S ctx st pre nsp chain0 level nc code Z s)
    (hd : s'.dmem = s.dmem) (hrsp : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = s.df)
    (hrax : s'.regs.rax = s.regs.rax) (hrbx : s'.regs.rbx = s.regs.rbx)
    (hrbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (h9 : s'.regs.r9 = s.regs.r9) :
    OAtM E S ctx st pre nsp chain0 level nc code Z s' := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hr, hf, r14, r13, r15, r12, rbp,
    rbx, rax, r9⟩ := h
  refine ⟨b, chain, nd, hnd, hok, htake, ?_, hsv, hbnc, hbc, hret, by rw [hrsp]; exact hr,
    by rw [hdf]; exact hf, by rw [h14]; exact r14, by rw [h13]; exact r13, by rw [h15]; exact r15,
    by rw [h12]; exact r12, by rw [hrbp]; exact rbp, by rw [hrbx]; exact rbx,
    by rw [hrax]; exact rax, by rw [h9]; exact r9⟩
  unfold OBody; rw [hd]; exact hB

/-- After `chooseTarget false` (`ct`): the slot `tc` holds `ct.1`, and when a cell was chosen,
the slot `tcsz` its size and the node's target cell its words. -/
def OChosen (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre nsp : Bool)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx ct.2.2.2 pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = nc ∧ b .code = code ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧ b .tc = ct.1 ∧
    (ct.1 ≠ -1 → b .tcsz = ct.2.2.1 ∧ ∃ tw, SetRep tw S.M ct.2.1 ∧ nd.2.2 = words tw) ∧
    -1 ≤ ct.1 ∧ ct.1 < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
    s.regs.r14.toBitVec = nd.1 ∧ s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r15 = 0 ∧
    s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 nc

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- Index 83 to 442 / 109: `usernodeproc = 0` (the call at `0x4023cd` is not reached), then
`eqlev_first == level`. -/
theorem otail_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre nsp : Bool)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hlv : level < 2 ^ 31) (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hA : OChosen E S ctx pre nsp chain0 level nc code Z ct s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code) (hT : Tabs s)
    (hk : ∀ s', OChosen E S ctx pre nsp chain0 level nc code Z ct s' →
      (ct.2.2.2.eqlevFirst = level → s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code) →
      Tabs s' → Eventually (Proc.step sparseImage) G
        ⟨⟨s', if ct.2.2.2.eqlevFirst = level then chunk019.toExecutable.addrOf 442
          else chunk019.toExecutable.addrOf 109⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 83⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hbtc, htcsz, htc1, htc2, hrsp,
    hdf, hr14, hr13, hr15, hr12, hrbp, hrbx, hr8⟩ := hA
  have hm : s.dmem =⋆ NautyStatics S ctx ct.2.2.2 pre nsp chain ⋆
      (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  refine run019 (oseg_t1 s S ctx _ pre nsp chain _ hm) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrsi1, hrcx1, hrax1, hrdx1, hrbx1, hrbp1, hr81, hr91,
    hr121, hr131, hr141, hr151⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrax1 hrbx1 hrbp1 hr81 hr121 hr131 hr141 hr151 hT1
  subst hpc1
  refine run019 (oseg_t5 s1 S ctx _ pre nsp chain _ level hlv
    (by rw [hrbx1, hrbx, hrdx]) (by rw [hdm1]; exact hm)) hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hdm2, hrsp2, hdf2, hrbx2, hrbp2, -, -, -, -, hr82, -, hr122, hr132,
    hr142, hr152, hrax2⟩ hT2
  simp only at hpc2 hdm2 hrsp2 hdf2 hrbx2 hrbp2 hr82 hr122 hr132 hr142 hr152 hrax2 hT2
  subst hpc2
  refine hk s2 ⟨b, chain, nd, hnd, hok, htake, ?_, hsv, hbnc, hbc, hret, hbtc, htcsz, htc1, htc2,
    by rw [hrsp2, hrsp1]; exact hrsp, by rw [hdf2, hdf1]; exact hdf,
    by rw [hr142, hr141]; exact hr14, by rw [hr132, hr131]; exact hr13,
    by rw [hr152, hr151]; exact hr15, by rw [hr122, hr121]; exact hr12,
    by rw [hrbp2, hrbp1]; exact hrbp, by rw [hrbx2, hrbx1]; exact hrbx,
    by rw [hr82, hr81]; exact hr8⟩ (fun h => by rw [hrax2 h, hrax1]; exact hrax) hT2
  unfold OBody; rw [hdm2, hdm1]; exact hB

set_option maxHeartbeats 4000000 in
/-- **The unhinted `maketargetcell` call** (540 to 83): hint `-1`, then `tctotal += size`. -/
theorem ounh_proc {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 520 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hl1 : 1 ≤ level) (hln : level ≤ n) (hnc : nc < n)
    (hpf : Track4.Sp.NautyState.PartFacts n level nc st)
    (hA : OAtM E S ctx st pre nsp chain0 level nc code Z s) (hT : Tabs s)
    (hk : ∀ s', OChosen E S ctx pre nsp chain0 level nc code Z
      (((maketargetcell ctx st.lab st.ptn level 100 (-1)).1 : Int),
        (maketargetcell ctx st.lab st.ptn level 100 (-1)).2.1,
        (maketargetcell ctx st.lab st.ptn level 100 (-1)).2.2,
        { st with tctotal := st.tctotal + (maketargetcell ctx st.lab st.ptn level 100 (-1)).2.2 }) s' →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 83⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 540⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hrsp, hdf, hr14, hr13, hr15,
    hr12, hrbp, hrbx, hrax, hr9⟩ := hA
  have hmem : nd ∈ chain := List.mem_of_getElem? hnd
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  obtain ⟨hmt1, hmt2, hx⟩ := omtc_bounds (ctx := ctx) (-1) (by omega) hpf hl1 hnc
  refine run019 (oseg_u0 E b s S ctx st pre nsp chain (Heap ⋆ Z) hrsp hB) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, ⟨x, hx1, hB1⟩, hrdx1, hrsp1, hdf1, -, hrax1, hrbx1, hrbp1, -, hr91,
    hr121, hr131, hr141, hr151⟩ hT1
  simp only at hpc1 hB1 hrdx1 hrsp1 hdf1 hrax1 hrbx1 hrbp1 hr91 hr121 hr131 hr141 hr151 hT1
  subst hpc1
  obtain ⟨vs, hmA⟩ := obody_area64 E _ hED hED' hB1
  refine run019 (oseg_u1 E _ s1 S ctx st pre nsp chain (Heap ⋆ Z) vs (by rw [hrsp1]; exact hrsp)
    (by rw [hr91]; exact hr9) hrdx1 hmA) hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hrsp2, hrdi2, hrsi2, hrdx2, hrcx2, hr82, hr92, hrbp2, hrbx2, hr122,
    hr132, hr142, hr152, hdf2, vs', -, h0, h1, h2, h3, h4, h5, h6, hm2⟩ hT2
  simp only at hpc2 hrsp2 hrdi2 hrsi2 hrdx2 hrcx2 hr82 hr92 hrbp2 hrbx2 hr122
  simp only at hr132 hr142 hr152 hdf2 hm2 hT2
  subst hpc2
  show Eventually (Proc.step sparseImage) G (⟨⟨s2, omret + 13647⟩, os, none⟩ : Proc)
  rw [omtc_target]
  rw [oframe2] at hm2
  have hm2' : s2.dmem =⋆ RetCell omret s2.regs.rsp.toBitVec ⋆
      (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (s2.regs.rsp.toBitVec + 8) vs' 8 ⋆ (Reserve 312 s2.regs.rsp.toBitVec ⋆
        (cell 4 (E.a + 64#64) (setF b .v08 (lo4 x (b .v08)) .tcsz) ⋆
          (cell 4 (E.a + 68#64) (setF b .v08 (lo4 x (b .v08)) .tc) ⋆
          (Heap ⋆ ((oframeR E.a).cells OP.rest2 (setF b .v08 (lo4 x (b .v08))) ⋆
            (Low E 64 312 ⋆ Z)))))))) := by
    rw [hrsp2, show E.a - BitVec.ofNat 64 72 + 8 = E.a - BitVec.ofNat 64 64 by bv_omega]
    exact fp_conv (by ac_rfl) hm2
  refine mtc_call' hD S ctx st pre nsp chain (level - 1) nd hnd level 100 (-1) (E.a + 64#64)
    (E.a + 68#64) _ _ vs' _ omret os s2 G ?_ (by rw [hdf2, hdf1, hdf]) hm2' h0 h1 h2 h3 h4 h5 h6
    hrdi2 (by rw [hrsi2, hr121, hr12]; exact hrdi) (by rw [hrdx2, hrbp1, hrbp]; exact hrsi)
    (by rw [rcx_level hrcx2, hrbx1, hrbx, hrdx]) (by rw [hr82, hr131]; exact hr13) hr92 hT2 hl1 hln
    hx (hok nd hmem).2 (by decide) (by decide) (by omega) ?_
  · rw [hrsp2]; simp only [Env.a]; bv_omega
  intro os' s3 hos hrsp3 hdf3 hsv3 hT3 tw' hrep hm3
  subst hos
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv3
  generalize hmt : maketargetcell ctx st.lab st.ptn level 100 (-1) = mt at hm3 hrep hmt1 hmt2 hk
  have hB3 : OBody E (setF (setF (setF b .v08 (lo4 x (b .v08))) .tcsz mt.2.2) .tc mt.1)
      (NautyStatics S ctx st pre nsp (chain.set (level - 1) (nd.1, nd.2.1, words tw'))
        ⋆ (Heap ⋆ Z)) s3 := by
    show s3.dmem =⋆ (oframeR E.a).At _ ⋆ (Outer E ⋆ _)
    rw [obody_call E 64 312 (by omega) hED', oframe2, orest2_congr, setF_self,
      setF_ne _ _ (by decide), setF_self, show (64 : Nat) + 8 = 72 from rfl]
    rw [hrsp2, show E.a - BitVec.ofNat 64 72 + 8 = E.a - BitVec.ofNat 64 64 by bv_omega] at hm3
    exact fp_conv (by ac_rfl) hm3
  refine run019 (oseg_ru E _ _ s3 (by rw [hrsp3, hrsp2]; bv_omega) hB3) hT3 ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, hdm4, hrsp4, hdf4, hrax4, hrbx4, hrbp4, hr124, hr134, hr144, hr154⟩ hT4
  simp only at hpc4 hdm4 hrsp4 hdf4 hrax4 hrbx4 hrbp4 hr124 hr134 hr144 hr154 hT4
  subst hpc4
  have hB4 : OBody E (setF (setF (setF b .v08 (lo4 x (b .v08))) .tcsz mt.2.2) .tc mt.1)
      (NautyStatics S ctx st pre nsp (chain.set (level - 1) (nd.1, nd.2.1, words tw'))
        ⋆ (Heap ⋆ Z)) s4 := by
    unfold OBody; rw [hdm4]; exact hB3
  refine run019 (oseg_tct E _ s4 S ctx st pre nsp _ mt.2.2 (Heap ⋆ Z) hrsp4
    (by rw [setF_ne _ _ (by decide), setF_self]) hmt2 hB4) hT4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hB5, hr85, hrsp5, hdf5, hrax5, hrbx5, hrbp5, hr125, hr135, hr145, hr155⟩
    hT5
  simp only at hpc5 hB5 hr85 hrsp5 hdf5 hrax5 hrbx5 hrbp5 hr125 hr135 hr145 hr155 hT5
  subst hpc5
  have hlen : level - 1 < chain.length := (List.getElem?_eq_some_iff.1 hnd).1
  refine hk s5 ⟨_, chain.set (level - 1) (nd.1, nd.2.1, words tw'), (nd.1, nd.2.1, words tw'),
    List.getElem?_set_self hlen, ?_, (List.take_set_of_le (Nat.le_refl _)).trans htake, hB5,
    ((hsv.set _ (by decide)).set _ (by decide)).set _ (by decide),
    by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbnc,
    by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbc,
    by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hret,
    setF_self _ _ _,
    fun _ => ⟨by rw [setF_ne _ _ (by decide), setF_self], tw', hrep, rfl⟩,
    by simp only; omega, by simp only; omega, by rw [hrsp5]; exact hrsp4,
    by rw [hdf5, hdf4, hdf3],
    by rw [hr145, hr144, s14, hr142, hr141]; exact hr14,
    by rw [hr135, hr134, s13, hr132, hr131]; exact hr13,
    by rw [hr155, hr154, s15, hr152, hr151]; exact hr15,
    by rw [hr125, hr124, s12, hr122, hr121]; exact hr12,
    by rw [hrbp5, hrbp4, sbp, hrbp2, hrbp1]; exact hrbp,
    by rw [hrbx5, hrbx4, sbx, hrbx2, hrbx1]; exact hrbx,
    by rw [hr85, setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide), hbnc,
      BitVec.ofInt_natCast]⟩ ?_ hT5
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact hok y h
    · subst h; exact hok nd hmem
  · rw [hrax5, hrax4, setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self, ofInt_lo4, hx1]
    exact hrax

set_option maxHeartbeats 4000000 in
/-- **The hinted `maketargetcell` call** (607 to 83): hint `firsttc[level]`; if the chosen cell
differs from it, `eqlev_first := level - 1`; then `tctotal += size`. -/
theorem ohint_proc {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 520 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hl1 : 1 ≤ level) (hln : level ≤ n) (hnc : nc < n)
    (hpf : Track4.Sp.NautyState.PartFacts n level nc st)
    (hA : OAtM E S ctx st pre nsp chain0 level nc code Z s) (hT : Tabs s)
    (hk : ∀ s', OChosen E S ctx pre nsp chain0 level nc code Z
      (((maketargetcell ctx st.lab st.ptn level 100 st.firsttc[level]!).1 : Int),
        (maketargetcell ctx st.lab st.ptn level 100 st.firsttc[level]!).2.1,
        (maketargetcell ctx st.lab st.ptn level 100 st.firsttc[level]!).2.2,
        { (if st.firsttc[level]! =
              ((maketargetcell ctx st.lab st.ptn level 100 st.firsttc[level]!).1 : Int)
            then st else { st with eqlevFirst := level - 1 }) with
          tctotal := st.tctotal +
            (maketargetcell ctx st.lab st.ptn level 100 st.firsttc[level]!).2.2 }) s' →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 83⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 607⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hrsp, hdf, hr14, hr13, hr15,
    hr12, hrbp, hrbx, hrax, hr9⟩ := hA
  have hmem : nd ∈ chain := List.mem_of_getElem? hnd
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  have hsi : SInv st := by
    have h : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).1
  have hft := hsi.firsttcRange level (by omega)
  obtain ⟨hmt1, hmt2, hx⟩ := omtc_bounds (ctx := ctx) st.firsttc[level]! hft.2 hpf hl1 hnc
  refine run019 (oseg_h0a E b s S ctx st pre nsp chain (Heap ⋆ Z) hrsp hB) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, ⟨x, hx1, hB1⟩, hrdx1, hrsp1, hdf1, -, hrax1, hrbx1, hrbp1, -, hr91,
    hr121, hr131, hr141, hr151⟩ hT1
  simp only at hpc1 hB1 hrdx1 hrsp1 hdf1 hrax1 hrbx1 hrbp1 hr91 hr121 hr131 hr141 hr151 hT1
  subst hpc1
  obtain ⟨vs, hmA⟩ := obody_area64 E _ hED hED' hB1
  refine run019 (oseg_h0b E _ s1 S ctx st pre nsp chain (Heap ⋆ Z) vs level hln
    (by rw [hrsp1]; exact hrsp) (by rw [hrbx1, hrbx, hrdx]) (by rw [hr91]; exact hr9) hrdx1 hmA)
    hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hrsp2, hrdi2, hrsi2, hrdx2, hrcx2, hr82, hrbp2, hrbx2, hr122, hr132,
    hr142, hr152, hdf2, vs', h4, h5, h6, hm2⟩ hT2
  simp only at hpc2 hrsp2 hrdi2 hrsi2 hrdx2 hrcx2 hr82 hrbp2 hrbx2 hr122 hr132 hr142 hr152
  simp only at hdf2 hm2 hT2
  subst hpc2
  refine run019 (oseg_h0c E _ s2 S ctx st pre nsp chain (Heap ⋆ Z) vs' st.firsttc[level]! hrsp2
    hrdx2 hm2) hT2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hrsp3, hrdi3, hrsi3, hrdx3, hrcx3, hr83, hr93, hrbp3, hrbx3, hr123, hr133,
    hr143, hr153, hdf3, vs'', e4, e5, e6, -, g0, g1, g2, g3, hm3⟩ hT3
  simp only at hpc3 hrsp3 hrdi3 hrsi3 hrdx3 hrcx3 hr83 hr93 hrbp3 hrbx3 hr123 hr133 hr143 hr153
  simp only at hdf3 hm3 hT3
  subst hpc3
  show Eventually (Proc.step sparseImage) G (⟨⟨s3, omret' + 13366⟩, os, none⟩ : Proc)
  rw [omtc_target']
  rw [oframe2] at hm3
  have hm3' : s3.dmem =⋆ RetCell omret' s3.regs.rsp.toBitVec ⋆
      (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (s3.regs.rsp.toBitVec + 8) vs'' 8 ⋆ (Reserve 312 s3.regs.rsp.toBitVec ⋆
        (cell 4 (E.a + 64#64) (setF (setF b .s10 (lo4 x (b .s10))) .v08 (level : Int) .tcsz) ⋆
          (cell 4 (E.a + 68#64) (setF (setF b .s10 (lo4 x (b .s10))) .v08 (level : Int) .tc) ⋆
          (Heap ⋆ ((oframeR E.a).cells OP.rest2 (setF (setF b .s10 (lo4 x (b .s10))) .v08 (level : Int)) ⋆
            (Low E 64 312 ⋆ Z)))))))) := by
    rw [hrsp3, show E.a - BitVec.ofNat 64 72 + 8 = E.a - BitVec.ofNat 64 64 by bv_omega]
    exact fp_conv (by ac_rfl) hm3
  refine mtc_call' hD S ctx st pre nsp chain (level - 1) nd hnd level 100 st.firsttc[level]!
    (E.a + 64#64) (E.a + 68#64) _ _ vs'' _ omret' os s3 G ?_ (by rw [hdf3, hdf2, hdf1, hdf]) hm3'
    g0 g1 g2 g3 (by rw [e4]; exact h4) (by rw [e5]; exact h5) (by rw [e6]; exact h6)
    (by rw [hrdi3]; exact hrdi2) (by rw [hrsi3, hrsi2, hr121, hr12]; exact hrdi)
    (by rw [hrdx3, hrbp2, hrbp1, hrbp]; exact hrsi)
    (by rw [hrcx3, hrcx2, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq])
    (by rw [hr83, hr82, hr131]; exact hr13) hr93 hT3 hl1 hln hx (hok nd hmem).2 (by decide)
    (by omega) hft.2 ?_
  · rw [hrsp3]; simp only [Env.a]; bv_omega
  intro os' s4 hos hrsp4 hdf4 hsv4 hT4 tw' hrep hm4
  subst hos
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv4
  generalize hmt : maketargetcell ctx st.lab st.ptn level 100 st.firsttc[level]! = mt at hm4 hrep hmt1 hmt2 hk
  have hB4 : OBody E (setF (setF (setF (setF b .s10 (lo4 x (b .s10))) .v08 (level : Int)) .tcsz mt.2.2)
      .tc mt.1) (NautyStatics S ctx st pre nsp (chain.set (level - 1) (nd.1, nd.2.1, words tw'))
        ⋆ (Heap ⋆ Z)) s4 := by
    show s4.dmem =⋆ (oframeR E.a).At _ ⋆ (Outer E ⋆ _)
    rw [obody_call E 64 312 (by omega) hED', oframe2, orest2_congr, setF_self,
      setF_ne _ _ (by decide), setF_self, show (64 : Nat) + 8 = 72 from rfl]
    rw [hrsp3, show E.a - BitVec.ofNat 64 72 + 8 = E.a - BitVec.ofNat 64 64 by bv_omega] at hm4
    exact fp_conv (by ac_rfl) hm4
  refine run019 (oseg_h1 E _ s4 S ctx st pre nsp _ (Heap ⋆ Z) level mt.1 hl1 hln hmt1
    (by rw [hrsp4, hrsp3]; bv_omega)
    (by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self])
    (setF_self _ _ _)
    (by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
      setF_ne _ _ (by decide)]; exact hret) hB4) hT4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hB5, hrsp5, hdf5, hrax5, hrbx5, hrbp5, hr125, hr135, hr145, hr155⟩ hT5
  simp only at hpc5 hB5 hrsp5 hdf5 hrax5 hrbx5 hrbp5 hr125 hr135 hr145 hr155 hT5
  subst hpc5
  refine run019 (oseg_tct E _ s5 S ctx _ pre nsp _ mt.2.2 (Heap ⋆ Z) hrsp5
    (by rw [setF_ne _ _ (by decide), setF_self]) hmt2 hB5) hT5 ?_
  rintro ⟨s6, pc6⟩ ⟨hpc6, hB6, hr86, hrsp6, hdf6, hrax6, hrbx6, hrbp6, hr126, hr136, hr146, hr156⟩
    hT6
  simp only at hpc6 hB6 hr86 hrsp6 hdf6 hrax6 hrbx6 hrbp6 hr126 hr136 hr146 hr156 hT6
  subst hpc6
  have eX : (if st.firsttc[level]! = (mt.1 : Int) then st
      else { st with eqlevFirst := level - 1 }).tctotal = st.tctotal := by split <;> rfl
  rw [eX] at hB6
  have hlen : level - 1 < chain.length := (List.getElem?_eq_some_iff.1 hnd).1
  refine hk s6 ⟨_, chain.set (level - 1) (nd.1, nd.2.1, words tw'), (nd.1, nd.2.1, words tw'),
    List.getElem?_set_self hlen, ?_, (List.take_set_of_le (Nat.le_refl _)).trans htake, hB6,
    (((hsv.set _ (by decide)).set _ (by decide)).set _ (by decide)).set _ (by decide),
    by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
      setF_ne _ _ (by decide)]; exact hbnc,
    by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
      setF_ne _ _ (by decide)]; exact hbc,
    by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
      setF_ne _ _ (by decide)]; exact hret,
    setF_self _ _ _,
    fun _ => ⟨by rw [setF_ne _ _ (by decide), setF_self], tw', hrep, rfl⟩,
    by simp only; omega, by simp only; omega, by rw [hrsp6]; exact hrsp5,
    by rw [hdf6, hdf5, hdf4],
    by rw [hr146, hr145, s14, hr143, hr142, hr141]; exact hr14,
    by rw [hr136, hr135, s13, hr133, hr132, hr131]; exact hr13,
    by rw [hr156, hr155, s15, hr153, hr152, hr151]; exact hr15,
    by rw [hr126, hr125, s12, hr123, hr122, hr121]; exact hr12,
    by rw [hrbp6, hrbp5, sbp, hrbp3, hrbp2, hrbp1]; exact hrbp,
    by rw [hrbx6, hrbx5, sbx, hrbx3, hrbx2, hrbx1]; exact hrbx,
    by rw [hr86, setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
      setF_ne _ _ (by decide), hbnc, BitVec.ofInt_natCast]⟩ ?_ hT6
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact hok y h
    · subst h; exact hok nd hmem
  · rw [hrax6, hrax5, setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
      setF_self, ofInt_lo4, hx1]; exact hrax

theorem OChosen.congr {E : Env} {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n}
    {pre nsp : Bool} {chain0 : List TcNode} {level nc code : Nat} {Z : Mem 64 → Prop}
    {ct : Int × VSet n × Nat × Search n}
    {s s' : MachineData} (h : OChosen E S ctx pre nsp chain0 level nc code Z ct s)
    (hd : s'.dmem = s.dmem) (hrsp : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = s.df)
    (hrbx : s'.regs.rbx = s.regs.rbx)
    (hrbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (h8 : s'.regs.r8 = s.regs.r8) :
    OChosen E S ctx pre nsp chain0 level nc code Z ct s' := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hbtc, htcsz, htc1, htc2, hr, hf,
    r14, r13, r15, r12, rbp, rbx, r8⟩ := h
  refine ⟨b, chain, nd, hnd, hok, htake, ?_, hsv, hbnc, hbc, hret, hbtc, htcsz, htc1, htc2,
    by rw [hrsp]; exact hr, by rw [hdf]; exact hf, by rw [h14]; exact r14, by rw [h13]; exact r13,
    by rw [h15]; exact r15, by rw [h12]; exact r12, by rw [hrbp]; exact rbp, by rw [hrbx]; exact rbx,
    by rw [h8]; exact r8⟩
  unfold OBody; rw [hd]; exact hB

/-- The state after `compareCodes` at the node. -/
abbrev ocmpOf {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Search n :=
  Hex.GraphIso.Nauty.compareCodes level
    (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc).longcode (st2 ctx level nc st)

/-- The refinement code at the node. -/
abbrev ocodeOf {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) : Nat :=
  (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc).longcode

/-- HexGraphIso's `chooseTarget false` at the node. -/
abbrev octOf {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Int × VSet n × Nat × Search n :=
  chooseTarget false ctx 100 level (ncvOf ctx level nc st) (ocmpOf ctx level nc st)

set_option maxHeartbeats 4000000 in
/-- **`chooseTarget false`** (index 76 to `L4028e0` (442) if `eqlev_first == level`, else to
`L4023a3` (109)). Unreached: the `usernodeproc` calls at `0x4023cd` (`oseg_t1`) and through
`0x4023b0` (`oseg_t4`), since `usernodeproc = 0`. -/
theorem ochoose_proc {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 520 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hpf : Track4.Sp.NautyState.PartFacts n level (ncvOf ctx level nc st)
      (ocmpOf ctx level nc st))
    (hA : OAtC E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', OChosen E S ctx pre nsp chain0 level (ncvOf ctx level nc st) (ocodeOf ctx level nc st)
        Z (octOf ctx level nc st) s' →
      ((octOf ctx level nc st).2.2.2.eqlevFirst = level →
        s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (ocodeOf ctx level nc st)) →
      Tabs s' → Eventually (Proc.step sparseImage) G
        ⟨⟨s', if (octOf ctx level nc st).2.2.2.eqlevFirst = level then
          chunk019.toExecutable.addrOf 442 else chunk019.toExecutable.addrOf 109⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 76⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hrsp, hdf, hr14, hr13, hr15,
    hr12, hrbp, hrbx, hrax, hrcx, hrsi0⟩ := hA
  have hm : s.dmem =⋆ NautyStatics S ctx (ocmpOf ctx level nc st) pre nsp chain ⋆
      (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  have hsc := (NautyStatics.open hm).1.scalars
  have hnl := (NautyStatics.open hm).2.1.nlt
  have hlv : level < 2 ^ 31 := by omega
  have hncn : ncvOf ctx level nc st ≤ n := hpf.numcellsLe
  refine run019 (oseg_t0 E b s S ctx (ocmpOf ctx level nc st) pre nsp chain (Heap ⋆ Z)
    (ncvOf ctx level nc st) hncn hbnc hrsp hB) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hB1, hr81, hr91, hrsp1, hdf1, hrsi1, hrcx1, hrax1, hrbx1, hrbp1, hr121,
    hr131, hr141, hr151⟩ hT1
  simp only at hpc1 hB1 hr81 hr91 hrsp1 hdf1 hrsi1 hrcx1 hrax1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hT1
  subst hpc1
  have hM1 : OAtM E S ctx (ocmpOf ctx level nc st) pre nsp chain0 level (ncvOf ctx level nc st)
      (ocodeOf ctx level nc st) Z s1 :=
    ⟨setF b .tc (-1), chain, nd, hnd, hok, htake, hB1, hsv.set _ (by decide),
      by rw [setF_ne _ _ (by decide)]; exact hbnc, by rw [setF_ne _ _ (by decide)]; exact hbc,
      by rw [setF_ne _ _ (by decide)]; exact hret, by rw [hrsp1]; exact hrsp,
      by rw [hdf1]; exact hdf, by rw [hr141]; exact hr14, by rw [hr131]; exact hr13,
      by rw [hr151]; exact hr15, by rw [hr121]; exact hr12, by rw [hrbp1]; exact hrbp,
      by rw [hrbx1]; exact hrbx, by rw [hrax1]; exact hrax,
      by rw [hr91, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]⟩
  have hC1 : OChosen E S ctx pre nsp chain0 level (ncvOf ctx level nc st) (ocodeOf ctx level nc st)
      Z (-1, VSet.empty, 0, ocmpOf ctx level nc st) s1 :=
    ⟨setF b .tc (-1), chain, nd, hnd, hok, htake, hB1, hsv.set _ (by decide),
      by rw [setF_ne _ _ (by decide)]; exact hbnc, by rw [setF_ne _ _ (by decide)]; exact hbc,
      by rw [setF_ne _ _ (by decide)]; exact hret, setF_self _ _ _, fun h => absurd rfl h,
      Int.le_refl _, by simp only; omega, by rw [hrsp1]; exact hrsp,
      by rw [hdf1]; exact hdf, by rw [hr141]; exact hr14, by rw [hr131]; exact hr13,
      by rw [hr151]; exact hr15, by rw [hr121]; exact hr12, by rw [hrbp1]; exact hrbp,
      by rw [hrbx1]; exact hrbx, hr81⟩
  have hm1 : s1.dmem =⋆ NautyStatics S ctx (ocmpOf ctx level nc st) pre nsp chain ⋆
      (Heap ⋆ Z ⋆ ((oframeR E.a).At (setF b .tc (-1)) ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hB1 : s1.dmem =⋆ (oframeR E.a).At _ ⋆ (Outer E ⋆ _))
  rcases (Nat.lt_or_ge (ncvOf ctx level nc st) n).symm with hge | hlt
  · have hlt : ¬ ncvOf ctx level nc st < n := by omega
    rw [if_neg hlt]
    rw [show octOf ctx level nc st = (-1, VSet.empty, 0, ocmpOf ctx level nc st) from
      chooseTarget_false_no ctx 100 level _ _ (fun h => hlt h.1)] at hk
    exact otail_proc E S ctx pre nsp chain0 level _ _ Z _ s1 os G hlv hrdx hC1
      (by rw [hrax1]; exact hrax) hT1 hk
  rw [if_pos hlt]
  refine run019 (oseg_t2 s1 (n := n) level (ocmpOf ctx level nc st).eqlevFirst hlv (by omega)
    (by rw [hrcx1]; exact hrcx) (by rw [hrbx1, hrbx, hrdx]) (by rw [hrsi1]; exact hrsi0)) hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hregs2, hdm2, hdf2⟩ hT2
  simp only at hpc2 hregs2 hdm2 hdf2 hT2
  subst hpc2
  have hM2 := hM1.congr hdm2 (by rw [hregs2]) hdf2 (by rw [hregs2]) (by rw [hregs2])
    (by rw [hregs2]) (by rw [hregs2]) (by rw [hregs2]) (by rw [hregs2]) (by rw [hregs2])
    (by rw [hregs2])
  have hm2 : s2.dmem =⋆ NautyStatics S ctx (ocmpOf ctx level nc st) pre nsp chain ⋆
      (Heap ⋆ Z ⋆ ((oframeR E.a).At (setF b .tc (-1)) ⋆ Outer E)) := by rw [hdm2]; exact hm1
  by_cases heq : level = (ocmpOf ctx level nc st).eqlevFirst
  · rw [if_pos heq]
    refine run019 (oseg_t3 s2 S ctx _ pre nsp chain _ (by rw [hregs2, hrsi1]; exact hrsi0) hm2)
      hT2 ?_
    rintro ⟨s3, pc3⟩ ⟨hdm3, hrsp3, hdf3, -, hrax3, hrbx3, hrbp3, hr123, hr133, hr143, hr153, -,
      hr93, hpc3⟩ hT3
    simp only at hdm3 hrsp3 hdf3 hrax3 hrbx3 hrbp3 hr123 hr133 hr143 hr153 hr93 hpc3 hT3
    subst hpc3
    have hM3 := hM2.congr hdm3 hrsp3 hdf3 hrax3 hrbx3 hrbp3 hr123 hr133 hr143 hr153 hr93
    by_cases hcc : (ocmpOf ctx level nc st).compCanon < 0
    · rw [if_pos hcc]
      rw [show octOf ctx level nc st = _ from
        chooseTarget_false_h ctx 100 level _ _ hlt heq.symm hcc] at hk
      exact ohint_proc hD E S ctx _ pre nsp chain0 level _ _ Z s3 os G hED hED' hal hrdi hrsi hrdx
        hl1 hln hlt hpf hM3 hT3 (fun s' hc hr hT' =>
          otail_proc E S ctx pre nsp chain0 level _ _ Z _ s' os G hlv hrdx hc hr hT' hk)
    · rw [if_neg hcc]
      rw [show octOf ctx level nc st = _ from
        chooseTarget_false_unh ctx 100 level _ _ hlt (by omega)] at hk
      exact ounh_proc hD E S ctx _ pre nsp chain0 level _ _ Z s3 os G hED hED' hal hrdi hrsi hrdx
        hl1 hln hlt hpf hM3 hT3 (fun s' hc hr hT' =>
          otail_proc E S ctx pre nsp chain0 level _ _ Z _ s' os G hlv hrdx hc hr hT' hk)
  · rw [if_neg heq]
    refine run019 (oseg_t4 s2 S ctx _ pre nsp chain _ hm2) hT2 ?_
    rintro ⟨s3, pc3⟩ ⟨hdm3, hrsp3, hdf3, -, hrax3, hrbx3, hrbp3, hr123, hr133, hr143, hr153, hr83,
      hr93, hpc3⟩ hT3
    simp only at hdm3 hrsp3 hdf3 hrax3 hrbx3 hrbp3 hr123 hr133 hr143 hr153 hr83 hr93 hpc3 hT3
    subst hpc3
    by_cases hcc : (ocmpOf ctx level nc st).compCanon < 0
    · rw [if_pos hcc]
      have hne : ¬ (ocmpOf ctx level nc st).eqlevFirst = level := fun h => heq h.symm
      rw [show octOf ctx level nc st = (-1, VSet.empty, 0, ocmpOf ctx level nc st) from
        chooseTarget_false_no ctx 100 level _ _ (fun h => by
          rcases h.2 with h' | h'
          · exact hne h'
          · omega)] at hk
      have hC3 := (hC1.congr hdm2 (by rw [hregs2]) hdf2 (by rw [hregs2]) (by rw [hregs2])
        (by rw [hregs2]) (by rw [hregs2]) (by rw [hregs2]) (by rw [hregs2])
        (by rw [hregs2])).congr hdm3 hrsp3 hdf3 hrbx3 hrbp3 hr123 hr133 hr143 hr153 hr83
      have := hk s3 hC3 (fun h => absurd h hne) hT3
      rw [if_neg hne] at this
      exact this
    · rw [if_neg hcc]
      have hM3 := hM2.congr hdm3 hrsp3 hdf3 hrax3 hrbx3 hrbp3 hr123 hr133 hr143 hr153
        (hr93 (by omega))
      rw [show octOf ctx level nc st = _ from
        chooseTarget_false_unh ctx 100 level _ _ hlt (by omega)] at hk
      exact ounh_proc hD E S ctx _ pre nsp chain0 level _ _ Z s3 os G hED hED' hal hrdi hrsi hrdx
        hl1 hln hlt hpf hM3 hT3 (fun s' hc hr hT' =>
          otail_proc E S ctx pre nsp chain0 level _ _ Z _ s' os G hlv hrdx hc hr hT' hk)

end P
end Track4.Sp.Search.Othernode
