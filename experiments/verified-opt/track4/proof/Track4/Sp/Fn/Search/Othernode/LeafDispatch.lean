import Track4.Sp.Fn.Search.Othernode.LeafCanon
import Track4.Sp.Fn.Search.Othernode.ChooseProc

/-!
# `othernode0`: the leaf dispatch at `L4023a3` (109)

`oleaf_proc`: from `OChosen` at 109 (`eqlev_first ≠ level`): `comp_canon < 0` gives the bad leaf
(`obad_proc`); else `numcells ≠ n` goes to the internal path at 292 (`hkint`, with `OChosen`
unchanged); else the canonical entry at 115 (`ocanon_proc`): the better leaf with `sr = 0`, or the
`updatecan`/`testcanlab` path at 721 (`hk721`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Search.Firstpath (Env Outer fp_conv)

section C
attribute [local instance] chunk019_layout

/-- The facts the leaf paths keep about the node's frame and chain (`OChosen` without `r8`). -/
def OLeafAt (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level : Nat) (Z : Mem 64 → Prop) (st : Search n) (b : OP → Int)
    (chain : List TcNode) (nd : TcNode) (s : MachineData) : Prop :=
  chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
  chain.take (level - 1) = chain0.take (level - 1) ∧
  OBody E b (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) s ∧ OSaved E b ∧
  s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
  s.regs.r14.toBitVec = nd.1 ∧ s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r15 = 0 ∧
  s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
  s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32

set_option maxHeartbeats 4000000 in
/-- **The leaf dispatch at 109 in the process.** -/
theorem oleaf_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hl : level < 2 ^ 31) (hl1 : 1 ≤ level) (hln : level ≤ n) (hnc : nc ≤ n)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hnc1 : 1 ≤ ct.2.2.2.noncheaplevel) (hncl : ct.2.2.2.noncheaplevel ≤ level)
    (hec : 0 ≤ ct.2.2.2.eqlevCanon)
    (hA : OChosen E S ctx false false chain0 level nc code Z ct s) (hT : Tabs s)
    (hkbad : ct.2.2.2.compCanon < 0 → ∀ chain (nd : TcNode), chain[level - 1]? = some nd →
      ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) → ∀ t,
      SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit .bad level ct.2.2.2).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit .bad level ct.2.2.2).1).2 chain ⋆ (Heap ⋆ Z))
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofInt 32 (exitValue level (Hex.GraphIso.Nauty.leafExit .bad level ct.2.2.2).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩)
    (hkint : 0 ≤ ct.2.2.2.compCanon → nc ≠ n → ∀ s',
      OChosen E S ctx false false chain0 level nc code Z ct s' → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 292⟩, os, none⟩)
    (hkb : 0 ≤ ct.2.2.2.compCanon → nc = n →
      (ct.2.2.2.compCanon = 0 → level < ct.2.2.2.canonlevel) →
      ∀ chain (nd : TcNode), chain[level - 1]? = some nd →
      ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) → ∀ t,
      SysV.Ret E.D (NautyStatics S ctx
        (Hex.GraphIso.Nauty.leafExit (.better 0) level (ocanSt ct.2.2.2)).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit (.better 0) level (ocanSt ct.2.2.2)).1).2
        chain ⋆ (Heap ⋆ Z)) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32
        (exitValue level (Hex.GraphIso.Nauty.leafExit (.better 0) level (ocanSt ct.2.2.2)).1).1 →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩)
    (hk721 : ct.2.2.2.compCanon = 0 → nc = n → ct.2.2.2.canonlevel ≤ level →
      ∀ b chain nd s', OLeafAt E S ctx chain0 level Z ct.2.2.2 b chain nd s' → b .sr = 0 →
      s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 721⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 109⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hco, htk, hB, hsv, hbnc, hbcode, hret, hbtc, htcf, htc1, htc2, hrsp,
    hdf, hr14, hr13, hr15, hr12, hrbp, hrbx, hr8⟩ := hA
  have hm : s.dmem =⋆ NautyStatics S ctx ct.2.2.2 false false chain ⋆
      ((Heap ⋆ Z) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := hrbx.trans hrdx
  have hr12' : s.regs.r12.toBitVec = S.lab := by rw [hr12]; exact hrdi
  have hrbp' : s.regs.rbp.toBitVec = S.ptn := by rw [hrbp]; exact hrsi
  have hr15' : s.regs.r15.toBitVec.setWidth 32 = 0#32 := by rw [hr15]; rfl
  refine run019 (oseg_c0 s S ctx _ false false chain _ hm) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, f1, f2, fcx, fax, fdx, fsi, fdi, fbx, fbp, f8, f9, f12, f13, f14,
    f15⟩ hT1
  simp only at hpc1 hdm1 f1 f2 fcx fax fdx fsi fdi fbx fbp f8 f9 f12 f13 f14 f15 hT1
  subst hpc1
  have hB1 : OBody E b (NautyStatics S ctx ct.2.2.2 false false chain ⋆ (Heap ⋆ Z)) s1 := by
    unfold OBody; rw [hdm1]; exact hB
  by_cases hcc : ct.2.2.2.compCanon < 0
  · rw [if_pos hcc]
    exact obad_proc E S ctx ct.2.2.2 chain level b (Heap ⋆ Z) s1 os G hED hED' hal hl hln hnc1
      hncl hec hB1 hsv (by rw [f1]; exact hrsp) (by rw [f2]; exact hdf) (by rw [fbx]; exact hrbx')
      (by rw [f12]; exact hr12') (by rw [fbp]; exact hrbp') (by rw [f15]; exact hr15') hT1
      (hkbad hcc chain nd hnd hco htk)
  · rw [if_neg hcc]
    have hm1 : s1.dmem =⋆ NautyStatics S ctx ct.2.2.2 false false chain ⋆
        ((Heap ⋆ Z) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by rw [hdm1]; exact hm
    refine run019 (oseg_cn 113 (Or.inl rfl) s1 S ctx _ false false chain _ nc hnc
      (by rw [f8]; exact hr8) hm1) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hdm2, g1, g2, gcx, gax, gdx, gsi, gdi, gbx, gbp, g8, g9, g12, g13, g14,
      g15⟩ hT2
    simp only at hpc2 hdm2 g1 g2 gcx gax gdx gsi gdi gbx gbp g8 g9 g12 g13 g14 g15 hT2
    subst hpc2
    have hB2 : OBody E b (NautyStatics S ctx ct.2.2.2 false false chain ⋆ (Heap ⋆ Z)) s2 := by
      unfold OBody; rw [hdm2]; exact hB1
    by_cases hn : nc = n
    · rw [if_pos hn]
      refine ocanon_proc E S ctx ct.2.2.2 chain level b (Heap ⋆ Z) s2 os G hED hED' hal hl hl1 hln
        hnc1 hncl (by omega) hB2 hsv (by rw [g1, f1]; exact hrsp) (by rw [g2, f2]; exact hdf)
        (by rw [gcx]; exact fcx) (by rw [gbx, fbx]; exact hrbx') (by rw [g12, f12]; exact hr12')
        (by rw [gbp, fbp]; exact hrbp') (by rw [g15, f15]; exact hr15') hT2
        (fun hq => hkb (by omega) hn hq chain nd hnd hco htk) ?_
      intro h0 hq s' hB' hr9' e1 e2 e3 e4 e5 e6 e7 e8 hT'
      refine hk721 h0 hn hq (setF b .sr 0) chain nd s' ⟨hnd, hco, htk, hB', hsv.set 0 (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (setF_self _ _ _) hr9' hT'
      · rw [e1, g1, f1]; exact hrsp
      · rw [e2, g2, f2]; exact hdf
      · rw [e7, g14, f14]; exact hr14
      · rw [e6, g13, f13]; exact hr13
      · rw [e8, g15, f15]; exact hr15
      · rw [e5, g12, f12]; exact hr12
      · rw [e4, gbp, fbp]; exact hrbp
      · rw [e3, gbx, fbx]; exact hrbx
    · rw [if_neg hn]
      refine hkint (by omega) hn s2 ⟨b, chain, nd, hnd, hco, htk, hB2, hsv, hbnc, hbcode, hret, hbtc,
        htcf, htc1, htc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hT2
      · rw [g1, f1]; exact hrsp
      · rw [g2, f2]; exact hdf
      · rw [g14, f14]; exact hr14
      · rw [g13, f13]; exact hr13
      · rw [g15, f15]; exact hr15
      · rw [g12, f12]; exact hr12
      · rw [gbp, fbp]; exact hrbp
      · rw [gbx, fbx]; exact hrbx
      · rw [g8, f8]; exact hr8

end C

end Track4.Sp.Search.Othernode
