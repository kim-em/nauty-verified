import Track4.Fn.Search.Othernode.Leaf721L

/-!
# `othernode0`: the leaf side (109, `eqlev_first ≠ level`) against `classify`

* `classify_obad`, `classify_oint`, `classify_ob0`, `classify_o721`: `Processnode.classify` in
  each case the code at 109 distinguishes.
* `oleaf_full`: from `OChosen` at 109 with `eqlev_first ≠ level`: the internal path at 292
  (`hkint`), the return of every leaf `leafExit (classify …).1 level (classify …).2` other than
  `autoCanon` (`hkret`), or `autoCanon` at 740 (`hka`, the state before the scatter loop).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv)
open Hex.GraphIso.Nauty (Search VSet Leaf)

section pure
variable {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n)

theorem classify_obad (h : st.eqlevFirst ≠ level) (hc : st.compCanon < 0) :
    Hex.GraphIso.Nauty.classify ctx level nc st = (.bad, st) := by
  rw [NautyVerified.Spec.classify_eq, if_pos ⟨h, hc⟩]

theorem classify_oint (h : st.eqlevFirst ≠ level) (hc : 0 ≤ st.compCanon) (hn : nc ≠ n) :
    Hex.GraphIso.Nauty.classify ctx level nc st = (.internal, st) := by
  rw [NautyVerified.Spec.classify_eq, if_neg (fun h' => by omega), if_pos hn]

theorem classify_canon (h : st.eqlevFirst ≠ level) (hc : 0 ≤ st.compCanon) (hn : nc = n) :
    Hex.GraphIso.Nauty.classify ctx level nc st = NautyVerified.Spec.classifyCanon ctx level st := by
  rw [NautyVerified.Spec.classify_eq, if_neg (fun h' => by omega), if_neg (fun h' => h' hn),
    if_neg h]

theorem classify_ob0 (h : st.eqlevFirst ≠ level) (hc : 0 ≤ st.compCanon) (hc1 : st.compCanon ≤ 1)
    (hn : nc = n) (hq : st.compCanon = 0 → level < st.canonlevel) :
    Hex.GraphIso.Nauty.classify ctx level nc st = (.better 0, ocanSt st) := by
  rw [classify_canon ctx level nc st h hc hn]
  unfold NautyVerified.Spec.classifyCanon NautyVerified.Spec.canonTestS ocanSt
  by_cases h0 : st.compCanon = 0
  · simp only [h0, ↓reduceIte, hq h0]
    rfl
  · have hp : st.compCanon > 0 := by omega
    simp only [h0, hp, ↓reduceIte]

theorem classify_o721 (h : st.eqlevFirst ≠ level) (hn : nc = n) (h0 : st.compCanon = 0)
    (hq : st.canonlevel ≤ level) :
    Hex.GraphIso.Nauty.classify ctx level nc st =
      if (o721St ctx st).compCanon = 0 then
        (.autoCanon, Hex.GraphIso.Nauty.scatter (o721St ctx st).canonlab (o721St ctx st))
      else if (o721St ctx st).compCanon > 0 then (.better (o721Sr ctx st), o721St ctx st)
      else (.bad, o721St ctx st) := by
  rw [classify_canon ctx level nc st h (by omega) hn]
  unfold NautyVerified.Spec.classifyCanon
  rw [canonTestS_721 ctx level st h0 hq]

end pure

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The leaf side at 109 (`eqlev_first ≠ level`) against `classify`.** -/
theorem oleaf_full (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 288 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hl : level < 2 ^ 31) (hl1 : 1 ≤ level) (hln : level ≤ n) (hnc : nc ≤ n)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hnc1 : 1 ≤ ct.2.2.2.noncheaplevel) (hncl : ct.2.2.2.noncheaplevel ≤ level)
    (hec : 0 ≤ ct.2.2.2.eqlevCanon)
    (hcl : ∀ i < n, ct.2.2.2.canonlab[i]! < n)
    (hcls : ∀ u < n, ∃ i < n, ct.2.2.2.canonlab[i]! = u)
    (hne : ct.2.2.2.eqlevFirst ≠ level)
    (hA : OChosen E S ctx false false chain0 level nc code Z ct s) (hT : Tabs s)
    (hkint : (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 = .internal → ∀ s',
      OChosen E S ctx false false chain0 level nc code Z ct s' → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 292⟩, os, none⟩)
    (hkret : (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 ≠ .internal →
      (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 ≠ .autoCanon →
      ∀ chain (nd : TcNode), chain[level - 1]? = some nd → ChainOk S.M chain →
      chain.take (level - 1) = chain0.take (level - 1) → ∀ t,
      SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 level
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 level
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2).1).2 chain ⋆ (Heap ⋆ Z))
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level
        (Hex.GraphIso.Nauty.leafExit (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 level
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2).1).1 →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os, none⟩)
    (hka : nc = n → ct.2.2.2.compCanon = 0 → ct.2.2.2.canonlevel ≤ level →
      (o721St ctx ct.2.2.2).compCanon = 0 → ∀ b chain nd s',
      OLeafAt E S ctx chain0 level Z (o721St ctx ct.2.2.2) b chain nd s' → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 740⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 109⟩, os, none⟩ := by
  have hsc : -1 ≤ ct.2.2.2.compCanon ∧ ct.2.2.2.compCanon ≤ 1 := by
    obtain ⟨b, chain, nd, -, -, -, hB, -⟩ := hA
    have hm : s.dmem =⋆ NautyStatics S ctx ct.2.2.2 false false chain ⋆
        ((Heap ⋆ Z) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
    have := (NautyStatics.open hm).1.scalars
    omega
  refine oleaf_proc E S ctx chain0 level nc code Z ct s os G (by omega) hED' hal hl hl1 hln hnc
    hrdi hrsi hrdx hnc1 hncl hec hA hT ?_ ?_ ?_ ?_
  · intro hc chain nd hnd hco htk t hR hrax hT'
    have e := classify_obad ctx level nc ct.2.2.2 hne hc
    have hk := hkret (by rw [e]; simp) (by rw [e]; simp)
    rw [e] at hk
    exact hk chain nd hnd hco htk t hR hrax hT'
  · intro hc hn s' hA' hT'
    exact hkint (by rw [classify_oint ctx level nc ct.2.2.2 hne hc hn]) s' hA' hT'
  · intro hc hn hq chain nd hnd hco htk t hR hrax hT'
    have e := classify_ob0 ctx level nc ct.2.2.2 hne hc hsc.2 hn hq
    have hk := hkret (by rw [e]; simp) (by rw [e]; simp)
    rw [e] at hk
    exact hk chain nd hnd hco htk t hR hrax hT'
  · intro h0 hn hq b chain nd s' hA' _ hr9 hT'
    have e := classify_o721 ctx level nc ct.2.2.2 hne hn h0 hq
    refine o721_leaf E S ctx chain0 level Z ct.2.2.2 b chain nd s' os G hED hED' hal hl hl1 hln
      hrdi hrsi hrdx hnc1 hncl hec hcl hcls hA' hr9 hT' ?_ ?_ (fun hz s2 => hka hn h0 hq hz _ chain nd s2)
    · intro hneg t hR hrax hT2
      have e' : Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2 = (.bad, o721St ctx ct.2.2.2) := by
        rw [e, if_neg (by omega), if_neg (by omega)]
      have hk := hkret (by rw [e']; simp) (by rw [e']; simp)
      rw [e'] at hk
      exact hk chain nd hA'.1 hA'.2.1 hA'.2.2.1 t hR hrax hT2
    · intro hpos t hR hrax hT2
      have e' : Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2 =
          (.better (o721Sr ctx ct.2.2.2), o721St ctx ct.2.2.2) := by
        rw [e, if_neg (by omega), if_pos hpos]
      have hk := hkret (by rw [e']; simp) (by rw [e']; simp)
      rw [e'] at hk
      exact hk chain nd hA'.1 hA'.2.1 hA'.2.2.1 t hR hrax hT2

end C

end Track4.Search.Othernode
