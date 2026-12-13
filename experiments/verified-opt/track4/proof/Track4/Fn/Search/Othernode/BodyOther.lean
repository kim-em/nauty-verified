import Track4.Fn.Search.Othernode.ChildN
import Track4.Fn.Search.Othernode.BodyOtherPure
import Track4.Fn.Search.Othernode.Head
import Track4.Fn.Search.Othernode.Refproc
import Track4.Fn.Search.Othernode.CompareProc
import NautyVerified.Spec.NodeBound
import NautyVerified.Spec.NodeProc

/-!
# `othernode0`: the body composition

* `OLeafFirst`, `OLeafSecond`: the statements of the two leaf-side theorems (index 442,
  `eqlev_first == level`, and 109, `eqlev_first != level`) agreed with L15;
* `oint_path`: off the leaf (`classify = .internal`), from `OChosen` at 292 through
  `oint_cheap`, `oint_next`, `oint_first` and the child loop `oloop_proc` to the return;
* `body_other_of`: `nodeSpec dR G false …` at `level` from `NodesAt dR G S (level + 1)`, the
  dispatch bundle and the two leaf statements, via `ohead_proc`, `orefproc`, `ocompare_proc`,
  `ochoose_proc`. Every premise of the leaf statements is derived here from `denseNodeOk`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
set_option maxRecDepth 10000

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer fp_conv ncvOf)
open Hex.GraphIso.Nauty (Search VSet)
open Track4.IO (OutState)

attribute [local instance] chunk019_layout

/-- What the leaf side returns with: the leaf's exit and the words it emits. -/
def OLeafK (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level nc : Nat) (O : List UInt8) (R : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (os : OS) (G : Proc → Prop) : Prop :=
  (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 ≠ .internal →
      ∀ chain (nd : TcNode), chain[level - 1]? = some nd → ChainOk S.M chain →
      chain.take (level - 1) = chain0.take (level - 1) → ∀ (os' : OS) t, os'.stdin = os.stdin →
      SysV.Ret E.D (NautyStatics S ctx (Hex.GraphIso.Nauty.leafExit
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 level
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 level
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2).1).2 chain ⋆
        (Heap ⋆ (OutState os'.out (O ++ decimalLines (gensWords
          (added (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2
            (Hex.GraphIso.Nauty.leafExit (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 level
              (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2).2) n)) ⋆ R)))
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level
        (Hex.GraphIso.Nauty.leafExit (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 level
          (Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).2).1).1 →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os', none⟩

/-- The leaf side at 442 (`eqlev_first == level`): L15's `oleaf_first_full`. -/
def OLeafFirst : Prop :=
  ∀ (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level nc code : Nat) (O : List UInt8) (R : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (s : MachineData) (os : OS) (G : Proc → Prop),
    288 ≤ E.D → E.D < 2 ^ 64 → E.r.toNat % 16 = 8 →
    level < 2 ^ 31 → 1 ≤ level → level ≤ n → nc ≤ n →
    E.t.regs.rdi.toBitVec = S.lab → E.t.regs.rsi.toBitVec = S.ptn →
    E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
    1 ≤ ct.2.2.2.noncheaplevel → ct.2.2.2.noncheaplevel ≤ level →
    0 ≤ ct.2.2.2.eqlevCanon →
    ct.2.2.2.gcaFirst < level → ct.2.2.2.gcaCanon < level →
    ct.2.2.2.cosetindex < n →
    (∀ i < n, ct.2.2.2.firstlab[i]! < n) → (∀ u < n, ∃ i < n, ct.2.2.2.firstlab[i]! = u) →
    (∀ i < n, ct.2.2.2.canonlab[i]! < n) → (∀ u < n, ∃ i < n, ct.2.2.2.canonlab[i]! = u) →
    ct.2.2.2.eqlevFirst = level →
    OChosen E S ctx false false chain0 level nc code (OutState os.out O ⋆ R) ct s → Tabs s →
    ((Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 = .internal → ∀ s',
      OChosen E S ctx false false chain0 level nc code (OutState os.out O ⋆ R) ct s' → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 292⟩, os, none⟩) →
    OLeafK E S ctx chain0 level nc O R ct os G →
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 442⟩, os, none⟩

/-- The leaf side at 109 (`eqlev_first != level`): L15's `oleaf_full2`. -/
def OLeafSecond : Prop :=
  ∀ (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level nc code : Nat) (O : List UInt8) (R : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (s : MachineData) (os : OS) (G : Proc → Prop),
    288 ≤ E.D → E.D < 2 ^ 64 → E.r.toNat % 16 = 8 →
    level < 2 ^ 31 → 1 ≤ level → level ≤ n → nc ≤ n →
    E.t.regs.rdi.toBitVec = S.lab → E.t.regs.rsi.toBitVec = S.ptn →
    E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
    1 ≤ ct.2.2.2.noncheaplevel → ct.2.2.2.noncheaplevel ≤ level →
    0 ≤ ct.2.2.2.eqlevCanon →
    ct.2.2.2.gcaFirst < level → ct.2.2.2.gcaCanon < level →
    ct.2.2.2.cosetindex < n →
    (∀ i < n, ct.2.2.2.canonlab[i]! < n) → (∀ u < n, ∃ i < n, ct.2.2.2.canonlab[i]! = u) →
    ct.2.2.2.eqlevFirst ≠ level →
    OChosen E S ctx false false chain0 level nc code (OutState os.out O ⋆ R) ct s → Tabs s →
    ((Hex.GraphIso.Nauty.classify ctx level nc ct.2.2.2).1 = .internal → ∀ s',
      OChosen E S ctx false false chain0 level nc code (OutState os.out O ⋆ R) ct s' → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 292⟩, os, none⟩) →
    OLeafK E S ctx chain0 level nc O R ct os G →
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 109⟩, os, none⟩

/-- What `nodeSpec`'s postcondition asks of the node's return (with `E.ra`). -/
def ONodeK (E : Env) {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : SLoc) (st : Search n)
    (level nc : Nat) (chain0 : List TcNode) (O : List UInt8) (R : Mem 64 → Prop) (os : OS)
    (Gp : Proc → Prop) : Prop :=
  ∀ (os1 : OS) (s1 : MachineData) (chain' : List TcNode), os1.stdin = os.stdin →
    level ≤ chain'.length → ChainOk S.M chain' → chain'.take (level - 1) = chain0.take (level - 1) →
    SysV.Ret E.D (NautyStatics S (ctxOf G) (hexNode false (ctxOf G) level nc st).2 false
        (exitValue level (hexNode false (ctxOf G) level nc st).1).2 chain' ⋆
      (Heap ⋆ (OutState os1.out (O ++ decimalLines (emWords (ctxOf G) false level nc st)) ⋆ R)))
      E.ra E.t s1 →
    s1.regs.rax.toBitVec.setWidth 32 =
      BitVec.ofInt 32 (exitValue level (hexNode false (ctxOf G) level nc st).1).1 →
    Tabs s1 → Eventually (Proc.step denseImage) Gp ⟨⟨s1, E.ra⟩, os1, none⟩

theorem oct_tc_nonneg {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (tl level nc : Nat) (st : Search n)
    (hnc : nc < n) (hq : st.eqlevFirst = level ∨ 0 ≤ st.compCanon) :
    0 ≤ (Hex.GraphIso.Nauty.chooseTarget false ctx tl level nc st).1 := by
  by_cases hc : 0 ≤ st.compCanon
  · rw [chooseTarget_false_unh ctx tl level nc st hnc hc]; exact Int.natCast_nonneg _
  · rw [chooseTarget_false_h ctx tl level nc st hnc (hq.resolve_right hc) (by omega)]
    exact Int.natCast_nonneg _

theorem sweepEm_none' {n : Nat} (Em : Bool → Nat → Nat → Search n → List Int)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc tc tv1 c : Nat) (cl : VSet n) (st : Search n) :
    Track4Emit.sweepEm Em ctx level nc tc tv1 c none cl st = [] := by
  cases c <;> rw [Track4Emit.sweepEm]

set_option maxHeartbeats 8000000 in
/-- **Off the leaf** (`classify = .internal`): from `OChosen` at 292 to the node's return. -/
theorem oint_path (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : SLoc)
    (st : Search n) (level nc : Nat) (chain0 : List TcNode) (O : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (os : OS) (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (h1 : 1 ≤ level) (hln : level ≤ n) (hnok : denseNodeOk G false level nc st)
    (hN : NodesAt dR G S (level + 1))
    (hc : (oclOf (ctxOf G) level nc st).1 = .internal)
    (hA : OChosen E S (ctxOf G) false false chain0 level (ncvOf (ctxOf G) level nc st)
      (ocodeOf (ctxOf G) level nc st) (OutState os.out O ⋆ R) (octOf (ctxOf G) level nc st) s)
    (hT : Tabs s) (hk : ONodeK E G S st level nc chain0 O R os Gp) :
    Eventually (Proc.step denseImage) Gp ⟨⟨s, chunk019.toExecutable.addrOf 292⟩, os, none⟩ := by
  have hSok : S.Ok n := by
    obtain ⟨b, chain, nd, -, -, -, hB, -⟩ := hA
    have h : s.dmem =⋆ NautyStatics S (ctxOf G) (octOf (ctxOf G) level nc st).2.2.2 false false chain ⋆
        (Heap ⋆ (OutState os.out O ⋆ R) ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hn0 := hSok.n0
  have hnl := hSok.nlt
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hED144 : 144 ≤ E.D := by rw [hD]; simp only [nodeStack, nodeK]; omega
  have hd : (Hex.GraphIso.Nauty.leafExit (oclOf (ctxOf G) level nc st).1 level
      (oclOf (ctxOf G) level nc st).2).1 = .done := (Hex.GraphIso.Nauty.leafExit_done _ _ _).2 hc
  obtain ⟨hlt, hq⟩ := NautyVerified.Spec.SearchInf.node_hDone hn0 hn hnok.1 (ctxOf G) 100 hd
  have htc0 : 0 ≤ (octOf (ctxOf G) level nc st).1 :=
    oct_tc_nonneg (ctxOf G) 100 level _ _ hlt hq
  have e := (oclassify_int hc).2
  have e3 : (Hex.GraphIso.Nauty.leafExit (oclOf (ctxOf G) level nc st).1 level
      (oclOf (ctxOf G) level nc st).2).2 = (octOf (ctxOf G) level nc st).2.2.2 := by
    rw [show oclOf (ctxOf G) level nc st = _ from e]; rfl
  have hsw0 := NautyVerified.Spec.SearchInf.nodeOk_sweepOff hn0 hn hnok.1 (ctxOf G) 100 hd
  change NautyVerified.Spec.SearchInf.SweepOkOff G level (ncvOf (ctxOf G) level nc st)
    (octOf (ctxOf G) level nc st).1.toNat (octOf (ctxOf G) level nc st).2.1
    ((octOf (ctxOf G) level nc st).2.1.nextElem none)
    (Hex.GraphIso.Nauty.cheapCheck false level (Hex.GraphIso.Nauty.leafExit
      (oclOf (ctxOf G) level nc st).1 level (oclOf (ctxOf G) level nc st).2).2) at hsw0
  rw [e3] at hsw0
  have hem := oemWords_int (ctxOf G) level nc st h1 hln hc
  refine oint_cheap E S (ctxOf G) false chain0 level _ _ _ _ s os Gp hED144 hED' hal hrdx hptn h1 hln
    (by omega) hA hT ?_
  intro s1 hI hT1
  refine oint_next E S (ctxOf G) false chain0 level _ _ _ _ _ s1 os Gp hED144 hED' hal hI hT1 ?_
  intro s2 hN2 hT2
  refine oint_first E S (ctxOf G) false chain0 level _ _ _ _ _ s2 os Gp (by omega) hED' h1
    (by omega) hrdx hN2 hT2 ?_ ?_
  · -- the empty target cell
    intro hne chain t hlen hok htake hret hrax hTt
    have hr := ohexNode_none (ctxOf G) level nc st hln hc hne
    rw [hne, sweepEm_none'] at hem
    refine hk os t chain rfl hlen hok htake ?_ ?_ hTt
    · rw [hr, hem]
      simpa [exitValue, decimalLines] using hret
    · rw [hr, hrax]
      simp only [exitValue, BitVec.ofInt_natCast]
  · intro tv1 hne s3 hL hT3
    rw [hne] at hsw0 hem
    have htv1 : tv1 < n := VSet.mem_lt (VSet.nextElem_some hne).1
    have hr := ohexNode_int (ctxOf G) level nc st hln hc tv1 hne
    simp only [Option.getD_some] at hem
    refine oloop_proc dR E G S chain0 level (ncvOf (ctxOf G) level nc st) (octOf (ctxOf G) level nc st).1
      tv1 R Gp hD hED' hal hlab hptn hrdx h1 htv1 hN (n + 1) tv1 (octOf (ctxOf G) level nc st).2.1
      (Hex.GraphIso.Nauty.cheapCheck false level (octOf (ctxOf G) level nc st).2.2.2) O os s3 (by omega)
      ?_ ?_ ?_ ?_ ?_
    · exact hsw0
    · exact hL
    · exact hT3
    · intro os1 chain t hdone hstd hlen hok htake hret hrax hTt
      simp only [onodeSw] at hr
      rw [show (Hex.GraphIso.Nauty.sweep false (ctxOf G) nautyInf 100 (nodeFuel n (level + 1)) (n + 1)
        level (ncvOf (ctxOf G) level nc st) (octOf (ctxOf G) level nc st).1.toNat tv1 (some tv1)
        (octOf (ctxOf G) level nc st).2.1 0
        (Hex.GraphIso.Nauty.cheapCheck false level (octOf (ctxOf G) level nc st).2.2.2)).1 = .done
        from hdone] at hr
      refine hk os1 t chain hstd hlen hok htake ?_ ?_ hTt
      · rw [hr, hem]; simpa [exitValue] using hret
      · rw [hr, hrax]; simp only [exitValue, BitVec.ofInt_natCast]
    · intro os1 tg sh chain t hunw hstd hlen hok htake hret hrax hTt
      simp only [onodeSw] at hr
      rw [show (Hex.GraphIso.Nauty.sweep false (ctxOf G) nautyInf 100 (nodeFuel n (level + 1)) (n + 1)
        level (ncvOf (ctxOf G) level nc st) (octOf (ctxOf G) level nc st).1.toNat tv1 (some tv1)
        (octOf (ctxOf G) level nc st).2.1 0
        (Hex.GraphIso.Nauty.cheapCheck false level (octOf (ctxOf G) level nc st).2.2.2)).1 = .unwind tg sh
        from hunw] at hr
      refine hk os1 t chain hstd hlen hok htake ?_ ?_ hTt
      · rw [hr, hem]; simpa [exitValue] using hret
      · rw [hr, hrax]; simp only [exitValue]

theorem oleafK_of (E : Env) {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : SLoc) (st : Search n)
    (level nc : Nat) (chain0 : List TcNode) (O : List UInt8) (R : Mem 64 → Prop) (os : OS)
    (Gp : Proc → Prop) (hln : level ≤ n) (hK : ONodeK E G S st level nc chain0 O R os Gp) :
    OLeafK E S (ctxOf G) chain0 level (ncvOf (ctxOf G) level nc st) O R (octOf (ctxOf G) level nc st)
      os Gp := by
  intro hc chain' nd hnd hok' htk os' t' hstd hret hrax hTt
  have hr := ohexNode_leaf (ctxOf G) level nc st hln hc
  have hw := oemWords_leaf (ctxOf G) level nc st hln hc
  have hlen : level ≤ chain'.length := by
    have := (List.getElem?_eq_some_iff.1 hnd).1; omega
  refine hK os' t' chain' hstd hlen hok' htk ?_ ?_ hTt
  · rw [hr, hw]; exact hret
  · rw [hr]; exact hrax

theorem oret_conv {d : Nat} {A B C D : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (h : SysV.Ret d (A ⋆ (B ⋆ (C ⋆ D))) ra t s) : SysV.Ret d (A ⋆ (C ⋆ (B ⋆ D))) ra t s :=
  ⟨h.1, h.2.1, h.2.2.1, fp_conv (by ac_rfl) h.2.2.2⟩

set_option maxHeartbeats 8000000 in
/-- **`othernode0`'s body** (the `first = false` half of `nodes_spec`'s `hbody`): its contract at
`level` from both node contracts at `level + 1`, the dispatch bundle, and the two leaf-side
statements. -/
theorem body_other_of {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Colored n k)
    (S : SLoc) (level : Nat) (hN : NodesAt dR G S (level + 1))
    (hLF : OLeafFirst) (hLS : OLeafSecond)
    (st : Search n) (nc : Nat) (chain : List TcNode) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) : nodeSpec dR G false S st level nc chain O R ra := by
  intro os t hpre
  obtain ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hT, hlc, hok, h1, hln, hnc, hnok⟩ := hpre
  have hm0 : t.dmem =⋆ NautyStatics S (ctxOf G) st false false chain ⋆
      ((OutState os.out O ⋆ (Heap ⋆ R)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        Reserve (nodeStack n level dR) t.regs.rsp.toBitVec)) :=
    fp_conv (by ac_rfl) hcall.2.2
  obtain ⟨hsiSt, hSok, -⟩ := NautyStatics.open hm0
  have hn0 := hSok.n0
  have hnl := hSok.nlt
  have hcall' : SysV.Call (nodeStack n level dR)
      (NautyStatics S (ctxOf G) st false false chain ⋆ (Heap ⋆ (OutState os.out O ⋆ R))) ra t :=
    ⟨hcall.1, hcall.2.1, fp_conv (by ac_rfl) hcall.2.2⟩
  have hED' : nodeStack n level dR < 2 ^ 64 := by simp only [nodeStack, nodeK]; omega
  have hsi := osinv_st2 hn0 hnl h1 hsiSt hnok.1 (ctxOf G)
  have hpf := opf_cmp hn0 hnl h1 hnok.1 (ctxOf G)
  have hncn : ncvOf (ctxOf G) level nc st ≤ n := hpf.numcellsLe
  have hgca := ogca_ct (ctxOf G) nc (hnok.1.2 rfl)
  have hnc1 : 1 ≤ (octOf (ctxOf G) level nc st).2.2.2.noncheaplevel :=
    NautyVerified.Spec.SearchInf.proc_noncheap hnok.1 (ctxOf G) 100
  have hec : 0 ≤ (octOf (ctxOf G) level nc st).2.2.2.eqlevCanon :=
    NautyVerified.Spec.SearchInf.proc_eqlevCanon hnok.1 (ctxOf G) 100
  have hci : (octOf (ctxOf G) level nc st).2.2.2.cosetindex < n :=
    NautyVerified.Spec.SearchInf.proc_cosetindex hnok.1 (ctxOf G) 100
  have hfl : (∀ i < n, (octOf (ctxOf G) level nc st).2.2.2.firstlab[i]! < n) ∧
      ∀ u < n, ∃ i < n, (octOf (ctxOf G) level nc st).2.2.2.firstlab[i]! = u :=
    NautyVerified.Spec.SearchInf.proc_firstlab hnok.1 (ctxOf G) 100
  have hcl : (∀ i < n, (octOf (ctxOf G) level nc st).2.2.2.canonlab[i]! < n) ∧
      ∀ u < n, ∃ i < n, (octOf (ctxOf G) level nc st).2.2.2.canonlab[i]! = u :=
    NautyVerified.Spec.SearchInf.proc_canonlab hnok.1 (ctxOf G) 100
  have hunw : ∀ tg sh, (hexNode false (ctxOf G) level nc st).1 = .unwind tg sh → tg < level :=
    NautyVerified.Spec.SearchInf.nodeOk_unwind_lt hnok.1 (ctxOf G) nautyInf 100 (nodeFuel n level)
  refine ohead_proc dR hdR S (ctxOf G) st false false level chain (OutState os.out O ⋆ R) ra os t _
    hcall' hr8 hT hlc hok h1 ?_
  intro s1 hA1 hT1
  refine orefproc dR hdR hDB ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) st false false chain level nc
    _ s1 os _ (by simp only [nodeStack, nodeK]; omega) hED' hcall.1 hcall.2.1 hrdi hrsi hrdx hrcx h1
    hln hnc hsi hA1 hT1 ?_
  intro s2 hA2 hT2
  refine ocompare_proc ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) st false false chain level nc _ s2
    os _ h1 hln hrdx hA2 hT2 ?_
  intro s3 hA3 hT3
  refine ochoose_proc ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) st false false chain level nc _ s3
    os _ (by simp only [nodeStack, nodeK]; omega) hED' hcall.1 hrdi hrsi hrdx h1 hln hpf hA3 hT3 ?_
  intro s4 hA4 _ hT4
  have hK : ONodeK ⟨t, ra, nodeStack n level dR⟩ G S st level nc chain O R os
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧
        (fun os t os' s =>
          let r := hexNode false (ctxOf G) level nc st
          os'.stdin = os.stdin ∧
          (∃ chain' : List TcNode, level ≤ chain'.length ∧ ChainOk S.M chain' ∧
            chain'.take (level - 1) = chain.take (level - 1) ∧
            SysV.Ret (nodeStack n level dR)
              (NautyStatics S (ctxOf G) r.2 false (exitValue level r.1).2 chain' ⋆
                (OutState os'.out (O ++ decimalLines (emWords (ctxOf G) false level nc st)) ⋆
                  (Heap ⋆ R)))
              ra t s) ∧
          s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level r.1).1 ∧
          (∀ tg sh, r.1 = .unwind tg sh → tg < level) ∧
          Tabs s) os t σ.os σ.m.data) := by
    intro os1 s1 chain' hstdin hlen hok' htk hret hrax hT1
    exact .done _ ⟨rfl, rfl, hstdin, ⟨chain', hlen, hok', htk, oret_conv hret⟩, hrax, hunw, hT1⟩
  have hkret := oleafK_of ⟨t, ra, nodeStack n level dR⟩ G S st level nc chain O R os _ hln hK
  by_cases heq : (octOf (ctxOf G) level nc st).2.2.2.eqlevFirst = level
  · rw [if_pos heq]
    exact hLF ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) chain level _ _ O R _ s4 os _
      (by simp only [nodeStack, nodeK]; omega) hED' hcall.1 (by omega) h1 hln hncn hrdi hrsi hrdx
      hnc1 hgca.2.2 hec hgca.1 hgca.2.1 hci hfl.1 hfl.2 hcl.1 hcl.2 heq hA4 hT4
      (fun hc s' hA' hT' => oint_path dR ⟨t, ra, nodeStack n level dR⟩ G S st level nc
        chain O R s' os _ rfl hED' hcall.1 hrdi hrsi hrdx h1 hln hnok hN hc hA' hT' hK) hkret
  · rw [if_neg heq]
    exact hLS ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) chain level _ _ O R _ s4 os _
      (by simp only [nodeStack, nodeK]; omega) hED' hcall.1 (by omega) h1 hln hncn hrdi hrsi hrdx
      hnc1 hgca.2.2 hec hgca.1 hgca.2.1 hci hcl.1 hcl.2 heq hA4 hT4
      (fun hc s' hA' hT' => oint_path dR ⟨t, ra, nodeStack n level dR⟩ G S st level nc
        chain O R s' os _ rfl hED' hcall.1 hrdi hrsi hrdx h1 hln hnok hN hc hA' hT' hK) hkret

/-- **`nodes_spec`'s `hbody`, `othernode0` half**, given the two leaf-side statements. -/
theorem body_other_at {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Colored n k)
    (S : SLoc) (hLF : OLeafFirst) (hLS : OLeafSecond) :
    ∀ level, level ≤ n → NodesAt dR G S (level + 1) →
      ∀ st nc chain O R ra, nodeSpec dR G false S st level nc chain O R ra :=
  fun level _ hN => body_other_of dR hdR hDB G S level hN hLF hLS

end Track4.Search.Othernode
