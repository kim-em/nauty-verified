import Track4.Sp.Fn.Search.Othernode.ChildM
import Track4.Sp.Fn.Search.Firstpath.Loop
import Track4.Sp.Fn.Search.EmitOff

/-!
# `othernode0`: one vertex of the child loop and the loop (index 320 to 320 or the return)

* `ocR`: `otherChild` as `othernode0` runs it; `oc_fuel`, `oc_unw_lt`, `oc_unw_ge`, `oc_done`.
* `overtex_proc`: from the loop head at 320 with cursor `tv`, either `otherChild` returns `.done`
  and the step at 402 is reached with its cell and state, or it returns `.unwind tg sh`
  (`tg < level`) and the node returns with `eax = tg`, `needshortprune = sh`. `.fuel` is ruled
  out by `nodeOk_noFuel`.
* `oswR`, `oswE`, and `oloop_proc`: the loop by induction on the sweep's fuel.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv dl_app)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (OutState)

attribute [local instance] chunk019_layout

/-- `otherChild` as `othernode0` runs it (`inf = NAUTY_INFINITY`, `tc_level = 100`, the child's
node fuel). -/
abbrev ocR {n : Nat} (ctx : Hex.SparseGraph n) (level nc tc tv1 tv : Nat) (cl : VSet n)
    (st : Search n) : Hex.GraphIso.Nauty.Exit × VSet n × Search n :=
  Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st

section pure
variable {n : Nat} (ctx : Hex.SparseGraph n) (level nc tc tv1 tv : Nat) (cl : VSet n)
  (st : Search n)

theorem oc_fuel (h : (ochR ctx level nc tc tv st).1 = .fuel) :
    ocR ctx level nc tc tv1 tv cl st = (.fuel, cl, oretSt ctx level nc tc tv st) := by
  simp only [ocR, Track4SpSweep.otherChild, ochR, hexNode] at h ⊢
  rw [h]

theorem oc_unw_lt {tg : Nat} {sh : Bool} (h : (ochR ctx level nc tc tv st).1 = .unwind tg sh)
    (hlt : tg < level) :
    ocR ctx level nc tc tv1 tv cl st = (.unwind tg sh, cl, oretSt ctx level nc tc tv st) := by
  simp only [ocR, Track4SpSweep.otherChild, ochR, hexNode] at h ⊢
  rw [h]
  simp only [hlt, ite_true]

theorem oc_unw_ge {tg : Nat} {sh : Bool} (h : (ochR ctx level nc tc tv st).1 = .unwind tg sh)
    (hge : ¬ tg < level) :
    ocR ctx level nc tc tv1 tv cl st = (.done, oprunedCell cl (oretSt ctx level nc tc tv st) sh tv tv1,
      Track4SpSweep.recoverP nautyInf level (oretSt ctx level nc tc tv st)) := by
  simp only [ocR, Track4SpSweep.otherChild, ochR, hexNode] at h ⊢
  rw [h]
  simp only [hge, ite_false, oprunedCell]

theorem oc_done (h : (ochR ctx level nc tc tv st).1 = .done) :
    ocR ctx level nc tc tv1 tv cl st = (.done, oprunedCell cl (oretSt ctx level nc tc tv st) false tv tv1,
      Track4SpSweep.recoverP nautyInf level (oretSt ctx level nc tc tv st)) := by
  simp only [ocR, Track4SpSweep.otherChild, ochR, hexNode] at h ⊢
  rw [h]
  simp only [oprunedCell, Bool.false_eq_true, ite_false]

end pure

set_option maxHeartbeats 8000000 in
/-- **One vertex of the child loop** (index 320 to 402, or the node's return). -/
theorem overtex_proc (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (chain0 : List TcNode) (level nc : Nat) (tc : Int) (tv1 : Nat)
    (O : List UInt8) (R : Mem 64 → Prop) (tv : Nat) (cl : VSet n) (st : Search n)
    (s : MachineData) (os : OS) (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (h1 : 1 ≤ level) (htv1 : tv1 < n)
    (hN : NodesAt dR G S (level + 1))
    (hsw : Track4SpSweep.SweepOkOff G level nc tc.toNat cl (some tv) st)
    (hA : OAtL E S (ctxOf G) false chain0 level nc (OutState os.out O ⋆ R) tc tv1 cl st tv s)
    (hT : Tabs s)
    (kdone : ∀ os1 s1, (ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).1 = .done →
      os1.stdin = os.stdin →
      OAtW E S (ctxOf G) false chain0 level nc
        (OutState os1.out (O ++ decimalLines (emWords (ctxOf G) false (level + 1) (nc + 1)
          (Track4SpSweep.childP false level tc.toNat tv st))) ⋆ R) tc tv1
        (ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).2.1
        (ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).2.2 false tv s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) Gp ⟨⟨s1, chunk019.toExecutable.addrOf 402⟩, os1, none⟩)
    (kunw : ∀ os1 tg sh, (ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).1 = .unwind tg sh →
      os1.stdin = os.stdin → ∀ (chain : List TcNode) (t : MachineData),
      level ≤ chain.length → ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S (ctxOf G) (ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).2.2
        false sh chain ⋆
        (Heap ⋆ (OutState os1.out (O ++ decimalLines (emWords (ctxOf G) false (level + 1) (nc + 1)
          (Track4SpSweep.childP false level tc.toNat tv st))) ⋆ R))) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (tg : Int) → Tabs t →
      Eventually (Proc.step sparseImage) Gp ⟨⟨t, E.ra⟩, os1, none⟩) :
    Eventually (Proc.step sparseImage) Gp ⟨⟨s, chunk019.toExecutable.addrOf 320⟩, os, none⟩ := by
  have hS : S.Ok n := by
    obtain ⟨b, chain, -, -, -, -, -, hB, -⟩ := hA
    have h : s.dmem =⋆ NautyStatics S (ctxOf G) st false false chain ⋆
        (Heap ⋆ (OutState os.out O ⋆ R) ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hn0 := hS.n0
  have hnl := hS.nlt
  have hbd := Track4SpSweep.nodeOk_bounds (sparseNodeOk_childOff hn0 hsw).1
  obtain ⟨htv, -, -⟩ := SweepOkOff₀.pos' hsw.1
  have hD224 : 224 ≤ E.D := by rw [hD]; simp only [nodeStack, nodeK]; omega
  have hl : level + 1 < 2 ^ 31 := by omega
  refine obk_proc E G S false chain0 level nc _ tc tv1 cl st tv s os Gp hD224 hED' hal hlab hptn hl
    hsw.1 hA hT ?_
  intro s2 hBk hT2
  refine ochild_proc dR E G S chain0 level nc tc tv1 O R cl st tv s2 os Gp hD hED' hal hlab hptn hN
    hsw hBk hT2 ?_
  intro os1 s3 hC hT3
  have hstd : os1.stdin = os.stdin := hC.1
  have hnf : (ochR (ctxOf G) level nc tc.toNat tv st).1 ≠ .fuel :=
    NautyVerified.Spec.SearchInf.sparseNodeOk_noFuel hn0 (by show n + 2 < 2000000002; omega)
      (sparseNodeOk_childOff hn0 hsw).1.1 100 hbd.1
  have hub : ∀ tg sh, (ochR (ctxOf G) level nc tc.toNat tv st).1 = .unwind tg sh → tg < level + 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hu⟩ := hC
    exact hu
  refine oret_proc E S (ctxOf G) chain0 level nc tc tv1 O R cl st tv s3 os os1 Gp (by omega) hED'
    hrdx hl htv hC hT3 ?_ ?_
  · -- the return: the child unwound below this level
    intro chain t hlt hlen hok htake hret hrax hTt
    generalize he : (ochR (ctxOf G) level nc tc.toNat tv st).1 = e at hlt hret hrax hnf hub
    cases e with
    | fuel => exact absurd rfl hnf
    | done => simp only [exitValue] at hlt; omega
    | unwind tg sh =>
      simp only [exitValue] at hlt hret hrax
      have hlt' : tg < level := by omega
      have hoc := oc_unw_lt (ctxOf G) level nc tc.toNat tv1 tv cl st he hlt'
      rw [hoc] at kunw
      exact kunw os1 tg sh rfl hstd chain t hlen hok htake hret hrax hTt
  · intro s4 hge hW hT4
    have hsi : SInv (oretSt (ctxOf G) level nc tc.toNat tv st) := by
      obtain ⟨bR, chR', -, -, -, -, -, hBR, -⟩ := hW
      have h : s4.dmem =⋆ NautyStatics S (ctxOf G) (oretSt (ctxOf G) level nc tc.toNat tv st) false
          (exitValue (level + 1) (ochR (ctxOf G) level nc tc.toNat tv st).1).2 chR' ⋆
          (Heap ⋆ (OutState os1.out (O ++ decimalLines (emWords (ctxOf G) false (level + 1) (nc + 1)
            (Track4SpSweep.childP false level tc.toNat tv st))) ⋆ R) ⋆
            ((oframeR E.a).At bR ⋆ Outer E)) :=
        fp_conv (by ac_rfl) (hBR : s4.dmem =⋆ (oframeR E.a).At bR ⋆ (Outer E ⋆ _))
      exact (NautyStatics.open h).1
    have hK : (exitValue (level + 1) (ochR (ctxOf G) level nc tc.toNat tv st).1).2 = true →
        0 < (oretSt (ctxOf G) level nc tc.toNat tv st).autos.size := by
      intro hsh
      generalize he : (ochR (ctxOf G) level nc tc.toNat tv st).1 = e at hsh
      cases e with
      | fuel => simp only [exitValue] at hsh; cases hsh
      | done => simp only [exitValue] at hsh; cases hsh
      | unwind tg sh =>
        simp only [exitValue] at hsh
        subst hsh
        show 0 < (ochR (ctxOf G) level nc tc.toNat tv st).2.autos.size
        refine Track4SpSweep.node_short_autos false (ctxOf G) nautyInf 100
          (nodeFuel n (level + 1)) (level + 1) (nc + 1) _ ?_ he
        show 0 < (oretSt (ctxOf G) level nc tc.toNat tv st).wsCap
        rw [hsi.wsCap]; decide
    refine oafter_proc E S (ctxOf G) chain0 level nc _ tc tv1 cl _ _ tv s4 os1 Gp hD224 hED' hal h1
      hl htv htv1 hptn hrdx hK hW hT4 ?_
    intro s5 hW5 hT5
    generalize he : (ochR (ctxOf G) level nc tc.toNat tv st).1 = e at hge hW5 hnf hub
    cases e with
    | fuel => exact absurd rfl hnf
    | done =>
      have hoc := oc_done (ctxOf G) level nc tc.toNat tv1 tv cl st he
      rw [hoc] at kdone
      exact kdone os1 s5 rfl hstd hW5 hT5
    | unwind tg sh =>
      simp only [exitValue] at hge hW5
      have hge' : ¬ tg < level := by omega
      have hoc := oc_unw_ge (ctxOf G) level nc tc.toNat tv1 tv cl st he hge'
      rw [hoc] at kdone
      exact kdone os1 s5 rfl hstd hW5 hT5

/-- The sweep `othernode0` runs (`node false`'s, with the child's node fuel). -/
abbrev oswR {n : Nat} (ctx : Hex.SparseGraph n) (level nc tc tv1 c : Nat)
    (cur : Option Nat) (cl : VSet n) (st : Search n) : Hex.GraphIso.Nauty.Exit × Nat × Search n :=
  Hex.GraphIso.Nauty.Generic.sweep false (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph ctx) nautyInf 100 (nodeFuel n (level + 1)) c level nc tc tv1 cur cl
    0 st

/-- The words the sweep emits. -/
abbrev oswE {n : Nat} (ctx : Hex.SparseGraph n) (level nc tc tv1 c : Nat)
    (cur : Option Nat) (cl : VSet n) (st : Search n) : List Int :=
  Track4SpEmit.sweepEm (emWords ctx) ctx level nc tc tv1 c cur cl st

section pure2
variable {n : Nat} (ctx : Hex.SparseGraph n) (level nc tc tv1 c tv : Nat) (cl : VSet n)
  (st : Search n)

theorem osw_done (h : (ocR ctx level nc tc tv1 tv cl st).1 = .done) :
    oswR ctx level nc tc tv1 (c + 1) (some tv) cl st =
      oswR ctx level nc tc tv1 c ((ocR ctx level nc tc tv1 tv cl st).2.1.nextElem (some tv))
        (ocR ctx level nc tc tv1 tv cl st).2.1 (ocR ctx level nc tc tv1 tv cl st).2.2 := by
  dsimp only [oswR, ocR] at h ⊢
  rw [Track4SpSweep.sweep_false_some]
  have e : Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st =
      (.done, (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.1,
        (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.2) := by
    rw [← h]
  rw [e]

theorem osw_unw {tg : Nat} {sh : Bool} (h : (ocR ctx level nc tc tv1 tv cl st).1 = .unwind tg sh) :
    oswR ctx level nc tc tv1 (c + 1) (some tv) cl st =
      (.unwind tg sh, 0, (ocR ctx level nc tc tv1 tv cl st).2.2) := by
  dsimp only [oswR, ocR] at h ⊢
  rw [Track4SpSweep.sweep_false_some]
  have e : Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st =
      (.unwind tg sh, (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.1,
        (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.2) := by
    rw [← h]
  conv => lhs; rw [e]

theorem oswE_done (h : (ocR ctx level nc tc tv1 tv cl st).1 = .done) :
    oswE ctx level nc tc tv1 (c + 1) (some tv) cl st =
      emWords ctx false (level + 1) (nc + 1) (Track4SpSweep.childP false level tc tv st) ++
        oswE ctx level nc tc tv1 c ((ocR ctx level nc tc tv1 tv cl st).2.1.nextElem (some tv))
          (ocR ctx level nc tc tv1 tv cl st).2.1 (ocR ctx level nc tc tv1 tv cl st).2.2 := by
  dsimp only [oswE, ocR] at h ⊢
  rw [Track4SpEmit.sweepEm]
  have e : Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st =
      (.done, (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.1,
        (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.2) := by
    rw [← h]
  conv => lhs; rw [e]

theorem oswE_unw {tg : Nat} {sh : Bool} (h : (ocR ctx level nc tc tv1 tv cl st).1 = .unwind tg sh) :
    oswE ctx level nc tc tv1 (c + 1) (some tv) cl st =
      emWords ctx false (level + 1) (nc + 1) (Track4SpSweep.childP false level tc tv st) := by
  dsimp only [oswE, ocR] at h ⊢
  rw [Track4SpEmit.sweepEm]
  have e : Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st =
      (.unwind tg sh, (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.1,
        (Track4SpSweep.otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv cl st).2.2) := by
    rw [← h]
  conv => lhs; rw [e]
  simp only [List.append_nil]

theorem oswR_none : oswR ctx level nc tc tv1 c none cl st = (.done, 0, st) := by
  dsimp only [oswR]; rw [Track4SpSweep.sweep_false_none]

theorem oswE_none : oswE ctx level nc tc tv1 c none cl st = [] := by
  dsimp only [oswE]; cases c <;> rw [Track4SpEmit.sweepEm]

end pure2

set_option maxHeartbeats 8000000 in
/-- **The child loop** (index 320 to the node's return), by induction on the sweep's fuel. -/
theorem oloop_proc (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (chain0 : List TcNode) (level nc : Nat) (tc : Int) (tv1 : Nat) (R : Mem 64 → Prop)
    (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (h1 : 1 ≤ level) (htv1 : tv1 < n)
    (hN : NodesAt dR G S (level + 1)) :
    ∀ (c tv : Nat) (cl : VSet n) (st : Search n) (O : List UInt8) (os : OS) (s : MachineData),
    n < c + tv →
    Track4SpSweep.SweepOkOff G level nc tc.toNat cl (some tv) st →
    OAtL E S (ctxOf G) false chain0 level nc (OutState os.out O ⋆ R) tc tv1 cl st tv s → Tabs s →
    (∀ os1 (chain : List TcNode) (t : MachineData),
      (oswR (ctxOf G) level nc tc.toNat tv1 c (some tv) cl st).1 = .done →
      os1.stdin = os.stdin →
      level ≤ chain.length → ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S (ctxOf G) (oswR (ctxOf G) level nc tc.toNat tv1 c (some tv) cl st).2.2
        false false chain ⋆ (Heap ⋆ (OutState os1.out
          (O ++ decimalLines (oswE (ctxOf G) level nc tc.toNat tv1 c (some tv) cl st)) ⋆ R)))
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) → Tabs t →
      Eventually (Proc.step sparseImage) Gp ⟨⟨t, E.ra⟩, os1, none⟩) →
    (∀ os1 tg sh (chain : List TcNode) (t : MachineData),
      (oswR (ctxOf G) level nc tc.toNat tv1 c (some tv) cl st).1 = .unwind tg sh →
      os1.stdin = os.stdin →
      level ≤ chain.length → ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S (ctxOf G) (oswR (ctxOf G) level nc tc.toNat tv1 c (some tv) cl st).2.2
        false sh chain ⋆ (Heap ⋆ (OutState os1.out
          (O ++ decimalLines (oswE (ctxOf G) level nc tc.toNat tv1 c (some tv) cl st)) ⋆ R)))
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (tg : Int) → Tabs t →
      Eventually (Proc.step sparseImage) Gp ⟨⟨t, E.ra⟩, os1, none⟩) →
    Eventually (Proc.step sparseImage) Gp ⟨⟨s, chunk019.toExecutable.addrOf 320⟩, os, none⟩ := by
  have hED144 : 144 ≤ E.D := by rw [hD]; simp only [nodeStack, nodeK]; omega
  intro c
  induction c with
  | zero =>
    intro tv cl st O os s hc hsw
    have := (SweepOkOff₀.pos' hsw.1).1
    omega
  | succ c ih =>
    intro tv cl st O os s hc hsw hA hT kexit kunw
    have htv := (SweepOkOff₀.pos' hsw.1).1
    refine overtex_proc dR E G S chain0 level nc tc tv1 O R tv cl st s os Gp hD hED' hal
      hlab hptn hrdx h1 htv1 hN hsw hA hT ?_ ?_
    · intro os1 s1 hd hstd hW hT1
      rw [osw_done _ _ _ _ _ _ _ _ _ hd] at kexit kunw
      rw [oswE_done _ _ _ _ _ _ _ _ _ hd] at kexit kunw
      have hS : S.Ok n := by
        obtain ⟨b, chain, -, -, -, -, -, hB, -⟩ := hW
        have h : s1.dmem =⋆ NautyStatics S (ctxOf G) _ false false chain ⋆
            (Heap ⋆ (OutState os1.out (O ++ decimalLines (emWords (ctxOf G) false (level + 1) (nc + 1)
              (Track4SpSweep.childP false level tc.toNat tv st))) ⋆ R) ⋆
              ((oframeR E.a).At b ⋆ Outer E)) :=
          fp_conv (by ac_rfl) (hB : s1.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
        exact (NautyStatics.open h).2.1
      have hsw' : Track4SpSweep.SweepOkOff G level nc tc.toNat
          (ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).2.1
          ((ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).2.1.nextElem (some tv))
          (ocR (ctxOf G) level nc tc.toNat tv1 tv cl st).2.2 :=
        Track4SpSweep.sweepOkOff_next hS.n0 (by show n + 2 < 2000000002; have := hS.nlt; omega) hsw
          (ctxOf G) rfl (nodeFuel n (level + 1)) hd
      refine onx_proc E S (ctxOf G) chain0 level nc _ tc tv1 _ _ tv s1 os1 Gp hED144 hED' hal htv
        hW hT1 ?_ ?_
      · intro v s2 hv hL hT2
        rw [hv] at kexit kunw hsw'
        have hvlt : tv + 1 ≤ v := (Hex.GraphIso.Nauty.VSet.nextElem_some hv).2.1
        refine ih v _ _ (O ++ decimalLines (emWords (ctxOf G) false (level + 1) (nc + 1)
            (Track4SpSweep.childP false level tc.toNat tv st))) os1 s2
          (by omega) hsw' hL hT2 ?_ ?_
        · intro os2 chain t hd2 hstd2 hlen hok htake hret hrax hT3
          rw [dl_app] at hret
          exact kexit os2 chain t hd2 (hstd2.trans hstd) hlen hok htake hret hrax hT3
        · intro os2 tg sh chain t hu2 hstd2 hlen hok htake hret hrax hT3
          rw [dl_app] at hret
          exact kunw os2 tg sh chain t hu2 (hstd2.trans hstd) hlen hok htake hret hrax hT3
      · intro hv chain t hlen hok htake hret hrax hTt
        rw [hv, oswR_none, oswE_none, List.append_nil] at kexit
        exact kexit os1 chain t rfl hstd hlen hok htake hret hrax hTt
    · intro os1 tg sh hu hstd chain t hlen hok htake hret hrax hTt
      rw [osw_unw _ _ _ _ _ _ _ _ _ hu, oswE_unw _ _ _ _ _ _ _ _ _ hu] at kunw
      exact kunw os1 tg sh chain t rfl hstd hlen hok htake hret hrax hTt

end Track4.Sp.Search.Othernode
