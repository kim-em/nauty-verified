import Track4.Fn.Search.Firstpath.After

/-!
# `firstpathnode0`: one vertex of the child loop (index 147 to 135 or 285)

* `fcR`, `vEm`: `firstChild` as `firstpathnode0` runs it, and the vertex's emitted words.
* `fc_skip`, `fc_child`: `firstChild` when `tv` is not / is its orbit's representative.
* `vertex_proc`: from the loop head at 147 with cursor `tv`, either `firstChild` returns `.done`
  and the advance at 135 is reached with its cell and state, or it returns `.unwind tg sh`
  (`tg < level`) and the epilogue at 285 is reached with `eax = tg`, `needshortprune = sh`.
  `.fuel` is ruled out by `nodeOk_noFuel`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open Track4.IO (OutState)

/-- `firstChild` as `firstpathnode0` runs it (`inf = NAUTY_INFINITY`, `tc_level = 100`, the
child's node fuel). -/
abbrev fcR {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level ncv tc tv1 tv : Nat) (cl : VSet n)
    (s' : Search n) : Hex.GraphIso.Nauty.Exit × VSet n × Search n :=
  Track4Sweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s'

/-- The words one vertex of the sweep emits (`sweepEmFirst`'s per-vertex term). -/
abbrev vEm {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level ncv tc tv1 tv : Nat) (s' : Search n) :
    List Int :=
  if s'.orbits[tv]! == tv then
    emWords ctx (tv == tv1) (level + 1) (ncv + 1) (Hex.GraphIso.Nauty.child true level tc tv s')
  else []

theorem fc_skip {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level ncv tc tv1 tv : Nat) (cl : VSet n)
    (s' : Search n) (h : ¬ s'.orbits[tv]! = tv) :
    fcR ctx level ncv tc tv1 tv cl s' = (.done, cl, s') := by
  simp [Track4Sweep.firstChild, h]

theorem fc_child {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level ncv tc tv1 tv : Nat) (cl : VSet n)
    (s' : Search n) (h : s'.orbits[tv]! = tv) :
    fcR ctx level ncv tc tv1 tv cl s' =
      match (chR ctx level ncv tc tv1 tv s').1 with
      | .fuel => (.fuel, cl, retSt ctx level ncv tc tv1 tv s')
      | .unwind target short =>
        if target < level then (.unwind target short, cl, retSt ctx level ncv tc tv1 tv s') else
          (.done, (if short then Hex.GraphIso.Nauty.shortprune cl (retSt ctx level ncv tc tv1 tv s')
            else cl), Hex.GraphIso.Nauty.recover nautyInf level (retSt ctx level ncv tc tv1 tv s'))
      | .done => (.done, cl, Hex.GraphIso.Nauty.recover nautyInf level (retSt ctx level ncv tc tv1 tv s')) := by
  simp only [fcR, Track4Sweep.firstChild, h, beq_self_eq_true, ite_true]
  rfl

theorem retSt_autos {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level ncv tc tv1 tv : Nat)
    (s' : Search n) :
    (retSt ctx level ncv tc tv1 tv s').autos = (chR ctx level ncv tc tv1 tv s').2.autos ∧
      (retSt ctx level ncv tc tv1 tv s').wsCap = (chR ctx level ncv tc tv1 tv s').2.wsCap := by
  simp only [retSt]
  split <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 8000000 in
/-- **One vertex of the child loop** (index 147 to 135 or 285). -/
theorem vertex_proc (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : SLoc)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat)
    (O : List UInt8) (R : Mem 64 → Prop) (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat)
    (s : MachineData) (os : OS) (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (htc0 : 0 ≤ tc) (h1 : 1 ≤ level) (htv1 : tv1 < n)
    (hN : NodesAt dR G S (level + 1))
    (hsw : Track4Sweep.SweepOkFirst G level ncv tc.toNat tv1 cl (some tv) s')
    (hA : AtHead E S (ctxOf G) (tv == tv1) false chain0 level ncv tc tv1 tcsz
      (OutState os.out O ⋆ R) tv cl s' idx s) (hT : Tabs s)
    (kdone : ∀ os1 s1, (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').1 = .done →
      os1.stdin = os.stdin →
      AtMid E S (ctxOf G) false false chain0 level ncv tc tv1 tcsz
        (OutState os1.out (O ++ decimalLines (vEm (ctxOf G) level ncv tc.toNat tv1 tv s')) ⋆ R) tv
        (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.1
        (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.2 idx s1 → Tabs s1 →
      Eventually (Proc.step denseImage) Gp
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 135)⟩, os1, none⟩)
    (kunw : ∀ os1 s1 tg sh, (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').1 = .unwind tg sh →
      os1.stdin = os.stdin →
      AtRet E S (ctxOf G) chain0 level ncv tc tv1 tcsz
        (OutState os1.out (O ++ decimalLines (vEm (ctxOf G) level ncv tc.toNat tv1 tv s')) ⋆ R) tv cl
        (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.2 sh idx (tg : Int) s1 → Tabs s1 →
      Eventually (Proc.step denseImage) Gp
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 285)⟩, os1, none⟩) :
    Eventually (Proc.step denseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 147)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc', htcsz,
    hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12⟩ := hA
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S (ctxOf G) s' (tv == tv1) false chain ⋆
        (Heap ⋆ (OutState os.out O ⋆ R) ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hn0 := hS.n0
  have hnl := hS.nlt
  have hbd := Track4Sweep.nodeOk_bounds (Track4Sweep.denseNodeOk_child hn0 hsw).1
  obtain ⟨htv, -, -⟩ := Track4Sweep.SweepOkFirst.pos hsw
  have hD224 : 224 ≤ E.D := by rw [hD]; simp only [nodeStack, nodeK]; omega
  have hl : level + 1 < 2 ^ 31 := by omega
  refine run020 (seg_h0 E b s S (ctxOf G) s' (tv == tv1) false chain _ tv htv hr12 hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g1, g2, gm, g3, g4, g5, g6, g7, g13, gdx, gax⟩ hT1
  simp only at hpc g1 g2 gm g3 g4 g5 g6 g7 g13 gdx gax hT1
  subst hpc
  have hB1 : Body E b (NautyStatics S (ctxOf G) s' (tv == tv1) false chain ⋆
      (Heap ⋆ (OutState os.out O ⋆ R))) t1 := by
    unfold Body; rw [gm]; exact hB
  have hH1 : AtHead E S (ctxOf G) (tv == tv1) false chain0 level ncv tc tv1 tcsz
      (OutState os.out O ⋆ R) tv cl s' idx t1 :=
    ⟨b, chain, nd, tw, hnd, hok, htake, hB1, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc', htcsz,
      hrep, hnd2, by rw [g1]; exact hrsp, by rw [g2]; exact hdf, by rw [g7]; exact hr15,
      by rw [g6]; exact hr14, by rw [g3]; exact hrbx, by rw [g4]; exact hrbp,
      by rw [g5]; exact hr12⟩
  by_cases ho : s'.orbits[tv]! = tv
  · rw [if_pos ho]
    have hvem : vEm (ctxOf G) level ncv tc.toNat tv1 tv s' =
        emWords (ctxOf G) (tv == tv1) (level + 1) (ncv + 1)
          (Hex.GraphIso.Nauty.child true level tc.toNat tv s') := by
      simp only [vEm, ho, beq_self_eq_true, ite_true]
    rw [hvem] at kdone kunw
    rw [fc_child _ _ _ _ _ _ _ _ ho] at kdone kunw
    refine bk_proc E G S (tv == tv1) false chain0 level ncv tc tv1 tcsz _ tv cl s' idx t1 os Gp
      hD224 hED' hal hlab hptn htc0 hl hsw hH1 gdx g13 hT1 ?_
    intro s2 hBk hT2
    refine fx_proc E S (ctxOf G) (tv == tv1) false chain0 level ncv tc tv1 tcsz _ tv cl s' idx s2 os
      Gp hD224 hED' htv htv1 (by omega) (by omega) hBk hT2 ?_
    intro s3 hFx hT3
    refine child_proc dR E G S chain0 level ncv tc tv1 tcsz O R tv cl s' idx s3 os Gp hD hED' hal
      hlab hptn hN hsw hFx hT3 ?_
    intro os1 s4 hC hT4
    have hstd : os1.stdin = os.stdin := hC.1
    have hub : ∀ tg sh, (chR (ctxOf G) level ncv tc.toNat tv1 tv s').1 = .unwind tg sh →
        tg < level + 1 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hu⟩ := hC
      exact hu
    refine ret_proc E S (ctxOf G) chain0 level ncv tc tv1 tcsz O R tv cl s' idx s4 os os1 Gp hrdx hl
      htv (by omega) hC hT4 ?_
    intro s5 hR hT5
    have hnf : (chR (ctxOf G) level ncv tc.toNat tv1 tv s').1 ≠ .fuel :=
      NautyVerified.Spec.SearchInf.nodeOk_noFuel hn0 (by show n + 2 < 2000000002; omega)
        (Track4Sweep.denseNodeOk_child hn0 hsw).1 (ctxOf G) 100 hbd.1
    generalize he : (chR (ctxOf G) level ncv tc.toNat tv1 tv s').1 = e at hR kdone kunw hub hnf ⊢
    cases e with
    | fuel => exact absurd rfl hnf
    | done =>
      rw [if_neg (show ¬ ((exitValue (level + 1) .done).1 < (level : Int)) by
        simp only [exitValue]; omega)]
      exact after_proc E S (ctxOf G) chain0 level ncv tc tv1 tcsz _ tv cl _ false idx _ s5 os1 Gp
        (by omega) hED' hal h1 hl htv hptn hrdx (fun h => by cases h) hR hT5
        fun s6 hM hT6 => kdone os1 s6 rfl hstd hM hT6
    | unwind tg sh =>
      have htg := hub tg sh rfl
      by_cases hlt : tg < level
      · rw [if_pos (show (exitValue (level + 1) (.unwind tg sh)).1 < (level : Int) by
          simp only [exitValue]; omega)]
        simp only [hlt, ite_true] at kunw
        exact kunw os1 s5 tg sh rfl hstd hR hT5
      · rw [if_neg (show ¬ ((exitValue (level + 1) (.unwind tg sh)).1 < (level : Int)) by
          simp only [exitValue]; omega)]
        simp only [hlt, ite_false] at kdone
        have hK : sh = true → 0 < (retSt (ctxOf G) level ncv tc.toNat tv1 tv s').autos.size := by
          intro hsh
          subst hsh
          obtain ⟨bR, chR', -, -, -, -, -, -, hBR, -⟩ := hR
          have hsi : SInv (retSt (ctxOf G) level ncv tc.toNat tv1 tv s') := by
            have h : s5.dmem =⋆ NautyStatics S (ctxOf G) (retSt (ctxOf G) level ncv tc.toNat tv1 tv s')
                false true chR' ⋆ (Heap ⋆ (OutState os1.out (O ++ decimalLines (emWords (ctxOf G)
                  (tv == tv1) (level + 1) (ncv + 1)
                  (Hex.GraphIso.Nauty.child true level tc.toNat tv s'))) ⋆ R) ⋆
                  ((frameR E.a).At bR ⋆ Outer E)) :=
              fp_conv (by ac_rfl) (hBR : s5.dmem =⋆ (frameR E.a).At bR ⋆ (Outer E ⋆ _))
            exact (NautyStatics.open h).1
          rw [(retSt_autos _ _ _ _ _ _ _).1]
          refine Track4Sweep.node_short_autos (tv == tv1) (ctxOf G) nautyInf 100
            (nodeFuel n (level + 1)) (level + 1) (ncv + 1) _ ?_ he
          rw [← (retSt_autos _ _ _ _ _ _ _).2, hsi.wsCap]; decide
        exact after_proc E S (ctxOf G) chain0 level ncv tc tv1 tcsz _ tv cl _ sh idx _ s5 os1 Gp
          (by omega) hED' hal h1 hl htv hptn hrdx hK hR hT5
          fun s6 hM hT6 => kdone os1 s6 (by trivial) hstd hM hT6
  · rw [if_neg ho]
    have hne : tv ≠ tv1 := by
      rintro rfl
      have := Track4Sweep.SweepOkFirst.orb_tv1 hsw
      simp [ho] at this
    have hpre : (tv == tv1) = false := by simp [hne]
    have hvem : vEm (ctxOf G) level ncv tc.toNat tv1 tv s' = [] := by
      simp only [vEm, ho, beq_iff_eq, ite_false]
    rw [hvem, fc_skip _ _ _ _ _ _ _ _ ho] at kdone
    rw [hpre] at hH1
    have e0 : O ++ decimalLines [] = O := by simp [decimalLines]
    rw [e0] at kdone
    exact kdone os t1 rfl rfl ⟨hH1, gax⟩ hT1

end Track4.Search.Firstpath
