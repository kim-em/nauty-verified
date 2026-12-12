import Track4.Fn.Refine.Start
import Track4.Fn.Refine.Pure
import HexGraphIso.Nauty.Spec.Equivariance

/-!
# `refine`'s assembly

The `while` loop by induction on HexGraphIso's fuel (`refineLoop`, with `refineFuel st < F`):
each turn is `SegPick`, `SegStep`, one of the passes, and `segPassEnd`. Then `refine`'s whole
run: the prologue, the start, the loop, the epilogue, and the contract. The segments are taken as
arguments here (each is proved in its own file); `Track4.Fn.Refine` instantiates them.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt refineFuel refineLoop_stop refineLoop_next refineFuel_lt_init)
open Hex.GraphIso.Nauty (VSet RefineSt Ctx refineLoop refineStep pickSplit_lt)

/-- The loop's result at `L40871a`. -/
def LoopEnd (t : MachineData) (P : RP) (st : RefineSt P.n) (st' : MachineState) : Prop :=
  st'.pc = dA 656 ∧ ∃ V', FinB t P st V' st'.data

/-- After a pass: the loop test, then the remaining turns (`ih`). -/
theorem mn_after {t : MachineData} {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} {F : Nat} (hF : Fixed t P ctx)
    (ih : ∀ (st : RefineSt P.n) (V : BV) (s : MachineData), refineFuel st < F →
      Head t P st V s →
      Eventually (step1 denseProg.toExecutable) (LoopEnd t P (refineLoop ctx P.level F st))
        ⟨s, dA 66⟩)
    {st : RefineSt P.n} {V : BV} {s : MachineData} (hfG : refineFuel st < F)
    (hout : Out t P st V s) :
    Eventually (step1 denseProg.toExecutable) (LoopEnd t P (refineLoop ctx P.level F st))
      ⟨s, dA 458⟩ := by
  refine eventually_trans _ _ _ _ (segPassEnd t P ctx st V s hF hout) ?_
  rintro ⟨d, pc⟩ (⟨hpc, _, V4, hH⟩ | ⟨hpc, hge, V4, hfin⟩)
  · simp only at hpc; subst hpc; exact ih st V4 d hfG hH
  · simp only at hpc; subst hpc
    refine .done _ ⟨rfl, V4, ?_⟩
    rw [refineLoop_stop ctx P.level st (Or.inl (by omega))]
    exact finB_of_fin hfin

/-- **The `while` loop** from its head, by induction on the fuel. -/
theorem mn_loop (hPick : SegPick) (hStep : SegStep) (hTriv : SegTrivial) (hNt : SegNontrivial)
    (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (hF : Fixed t P ctx) :
    ∀ (F : Nat) (st : RefineSt P.n) (V : BV) (s : MachineData), refineFuel st < F →
      Head t P st V s →
      Eventually (step1 denseProg.toExecutable) (LoopEnd t P (refineLoop ctx P.level F st))
        ⟨s, dA 66⟩ := by
  intro F
  induction F with
  | zero => intro st V s h; omega
  | succ F ih =>
    intro st V s hfuel hH
    refine eventually_trans _ _ _ _ (hPick t P ctx st V s hF hH) ?_
    rintro ⟨d, pc⟩ (⟨hpc, hnone, V1, hfin⟩ |
      ⟨hpc, s1, hsome, V1, hat, hrep, h14, hdx, hcx, hax, h15⟩)
    · simp only at hpc; subst hpc
      refine .done _ ⟨rfl, V1, ?_⟩
      rw [refineLoop_stop ctx P.level st (Or.inr hnone)]
      exact finB_of_fin hfin
    · simp only at hpc; subst hpc
      have hs1 : s1 < P.n := pickSplit_lt hsome
      obtain ⟨G, hG, hfG, hloop⟩ := refineLoop_next ctx P.level hfuel hH.lt hsome
      obtain rfl : G = F := by omega
      rw [hloop]
      refine eventually_trans _ _ _ _
        (hStep t P ctx st s1 V1 d hF hat hrep hH.sti hH.lt hs1 h14 hdx hcx hax h15) ?_
      rintro ⟨d2, pc2⟩ (⟨hpc2, htr, V2, hin⟩ | ⟨hpc2, hnt, V2, hin⟩)
      · simp only at hpc2; subst hpc2
        refine eventually_trans _ _ _ _
          (hTriv t P ctx _ s1 V2 d2 hF hin (pu_sti_step hH.sti s1) hH.lt hs1) ?_
        rintro ⟨d3, pc3⟩ ⟨hpc3, V3, hout⟩
        simp only at hpc3; subst hpc3
        have e : Hex.GraphIso.Nauty.refineTrivial ctx P.level s1 (stepSt P.level s1 st) =
            refineStep ctx P.level s1 st := by
          rw [refineStep_eq, if_pos htr]
        rw [e] at hout
        exact mn_after hF ih hfG hout
      · simp only at hpc2; subst hpc2
        refine eventually_trans _ _ _ _
          (hNt t P ctx (ntSt P.level s1 st) _ V2 d2 hF hin (pu_sti_nt hH.sti s1) hH.lt) ?_
        rintro ⟨d3, pc3⟩ ⟨hpc3, V3, hout⟩
        simp only at hpc3; subst hpc3
        have e : Hex.GraphIso.Nauty.refineNontrivial.go ctx P.level
            (Hex.GraphIso.Nauty.worksetOf P.n st.lab s1
              (Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1))
            (Hex.GraphIso.Nauty.cells (ntSt P.level s1 st).ptn P.level P.n) (ntSt P.level s1 st) =
            refineStep ctx P.level s1 st := by
          rw [refineStep_eq, if_neg hnt, pu_nontrivial_eq]
        rw [e] at hout
        exact mn_after hF ih hfG hout

/-- The final state's arrays in `V`, and `refine`'s return with `code` stored. -/
def RunEnd (t : MachineData) (P : RP) (st : RefineSt P.n) (st' : MachineState) : Prop :=
  ∃ V, (∀ i < P.n, V.lab i = (st.lab[i]! : Int)) ∧ (∀ i < P.n, V.ptn i = (st.ptn[i]! : Int)) ∧
    V.nc = (st.numcells : Int) ∧ SetRep V.aw P.M st.active ∧ st.lab.size = P.n ∧
    st.ptn.size = P.n ∧
    Done t P V (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells)) st'

theorem mn_end {t : MachineData} {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} (hF : Fixed t P ctx)
    {st : RefineSt P.n} {V : BV} {s : MachineData} (h : FinB t P st V s) :
    Eventually (step1 denseProg.toExecutable) (RunEnd t P st) ⟨s, dA 656⟩ :=
  eventually_weaken _ _ _ _
    (fun _ hd => ⟨V, h.lab, h.ptn, h.nc, h.act, h.sti.labSize, h.sti.ptnSize, hd⟩)
    (segFinishB t P ctx st V s hF h)

/-- **From `L407df6` to the return**: the start, the loop (fuel `4 n + 8`), the epilogue. -/
theorem mn_run (hPick : SegPick) (hStep : SegStep) (hTriv : SegTrivial) (hNt : SegNontrivial)
    (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (s : MachineData) (hF : Fixed t P ctx)
    (hS : Start t P (RefineC.initSt lab ptn active numcells) V s)
    (hI : StI P (RefineC.initSt lab ptn active numcells)) :
    Eventually (step1 denseProg.toExecutable)
      (RunEnd t P (refineLoop ctx P.level (4 * P.n + 8) (RefineC.initSt lab ptn active numcells)))
      ⟨s, dA 50⟩ := by
  have h0 := xfer (StPost t P (RefineC.initSt lab ptn active numcells)) 50 (by omega) s
    fun {_} => st_prog t P ctx _ V s hF hS hI rfl rfl rfl
  refine eventually_trans _ _ _ _ h0 ?_
  rintro ⟨d, pc⟩ (⟨hpc, _, V1, hH⟩ | ⟨hpc, hge, V1, hfin⟩)
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (mn_loop hPick hStep hTriv hNt t P ctx hF (4 * P.n + 8) _ V1 d
      (refineFuel_lt_init _) hH) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, V2, hfin2⟩
    simp only at hpc2; subst hpc2
    exact mn_end hF hfin2
  · simp only at hpc; subst hpc
    rw [refineLoop_stop ctx P.level (RefineC.initSt lab ptn active numcells) (Or.inl (by simp only [RefineC.initSt] at hge ⊢; omega))]
    exact mn_end hF hfin

/-- **`refine`'s contract** from the segments. -/
theorem mn_contract (hPro : SegPrologue) (hPick : SegPick) (hStep : SegStep)
    (hTriv : SegTrivial) (hNt : SegNontrivial) (d : Nat) (hd : 280 ≤ d) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n)
    (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    RefineC.RefineContract denseRefine d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra := by
  intro os t hpre
  refine hPro d hd ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R
    ra os t _ hpre ?_
  intro pW pS pB nb Other V s hF hS hC
  have hI := pu_sti_init (P := mkP n M level t ra g gw pl pp pnc pcnt pact pcode pW pS pB nb Other)
    (active := active) hpre.2.2.2.2.2.2.2.2.2
  have hrun := mn_run hPick hStep hTriv hNt t (mkP n M level t ra g gw pl pp pnc pcnt pact pcode pW pS pB nb Other) ctx lab ptn active numcells V s hF hS hI
  rw [← denseImage_exe] at hrun
  refine lift hrun ?_
  rintro ⟨d', pc'⟩ ⟨V', hl, hp, hnc, hact, hls, hps, hpc, hret, _⟩
  refine .done _ ⟨rfl, hpc, rfl, hret.1, hret.2.1, hret.2.2.1, ?_⟩
  exact hC _ V' _ _ hl hp hnc hact hls hps hret.2.2.2

end Track4.Fn.RefineP
