import Track4.Fn.T3Refine.PureLoop
import Track4.Lib.Refine

/-!
# The model of `t3_refine` computes HexGraphIso's `refine`

`run_refine` (P1's published statement, `track3/lead/handoffs/P1-model.md`): from contents
holding HexGraphIso's entry state `initSt lab ptn active numcells` under `RefinePre`, the model
`run` succeeds, its final contents hold `refine`'s state, and its `*code` is `refine`'s code.

Proof: the initial list `build` is valid (`build_ok`), the main loop is `refineLoop` with the
same fuel (`loop_sim`, fuel above `refineFuel` by `refineFuel_lt_init`), and the final mash and
`CLEANUP` are HexGraphIso's.
-/

namespace Track3.Refine

open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt Ctx)
open NautyVerified.Proofs.Refine Track3.Refine.Pure

/-- The model's contents `s` hold HexGraphIso's state `st` (the fields `refine`'s contract
observes). -/
structure Holds {n : Nat} (M : Nat) (s : St) (st : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (st.ptn[i]! : Int)
  active : SetRep s.active M st.active
  numcells : s.numcells = (st.numcells : Int)

theorem run_refine {n M level : Nat} (ctx : Ctx n) (gw : Nat → BitVec 64)
    (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) (s : St)
    (hpre : Track4.RefineC.RefinePre n M level lab ptn numcells)
    (hg : ∀ v < n, SetRep (fun w => gw (M * v + w)) M ctx.g[v]!)
    (hs : Holds M s (Track4.RefineC.initSt lab ptn active numcells)) :
    let r := Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells
    ∃ s', run ⟨n, M, level, gw⟩ s = some (s', r.longcode) ∧ Holds M s' r := by
  intro r
  have hn0 := hpre.n0
  let P : Par := ⟨n, M, level, gw⟩
  have hok : Hex.GraphIso.Nauty.StOk n level (Track4.RefineC.initSt lab ptn active numcells) :=
    ⟨hpre.labSize, fun i hi => hpre.labSmall i (by rw [← hpre.labSize]; exact hi), hpre.ptnSize,
      by show ptn[ptn.size - 1]! ≤ level; rw [hpre.ptnSize]; exact hpre.ptnLast⟩
  have hb : Bnd level (Track4.RefineC.initSt lab ptn active numcells) :=
    ⟨hok, hpre.ptnSmall, hn0, hn0⟩
  have hnc : s.numcells = (numcells : Int) := hs.numcells
  have hr : R M { s with count := build P s.ptn P.n 0 0 (upd s.count 0 P.n), hint := 0, maxpos := 0, longcode := s.numcells.toNat }
      (Track4.RefineC.initSt lab ptn active numcells) :=
    ⟨hs.lab, hs.ptn, hs.active, hs.numcells, rfl, rfl,
      by show s.numcells.toNat = numcells; rw [hnc, Int.toNat_natCast]⟩
  have hlist : CellList.ListOk (Cells.cvOf (build P s.ptn P.n 0 0 (upd s.count 0 P.n))) ptn level n :=
    build_ok P hn0 rfl (fun i hi => hs.ptn i (by show i < n; have : P.n = n := rfl; omega))
      hpre.ptnLast s.count
  obtain ⟨s', h1, h2⟩ := loop_sim (ctx := ctx) (P := P) rfl rfl hpre.levlt hpre.nM hg (4 * P.n + 8) _ _
    (NautyVerified.Spec.refineFuel_lt_init _) hr hlist hb
  refine ⟨{ s' with longcode := mash s'.longcode s'.numcells.toNat }, ?_, ?_⟩
  · show (match loop P (4 * P.n + 8) _ with
      | none => none
      | some s => some ({ s with longcode := mash s.longcode s.numcells.toNat },
          cleanup (mash s.longcode s.numcells.toNat))) = _
    rw [h1]
    have e1 : s'.longcode = _ := h2.longcode
    have e2 : s'.numcells = _ := h2.numcells
    show some (_, cleanup (mash s'.longcode s'.numcells.toNat)) = some (_, r.longcode)
    rw [e1, e2, Int.toNat_natCast]
    rfl
  · exact ⟨h2.lab, h2.ptn, h2.active, h2.numcells⟩

end Track3.Refine
