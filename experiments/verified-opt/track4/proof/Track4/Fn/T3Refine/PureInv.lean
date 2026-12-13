import Track4.Fn.T3Refine.PureMain

/-!
# The main-loop invariant of the model, for the Kraken composition

`Inv n P level k s`: the model state `s` at the main loop head (`.Lmain`) with `k` iterations of
fuel left holds a HexGraphIso state from which `refineLoop` has fuel `k` to spare, with a valid
cell list and the bounds. `inv_init`: it holds after the list build at `run`'s start.
`inv_step`: one iteration of the model's `loop` succeeds and keeps it. `inv_glob`: the facts about
the model state the machine code needs (State.lean's `Glob`, with `numcells < 2 n`; `numcells ≤ n`
does not follow from `RefinePre`, whose `numcells` need not be the number of cells).
-/

namespace Track3.Refine

open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt Ctx)
open NautyVerified.Proofs.Refine Track3.Refine.Pure

/-- The main-loop invariant. -/
def Inv (n : Nat) (P : Par) (level : Nat) (k : Nat) (s : St) : Prop :=
  ∃ st : RefineSt n, R P.m s st ∧ CellList.ListOk (Cells.cvOf s.count) st.ptn level n ∧
    Bnd level st ∧ st.numcells < 2 * n ∧ NautyVerified.Spec.refineFuel st < k

theorem trivialCell_nc {n : Nat} (level : Nat) (gRow : VSet n) (c e : Nat) (st : RefineSt n) :
    (Hex.GraphIso.Nauty.trivialCell level gRow c e st).numcells ≤ st.numcells + 1 := by
  unfold Hex.GraphIso.Nauty.trivialCell Hex.GraphIso.Nauty.trivialSplit
  split
  · omega
  · split
    · split <;> split <;> simp
    · simp

theorem passGo_trivial_nc {n : Nat} (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) :
    ∀ F c (st : RefineSt n),
      (CellList.passGo (Hex.GraphIso.Nauty.trivialCell level gRow) ptn0 level n F c st).numcells ≤
        st.numcells + F
  | 0, _, _ => by simp [CellList.passGo]
  | F + 1, c, st => by
    rw [CellList.passGo]
    split
    · have := passGo_trivial_nc level gRow ptn0 F (Hex.GraphIso.Nauty.cellEnd ptn0 level c + 1)
        (Hex.GraphIso.Nauty.trivialCell level gRow c (Hex.GraphIso.Nauty.cellEnd ptn0 level c) st)
      have := trivialCell_nc level gRow c (Hex.GraphIso.Nauty.cellEnd ptn0 level c) st
      omega
    · omega

theorem refineTrivial_nc {n : Nat} (ctx : Ctx n) (level split1 : Nat) (st : RefineSt n) :
    (Hex.GraphIso.Nauty.refineTrivial ctx level split1 st).numcells ≤ st.numcells + n := by
  rw [Hex.GraphIso.Nauty.refineTrivial_eq_fast, Hex.GraphIso.Nauty.refineTrivialFast,
    CellList.trivialGo_eq]
  exact passGo_trivial_nc _ _ _ _ _ _

/-- The invariant at the loop's entry: `run`'s state after the list build. -/
theorem inv_init {n M level : Nat} (gw : Nat → BitVec 64)
    (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) (s : St)
    (hpre : Track4.RefineC.RefinePre n M level lab ptn numcells)
    (hs : Holds M s (Track4.RefineC.initSt lab ptn active numcells)) :
    Inv n ⟨n, M, level, gw⟩ level (4 * n + 8)
      { s with count := build ⟨n, M, level, gw⟩ s.ptn n 0 0 (upd s.count 0 n), hint := 0, maxpos := 0, longcode := s.numcells.toNat } := by
  have hn0 := hpre.n0
  have hok : Hex.GraphIso.Nauty.StOk n level (Track4.RefineC.initSt lab ptn active numcells) :=
    ⟨hpre.labSize, fun i hi => hpre.labSmall i (by rw [← hpre.labSize]; exact hi), hpre.ptnSize,
      by show ptn[ptn.size - 1]! ≤ level; rw [hpre.ptnSize]; exact hpre.ptnLast⟩
  have hnc : s.numcells = (numcells : Int) := hs.numcells
  refine ⟨Track4.RefineC.initSt lab ptn active numcells,
    ⟨hs.lab, hs.ptn, hs.active, hs.numcells, rfl, rfl,
      by show s.numcells.toNat = numcells; rw [hnc, Int.toNat_natCast]⟩,
    build_ok ⟨n, M, level, gw⟩ hn0 rfl (fun i hi => hs.ptn i (by have : i ≤ n - 1 := hi; omega))
      hpre.ptnLast s.count,
    ⟨hok, hpre.ptnSmall, hn0, hn0⟩, by show numcells < 2 * n; have := hpre.ncle; omega,
    NautyVerified.Spec.refineFuel_lt_init _⟩

/-- **One main-loop iteration** of the model (`loop`'s body when the guard holds and `pick`
chooses `split1`) succeeds and keeps the invariant. -/
theorem inv_step {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (hn : P.n = n)
    (hl : P.level = level) (hlv : level < 2147483648) (hnM : n ≤ 64 * P.m)
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!) {k : Nat} {s : St}
    (hI : Inv n P level (k + 1) s) (hnc : s.numcells < P.n) {split1 : Nat}
    (hp : pick P.m s.active s.hint.toNat = some split1) :
    ∃ s1, pass P split1 (cellEnd s.ptn P.level (P.n - split1) split1)
        { s with active := delElt s.active split1, longcode := mash s.longcode (split1 + cellEnd s.ptn P.level (P.n - split1) split1) } = some s1 ∧
      Inv n P level k s1 := by
  obtain ⟨st, hr, hlist, hb, -, hF⟩ := hI
  have hok := hb.ok
  have hnc' : s.numcells = (st.numcells : Int) := hr.numcells
  have hnc2 : st.numcells < n := by omega
  have hht : s.hint.toNat = st.hint := by
    rw [show s.hint = (st.hint : Int) from hr.hint, Int.toNat_natCast]
  rw [hht, pick_eq (a := s.active) hr.active hb.hint] at hp
  have h1n : split1 < n := Hex.GraphIso.Nauty.pickSplit_lt hp
  have hFs := NautyVerified.Spec.refineFuel_step ctx level hnc2 hp
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  have hce : cellEnd s.ptn P.level (P.n - split1) split1 =
      Hex.GraphIso.Nauty.cellEnd st.ptn level split1 := by
    rw [cellEnd_eq, hl, Hex.GraphIso.Nauty.cellEnd, hok.ptnSize, hn]
    exact Cells.cellEnd_eq s.ptn st.ptn level split1 (fun j _ h2 => hr.ptn j h2)
      _ _ (Nat.le_refl _) (by omega)
  obtain ⟨e1, e2, -, -⟩ := NautyVerified.Spec.cellEnd_spec hok.ptnSize h1n hend
  rw [hce]
  have hstep : Hex.GraphIso.Nauty.refineStep ctx level split1 st =
      if split1 == Hex.GraphIso.Nauty.cellEnd st.ptn level split1 then
        Hex.GraphIso.Nauty.refineTrivial ctx level split1
          { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + Hex.GraphIso.Nauty.cellEnd st.ptn level split1) }
      else Hex.GraphIso.Nauty.refineNontrivial ctx level split1 (Hex.GraphIso.Nauty.cellEnd st.ptn level split1)
          { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + Hex.GraphIso.Nauty.cellEnd st.ptn level split1) } := rfl
  rw [hstep] at hFs
  generalize Hex.GraphIso.Nauty.cellEnd st.ptn level split1 = split2 at e1 e2 hFs ⊢
  have hr2 : R P.m { s with active := delElt s.active split1, longcode := mash s.longcode (split1 + split2) }
      { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + split2) } :=
    ⟨hr.lab, hr.ptn, Cells.setRep_delElt hr.active split1, hr.numcells, hr.hint, hr.maxpos,
      by show mash s.longcode _ = Hex.GraphIso.Nauty.mash st.longcode _
         rw [show s.longcode = (prj s).longcode from rfl, hr.longcode]; rfl⟩
  have hb2 : Bnd level { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + split2) } :=
    ⟨⟨hok.labSize, hok.labOk, hok.ptnSize, hok.ptnEnd⟩, hb.ptn, hb.hint, hb.maxpos⟩
  by_cases h12 : split1 = split2
  · subst h12
    rw [ite_eq_left (by simp)] at hFs
    obtain ⟨s', h1, h2, h3, h4⟩ := pass_triv (ctx := ctx) hn hl hlv hg hb2 h1n hr2 hlist
    refine ⟨s', h1, _, h2, h3, h4, ?_, by omega⟩
    have := refineTrivial_nc ctx level split1
      { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + split1) }
    simp only at this; omega
  · rw [ite_eq_right (by simpa using h12)] at hFs
    have h12' : split1 < split2 := by omega
    obtain ⟨s', h1, h2, h3⟩ := pass_nt (ctx := ctx) hn hl hnM hg hb2.ok h12' e2 hr2 hlist
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := Cells.refineNontrivial_bounds (ctx := ctx) hb2.ok hb2.ptn
      hlv hnc2 hb2.hint hb2.maxpos h12' e2
    exact ⟨s', h1, _, h2, h3, ⟨b1, b2, b4, b5⟩, b3, by omega⟩

/-- The facts about a model state at the loop head that the machine code needs. -/
theorem inv_glob {n : Nat} {level : Nat} {P : Par} (hn : P.n = n)
    (hl : P.level = level) {k : Nat} {s : St} (hI : Inv n P level k s) :
    (∀ i < n, 0 ≤ s.lab i ∧ s.lab i < n) ∧ (∀ i < n, 0 ≤ s.ptn i ∧ s.ptn i < 2147483648) ∧
      s.ptn (n - 1) ≤ P.level ∧ (0 ≤ s.numcells ∧ s.numcells < 2 * n) ∧
      (0 ≤ s.hint ∧ s.hint < n) ∧ (0 ≤ s.maxpos ∧ s.maxpos < n) := by
  obtain ⟨st, hr, -, hb, hnc, -⟩ := hI
  have hok := hb.ok
  have h0 : 0 < n := by have := hok.ptnSize; have := hb.hint; omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := hok.labOk i (by rw [hok.labSize]; exact hi)
    rw [show s.lab i = (prj s).lab i from rfl, hr.lab i hi]; omega
  · have := hb.ptn i hi
    rw [show s.ptn i = (prj s).ptn i from rfl, hr.ptn i hi]; omega
  · have := hok.ptnEnd; rw [hok.ptnSize] at this
    rw [show s.ptn (n - 1) = (prj s).ptn (n - 1) from rfl, hr.ptn _ (by omega), hl]; omega
  · rw [show s.numcells = (prj s).numcells from rfl, hr.numcells]; omega
  · have := hb.hint; rw [show s.hint = (prj s).hint from rfl, hr.hint]; omega
  · have := hb.maxpos; rw [show s.maxpos = (prj s).maxpos from rfl, hr.maxpos]; omega

end Track3.Refine
