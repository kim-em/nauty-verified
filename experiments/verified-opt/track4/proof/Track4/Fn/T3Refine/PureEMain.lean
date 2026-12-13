import Track4.Fn.T3Refine.PureED
import Track4.Fn.T3Refine.PureInv

/-!
# The CT3 model computes HexGraphIso's `refine`

By simulation with the old model (`run`, `run_refine`, `Inv`/`inv_step`): at every main-loop
head the new state is the old one but `count`, the two `count`s agree on the cell starts, and
EndInv holds (`InvE`). One iteration (`invE_step`) is `inv_step` plus the pass simulations
(`triv_sim`, `nt_sim`) and the loaded `split2` (`split2E_eq`).

**The splitter's end** (lead's fix of the counterexample with a splitter that is not a cell
start): `split2E` takes the `count[split1+1]` load only when `split1` is a cell start, and the
`cellEnd` scan otherwise. `loopE` and `runE` are `ModelCE.lean`'s `loopE`/`runE` with
`split2E` (temporary names until `ModelCE.lean` is updated).
-/

namespace Track3.Refine

open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt Ctx)
open NautyVerified.Proofs.Refine Track3.Refine.Pure Track3.Refine.PureE

/-! ## Loop facts for the composer -/

theorem loopE_stop {P : Par} {k : Nat} {s : St} (h : ¬ s.numcells < P.n) :
    loopE P (k + 1) s = some s := by
  simp [loopE, h]

theorem loopE_none {P : Par} {k : Nat} {s : St} (h : pick P.m s.active s.hint.toNat = none) :
    loopE P (k + 1) s = some s := by
  simp only [loopE, h]; split <;> rfl

private theorem ce_le (f : Nat → Int) (L : Int) : ∀ k j, cellEnd f L k j ≤ j + k
  | 0, j => Nat.le_refl _
  | k + 1, j => by
    rw [cellEnd]; split
    · have := ce_le f L k (j + 1); omega
    · omega

/-- `buildE` keeps `count`'s values `int`s (State.lean's `I32`, unfolded; for `Scr`). -/
theorem buildE_I32 (Q : Par) (hn : Q.n < 2 ^ 30) (ptn : Nat → Int) :
    ∀ (k cell1 prev : Nat) (c : Nat → Int), (∀ i < Q.n, -2147483648 ≤ c i ∧ c i < 2147483648) →
      ∀ i < Q.n, -2147483648 ≤ buildE Q ptn k cell1 prev c i ∧
        buildE Q ptn k cell1 prev c i < 2147483648
  | 0, _, _, c, hc => hc
  | k + 1, cell1, prev, c, hc => by
    have hupd : ∀ (c : Nat → Int), (∀ i < Q.n, -2147483648 ≤ c i ∧ c i < 2147483648) →
        ∀ (j : Nat) (v : Int), -2147483648 ≤ v → v < 2147483648 →
          ∀ i < Q.n, -2147483648 ≤ upd c j v i ∧ upd c j v i < 2147483648 := by
      intro c hc j v h1 h2 i hi
      unfold upd; split
      · exact ⟨h1, h2⟩
      · exact hc i hi
    simp only [buildE]
    split
    · rename_i h1
      have he := ce_le ptn Q.level (Q.n - cell1) cell1
      split
      · have hc1 := hupd c hc (cell1 + 1) (cellEnd ptn Q.level (Q.n - cell1) cell1)
          (by omega) (by omega)
        split
        · exact buildE_I32 Q hn ptn k _ _ _
            (hupd _ (hupd _ hc1 _ _ (by omega) (by omega)) _ _ (by omega) (by omega))
        · exact buildE_I32 Q hn ptn k _ _ _ hc1
      · exact buildE_I32 Q hn ptn k _ _ c hc
    · exact hc

/-! ## Facts for the simulation -/

namespace PureE

theorem split2E_eq {P : Par} {s : St} {split1 : Nat} (hE : EndInv P.n P.level s.ptn s.count)
    (hl : s.ptn (P.n - 1) ≤ P.level) (h1 : split1 < P.n) :
    split2E P s split1 = some (cellEnd s.ptn P.level (P.n - split1) split1) := by
  unfold split2E
  by_cases hs : s.ptn split1 ≤ P.level
  · rw [ite_eq_left hs, ce_eq (fun i h1 h2 => absurd h2 (by omega)) hs (Nat.le_refl _) (by omega)]
  · rw [ite_eq_right hs]
    by_cases hst : split1 = 0 ∨ s.ptn (split1 - 1) ≤ P.level
    · rw [ite_eq_left hst]; exact endAt_eq hE hl hst h1 (by omega)
    · rw [ite_eq_right hst]

theorem chain_of_seg {C ptn : Nat → Int} {A : Array Nat} {level n : Nat}
    (hp : ∀ i < n, ptn i = (A[i]! : Int)) {a b : Nat}
    (h : CellList.Seg (Cells.cvOf C) A level a b) (hb : b = n) :
    Chain C ptn (level : Int) n a := by
  induction h with
  | refl a => exact .fin (by omega)
  | @step a b hs hr ih =>
    have hle := hr.le
    have hlt := hs.lt
    have hst := hs.start
    simp only [Cells.cvOf] at hle hlt hst ih
    refine .step (by omega) (by omega) (.inr ?_) (ih hb)
    rw [hp _ (by omega)]; exact_mod_cast hst

theorem pass_sim {P : Par} {split1 split2 : Nat} {s r : St} {CE : Nat → Int}
    (h : pass P split1 split2 s = some r) (hl : s.ptn (P.n - 1) ≤ P.level)
    (hA : Agree P.level s.ptn s.count CE) (hE : EndInv P.n P.level s.ptn CE)
    (hch : Chain s.count s.ptn P.level P.n 0) :
    ∃ CE', passE P split1 split2 { s with count := CE } = some { r with count := CE' } ∧
      Agree P.level r.ptn r.count CE' ∧ EndInv P.n P.level r.ptn CE' := by
  unfold pass at h
  unfold passE
  by_cases h12 : split1 = split2
  · rw [ite_eq_left h12] at h ⊢
    exact triv_sim P _ _ 0 0 s r CE h hl hA hE hch (.inl rfl) (.inl rfl) (Nat.le_refl _)
  · rw [ite_eq_right h12] at h ⊢
    exact nt_sim P _ _ 0 0 _ r CE h hl hA hE hch (.inl rfl) (.inl rfl) (Nat.le_refl _)

end PureE

/-! ## The loop-head invariant -/

/-- The main-loop invariant of the CT3 model: the old model's `Inv` for a state equal to `s`
but `count`, with the `count`s agreeing on the cell starts and EndInv. -/
def InvE (n : Nat) (P : Par) (level : Nat) (k : Nat) (sE : St) : Prop :=
  ∃ (s : St) (CE : Nat → Int), Inv n P level k s ∧ sE = { s with count := CE } ∧
    Agree P.level s.ptn s.count CE ∧ EndInv P.n P.level s.ptn CE

theorem invE_zero {n : Nat} {P : Par} {level : Nat} {s : St} : ¬ InvE n P level 0 s := by
  rintro ⟨_, _, ⟨st, -, -, -, -, hF⟩, -⟩
  omega

/-- The invariant at the loop's entry: `runE`'s state after the list build. -/
theorem invE_init {n M level : Nat} (gw : Nat → BitVec 64)
    (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) (s : St)
    (hpre : Track4.RefineC.RefinePre n M level lab ptn numcells)
    (hs : Holds M s (Track4.RefineC.initSt lab ptn active numcells)) :
    InvE n ⟨n, M, level, gw⟩ level (4 * n + 8)
      { s with count := buildE ⟨n, M, level, gw⟩ s.ptn n 0 0 (upd s.count 0 n), hint := 0,
               maxpos := 0, longcode := s.numcells.toNat } := by
  have hI := inv_init gw lab ptn active numcells s hpre hs
  have hl : s.ptn (n - 1) ≤ (level : Int) := by
    rw [hs.ptn _ (by have := hpre.n0; omega)]; exact_mod_cast hpre.ptnLast
  obtain ⟨hA, hE⟩ := buildE_init ⟨n, M, level, gw⟩ s.ptn hl s.count
  exact ⟨_, _, hI, rfl, hA, hE⟩

/-- **One main-loop iteration** of the CT3 model succeeds and keeps the invariant. -/
theorem invE_step {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (hn : P.n = n)
    (hl : P.level = level) (hlv : level < 2147483648) (hnM : n ≤ 64 * P.m)
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!) {k : Nat} {s : St}
    (hI : InvE n P level (k + 1) s) (hnc : s.numcells < P.n) {split1 : Nat}
    (hp : pick P.m s.active s.hint.toNat = some split1) :
    ∃ split2, split2E P s split1 = some split2 ∧
      ∃ s1, passE P split1 split2
          { s with active := delElt s.active split1,
                   longcode := mash s.longcode (split1 + split2) } = some s1 ∧
        InvE n P level k s1 := by
  obtain ⟨s, CE, hI, rfl, hA, hE⟩ := hI
  obtain ⟨s1, hpass, hI1⟩ := inv_step (ctx := ctx) hn hl hlv hnM hg hI hnc hp
  obtain ⟨st, hr, hlist, hb, -, -⟩ := id hI
  have hg' := inv_glob hn hl hI
  have hlast : s.ptn (P.n - 1) ≤ P.level := by rw [hn]; exact hg'.2.2.1
  have h1n : split1 < P.n := by
    have hht : s.hint.toNat = st.hint := by
      rw [show s.hint = (st.hint : Int) from hr.hint, Int.toNat_natCast]
    have hp' : pick P.m s.active s.hint.toNat = some split1 := hp
    rw [hht, pick_eq (a := s.active) hr.active hb.hint] at hp'
    have := Hex.GraphIso.Nauty.pickSplit_lt hp'
    omega
  have hch : Chain s.count s.ptn P.level P.n 0 := by
    rw [hl, hn]
    exact chain_of_seg (fun i hi => hr.ptn i hi) hlist rfl
  refine ⟨_, split2E_eq (s := { s with count := CE }) hE hlast h1n, ?_⟩
  obtain ⟨CE', hpE, hA', hE'⟩ := pass_sim (CE := CE) hpass hlast hA hE hch
  exact ⟨_, hpE, s1, CE', hI1, rfl, hA', hE'⟩

/-- The facts about a model state at the loop head that the machine code needs (as
`inv_glob`). -/
theorem invE_glob {n : Nat} {level : Nat} {P : Par} (hn : P.n = n)
    (hl : P.level = level) {k : Nat} {s : St} (hI : InvE n P level k s) :
    (∀ i < n, 0 ≤ s.lab i ∧ s.lab i < n) ∧ (∀ i < n, 0 ≤ s.ptn i ∧ s.ptn i < 2147483648) ∧
      s.ptn (n - 1) ≤ P.level ∧ (0 ≤ s.numcells ∧ s.numcells < 2 * n) ∧
      (0 ≤ s.hint ∧ s.hint < n) ∧ (0 ≤ s.maxpos ∧ s.maxpos < n) := by
  obtain ⟨s, CE, hI, rfl, -, -⟩ := hI
  have h := inv_glob hn hl hI
  exact h

/-! ## The whole run -/

theorem loop_simE {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (hn : P.n = n)
    (hl : P.level = level) (hlv : level < 2147483648) (hnM : n ≤ 64 * P.m)
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!) :
    ∀ k (s : St) (CE : Nat → Int), InvE n P level k { s with count := CE } →
      Inv n P level k s → Agree P.level s.ptn s.count CE → EndInv P.n P.level s.ptn CE →
      ∃ r CE', loop P k s = some r ∧ loopE P k { s with count := CE } = some { r with count := CE' }
  | 0, _, _, hIE, _, _, _ => absurd hIE invE_zero
  | k + 1, s, CE, hIE, hI, hA, hE => by
    by_cases hnc : s.numcells < P.n
    · cases hpk : pick P.m s.active s.hint.toNat with
      | none =>
        refine ⟨s, CE, ?_, loopE_none hpk⟩
        simp only [loop, hpk]; split <;> rfl
      | some split1 =>
        obtain ⟨split2, h2, s1E, hpE, hI1E⟩ := invE_step (ctx := ctx) hn hl hlv hnM hg hIE hnc hpk
        obtain ⟨s1, hpass, hI1⟩ := inv_step (ctx := ctx) hn hl hlv hnM hg hI hnc hpk
        obtain ⟨st, hr, hlist, hb, -, -⟩ := id hI
        have hg' := inv_glob hn hl hI
        have hlast : s.ptn (P.n - 1) ≤ P.level := by rw [hn]; exact hg'.2.2.1
        have h1n : split1 < P.n := by
          have hht : s.hint.toNat = st.hint := by
            rw [show s.hint = (st.hint : Int) from hr.hint, Int.toNat_natCast]
          have hp' : pick P.m s.active s.hint.toNat = some split1 := hpk
          rw [hht, pick_eq (a := s.active) hr.active hb.hint] at hp'
          have := Hex.GraphIso.Nauty.pickSplit_lt hp'
          omega
        have hch : Chain s.count s.ptn P.level P.n 0 := by
          rw [hl, hn]
          exact chain_of_seg (fun i hi => hr.ptn i hi) hlist rfl
        have e2 := split2E_eq (s := { s with count := CE }) hE hlast h1n
        obtain ⟨CE1, hpE1, hA1, hE1⟩ := pass_sim (CE := CE) hpass hlast hA hE hch
        rw [h2] at e2
        cases e2
        have hs1 : s1E = { s1 with count := CE1 } := by
          rw [hpE] at hpE1; exact Option.some.inj hpE1
        subst hs1
        obtain ⟨r, CE', h1, h1E⟩ := loop_simE hn hl hlv hnM hg k s1 CE1 hI1E hI1 hA1 hE1
        refine ⟨r, CE', ?_, ?_⟩
        · rw [loop, ite_eq_left hnc]
          simp only [hpk]
          rw [hpass]; exact h1
        · rw [loopE, ite_eq_left hnc]
          simp only [hpk]
          rw [show split2E P { ({ s with count := CE } : St) with active := delElt s.active split1 }
            split1 = some (cellEnd s.ptn P.level (P.n - split1) split1) from h2]
          dsimp only
          rw [hpE]; exact h1E
    · exact ⟨s, CE, by simp [loop, hnc], loopE_stop hnc⟩

/-- **The CT3 model computes HexGraphIso's `refine`** (`run_refine` with `runE`). -/
theorem run_refineE {n M level : Nat} (ctx : Ctx n) (gw : Nat → BitVec 64)
    (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) (s : St)
    (hpre : Track4.RefineC.RefinePre n M level lab ptn numcells)
    (hg : ∀ v < n, SetRep (fun w => gw (M * v + w)) M ctx.g[v]!)
    (hs : Holds M s (Track4.RefineC.initSt lab ptn active numcells)) :
    let r := Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells
    ∃ s', runE ⟨n, M, level, gw⟩ s = some (s', r.longcode) ∧ Holds M s' r := by
  intro r
  obtain ⟨s', hrun, hhold⟩ := run_refine ctx gw lab ptn active numcells s hpre hg hs
  have hI := inv_init gw lab ptn active numcells s hpre hs
  have hl : s.ptn (n - 1) ≤ (level : Int) := by
    rw [hs.ptn _ (by have := hpre.n0; omega)]; exact_mod_cast hpre.ptnLast
  obtain ⟨hA, hE⟩ := buildE_init ⟨n, M, level, gw⟩ s.ptn hl s.count
  obtain ⟨r0, CE', h1, h1E⟩ := loop_simE (ctx := ctx) (P := ⟨n, M, level, gw⟩) rfl rfl hpre.levlt
    hpre.nM hg (4 * n + 8)
    { s with count := build ⟨n, M, level, gw⟩ s.ptn n 0 0 (upd s.count 0 n), hint := 0,
             maxpos := 0, longcode := s.numcells.toNat }
    (buildE ⟨n, M, level, gw⟩ s.ptn n 0 0 (upd s.count 0 n))
    (invE_init gw lab ptn active numcells s hpre hs) hI hA hE
  have hrun' : (match loop ⟨n, M, level, gw⟩ (4 * n + 8)
      { s with count := build ⟨n, M, level, gw⟩ s.ptn n 0 0 (upd s.count 0 n), hint := 0,
               maxpos := 0, longcode := s.numcells.toNat } with
      | none => none
      | some s => some ({ s with longcode := mash s.longcode s.numcells.toNat },
          cleanup (mash s.longcode s.numcells.toNat))) = some (s', r.longcode) := hrun
  rw [h1] at hrun'
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
  obtain ⟨rfl, hcode⟩ := hrun'
  refine ⟨{ r0 with count := CE', longcode := mash r0.longcode r0.numcells.toNat }, ?_,
    ⟨hhold.lab, hhold.ptn, hhold.active, hhold.numcells⟩⟩
  show (match loopE ⟨n, M, level, gw⟩ (4 * n + 8) _ with
      | none => none
      | some s => some ({ s with longcode := mash s.longcode s.numcells.toNat },
          cleanup (mash s.longcode s.numcells.toNat))) = _
  rw [h1E]
  rw [← hcode]

end Track3.Refine
