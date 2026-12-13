import SgSpec

/-!
# `RefineSg.step` in the phases of the routine, and the invariant `Wf`

The routine's main loop body (`.Lmain` to `.Lmain`) runs in phases: the choice of the
splitter and the marks (`pre`), one of the two hit passes (`hitsOf`), the shellsort of
`hcl` with the `MASH` of `hitcells` (`sorted`), and one of the two divisions
(`RefineSg.divide`). `step_eq` says `RefineSg.step` is their composition.

`Wf P s` is what the native proof needs of the model state at `.Lmain`: the contents in
the ranges of their C types, indices in range, the marks in `[1, 32000]`, and the bounds
that keep the pushes onto `act` and `hcl` inside their regions. `wf_init` and `wf_step`
are model lemmas (no machine code); see their docstrings for what they need of
`RefineSg.Dom`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

/-! ## The phases of `step` -/

/-- The splitter: its start, whether its cell is trivial, and the state with it taken off
    the queue. -/
def pick (P : Par) (s : St) : Nat × Bool × St :=
  match firstTrivial P s with
  | some i => ((s.act i).toNat, true, { s with act := upd s.act i (s.act (s.nactive - 1)), nactive := s.nactive - 1 })
  | none =>
    let isplit := (s.act (s.nactive - 1)).toNat
    (isplit, decide (s.ptn isplit ≤ P.level), { s with nactive := s.nactive - 1 })

/-- The splitter, `DELELEMENT`, its `MASH` and `RESETMARKS1`: the state at `.Lm1ok`. -/
def pre (P : Par) (s : St) : Nat × Bool × St :=
  let (isplit, triv, s) := pick P s
  let s := { s with active := delElt s.active isplit, longcode := mash s.longcode isplit }
  let (vm1, mv1) := resetMarks P.vm1sz s.vm1 s.mv1
  (isplit, triv, { s with vm1, mv1 })

/-- The hit pass of the splitter `isplit` (`RESETMARKS2` first if it is trivial): the state
    and `hitcells` at `.Lsort`. -/
def hitsOf (P : Par) (isplit : Nat) (triv : Bool) (s : St) : St × Nat :=
  if triv then
    let (vm2, mv2) := resetMarks P.vm2sz s.vm2 s.mv2
    let s := { s with vm2, mv2 }
    let x := (s.lab isplit).toNat
    trivHits P (P.d x).toNat (P.v x) (s, 0)
  else cellHits P (P.n - isplit) isplit (s, 0)

/-- The sort of `hcl[0..hc-1]` and the `MASH` of `hc`. -/
def sorted (s : St) (hc : Nat) : St := { s with hcl := shellsort s.hcl hc, longcode := mash s.longcode hc }

theorem step_eq (P : Par) (s : St) :
    step P s =
      let (isplit, triv, s1) := pre P s
      let (s2, hc) := hitsOf P isplit triv s1
      divide P triv hc 0 hc (sorted s2 hc) := by
  cases h : firstTrivial P s <;> simp only [step, pre, pick, hitsOf, sorted, h] <;> cases decide (s.ptn (s.act (s.nactive - 1)).toNat ≤ P.level) <;> rfl

/-- `CELLSTART` when `init` is set: the state the main loop starts from. -/
def initSt (P : Par) (s : St) : St :=
  if P.init then { s with cst := starts P s.lab s.ptn P.n 0 s.cst } else s

/-- The main loop's condition. -/
abbrev Cond (P : Par) (s : St) : Prop := s.nactive > 0 ∧ s.numcells < P.n

/-! ## The invariant -/

/-- The sum of the degrees of the members of the cell from `i` (as `cellHits`, at most
    `f` members): it bounds every hit count of the nontrivial pass. -/
def cellDeg (P : Par) (lab ptn : Nat → Int) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, i => (P.d (lab i).toNat).toNat + if ptn i > P.level then cellDeg P lab ptn f (i + 1) else 0

/-- The model state at `.Lmain`, as far as the routine's memory accesses need it. -/
structure Wf (P : Par) (s : St) : Prop where
  rng : Ranged P s
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  last : s.ptn (P.n - 1) ≤ P.level
  cst : ∀ j < P.n, 0 ≤ s.cst j ∧ s.cst j ≤ P.n
  act : ∀ i < s.nactive, 0 ≤ s.act i ∧ s.act i < P.n
  nactive : s.nactive ≤ P.n
  mv1 : 1 ≤ s.mv1 ∧ s.mv1 ≤ 32000
  mv2 : 1 ≤ s.mv2 ∧ s.mv2 ≤ 32000
  numcells : 0 ≤ s.numcells ∧ s.numcells ≤ P.n
  /-- the pushes of the next splitter keep `nactive` within `act` -/
  push : Cond P s → (step P s).nactive ≤ P.n
  /-- the nontrivial pass's counts stay below `NAUTY_INFINITY` -/
  deg : ∀ i < P.n, cellDeg P s.lab s.ptn (P.n - i) i < infinity

/-! ## Model lemmas

These say nothing about machine code. They are stated as the native proof needs them;
`Wf.push` and `Wf.deg` do not follow from the draft `RefineSg.Dom` (see the report in
`SgAsm.lean`), so `wf_init` needs `Dom` to be strengthened. -/

/-- The state after `CELLSTART` is well formed. -/
theorem wf_init (P : Par) (s : St) (hD : Dom P s) (hR : Ranged P s) : Wf P (initSt P s) := by
  sorry

/-- A splitter keeps the state well formed. -/
theorem wf_step (P : Par) (s : St) (hW : Wf P s) (hc : Cond P s) : Wf P (step P s) := by
  sorry

end NautyVerified.Hybrid.SgAsm
