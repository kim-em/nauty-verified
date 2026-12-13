import SgSpec
import NautyVerified.Proofs.Sparse.RefineSg.C.Step

/-!
# `RefineSg.step` in the phases of the routine, and the invariant `Wf`

The routine's main loop body (`.Lmain` to `.Lmain`) runs in phases: the choice of the
splitter and the marks (`pre`), one of the two hit passes (`hitsOf`), the shellsort of
`hcl` with the `MASH` of `hitcells` (`sorted`), and one of the two divisions
(`RefineSg.divide`). `step_eq` says `RefineSg.step` is their composition.

`Wf P s` is what the native proof needs of the model state at `.Lmain`: the contents in
the ranges of their C types, indices in range, the marks in `[1, 32000]`. (The bounds of
the pushes onto `act`, `hcl` and `stk` are checked by the model itself.) `wf_init` and
`wf_step` are model lemmas (no machine code); see their docstrings.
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
def hitsOf (P : Par) (isplit : Nat) (triv : Bool) (s : St) : Option (St × Nat) :=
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
      match hitsOf P (pre P s).1 (pre P s).2.1 (pre P s).2.2 with
      | none => none
      | some (s2, hc) => divide P (pre P s).2.1 hc 0 hc (sorted s2 hc) := by
  cases h : firstTrivial P s <;> simp only [step, pre, pick, hitsOf, sorted, h] <;>
    cases decide (s.ptn (s.act (s.nactive - 1)).toNat ≤ P.level) <;> rfl

/-- `CELLSTART` when `init` is set: the state the main loop starts from. -/
def initSt (P : Par) (s : St) : St :=
  if P.init then { s with cst := starts P s.lab s.ptn P.n 0 s.cst } else s

/-- The main loop's condition. -/
abbrev Cond (P : Par) (s : St) : Prop := s.nactive > 0 ∧ s.numcells < P.n

/-! ## The invariant -/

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
  longcode : s.longcode < 2 ^ 31
  /-- The graph's rows (a fact of `P`, from `Dom`). -/
  rows : ∀ x < P.n, P.v x + (P.d x).toNat ≤ P.elen ∧
    ∀ p < (P.d x).toNat, 0 ≤ P.e (P.v x + p) ∧ P.e (P.v x + p) < P.n
  /-- The sizes and the graph (facts of `P`), and the C proof's invariant, which `step` keeps
      (`RefineSg.inv_step`). -/
  dims : Proofs.RefineSg.Dims P
  inv : Proofs.RefineSg.Inv P s

/-! ## Model lemmas

These say nothing about machine code. The C proof's `Inv` (`RefineSg.C.Temps`) carries the
ranges at every index; `inv_init` and `inv_step` are its model facts. -/

/-- `Wf` from the C proof's invariant, given `longcode < 2^31`. -/
theorem wf_of_inv (P : Par) (s : St) (hD : Proofs.RefineSg.Dims P) (hI : Proofs.RefineSg.Inv P s)
    (hl : s.longcode < 2 ^ 31) : Wf P s :=
  { rng := ⟨fun i _ => hI.labI i, fun i _ => hI.ptn i, fun i _ => hI.cstI i, fun i _ => hI.actI i,
      fun i _ => hI.hits i, fun i _ => hI.hcl i, fun i _ => by have := hI.vm1 i; constructor <;> omega,
      fun i _ => by have := hI.vm2 i; constructor <;> omega, hI.nc,
      by have := hI.mv1; constructor <;> omega, by have := hI.mv2; constructor <;> omega, fun i _ => hI.stk i⟩
    lab := hI.lab, last := hI.last, cst := hI.cst, act := hI.act, nactive := hI.nact, mv1 := hI.mv1,
    mv2 := hI.mv2, longcode := hl, rows := hD.rows, dims := hD, inv := hI }

/-- The sizes and the graph's shape, from `Ctx.Ok` and `Dom`. -/
theorem dims_of (E : Ctx) (h : E.Ok) (s : St) (hD : Dom E.P s) : Proofs.RefineSg.Dims E.P :=
  ⟨h.n_pos, h.n_le, h.m_lt, h.vm1_le, h.vm2_le, by have := h.vm1_lt; omega, by have := h.vm2_lt; omega,
    by have := h.elen_lt; omega, h.level, hD.rows, h.dI, h.eI, h.vI⟩

/-- The state after `CELLSTART` is well formed. -/
theorem wf_init (P : Par) (s : St) (hD : Dom P s) (hR : Ranged P s) (hDm : Proofs.RefineSg.Dims P)
    (hW : Wide s) : Wf P (initSt P s) := by
  have hI := Proofs.RefineSg.inv_init hD hW.ptn hW.lab hW.cst hW.hits hW.hcl hW.act hR.numcells
    (fun i => by have := hW.vm1 i; constructor <;> omega) (fun i => by have := hW.vm2 i; constructor <;> omega)
    hW.stk
  exact wf_of_inv P _ hDm hI (by unfold initSt; split <;> exact hD.longcode)

/-! ### `longcode` after a splitter: every write of it is a `MASH` -/

theorem enqueue_lc {P : Par} {s t : St} {x : Nat} (h : enqueue P s x = some t) : t.longcode = s.longcode := by
  unfold enqueue at h; split at h
  · cases h; rfl
  · cases h

theorem pushSmaller_lc {P : Par} {s t : St} {v1 v2 v3 : Nat} (h : pushSmaller P v1 v2 v3 s = some t) :
    t.longcode = s.longcode := by
  unfold pushSmaller at h; exact enqueue_lc h

theorem frags_lc (P : Par) (jm1 : Nat) : ∀ f (st r : St × Nat × Int × Int), st.1.longcode < 32768 →
    frags P jm1 f st = some r → r.1.longcode < 32768
  | 0, st, r, hl, h => by simp only [frags, Option.some.injEq] at h; subst h; exact hl
  | f + 1, ⟨s, k, bs, bp⟩, r, hl, h => by
    simp only [frags] at h
    split at h
    · split at h
      · cases h
      · split at h
        split at h
        all_goals exact frags_lc P jm1 f _ r (Proofs.RefineSg.mash_lt _ _) h
    · simp only [Option.some.injEq] at h; subst h; exact hl

theorem extra_lc {P : Par} {s t : St} {v1 v2 v3 j : Nat} (h : extra P v1 v2 v3 j s = some t) :
    t.longcode < 32768 := by
  unfold extra at h
  try dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i s1 he
  have e1 := enqueue_lc he
  dsimp only at e1
  have hs3 : ∀ (q : Int × Int × St), q = (if v2 - v1 ≥ v3 - v2 then ((-1 : Int), ((v2 - v1 : Nat) : Int), s1)
      else (((s1.nactive : Int) - 1), ((v3 - v2 : Nat) : Int), { s1 with longcode := mash s1.longcode (v3 - v2 : Nat) })) →
      q.2.2.longcode < 32768 := by
    intro q hq; subst hq
    split
    · rw [e1]; ((try dsimp only); exact Proofs.RefineSg.mash_lt _ _)
    · ((try dsimp only); exact Proofs.RefineSg.mash_lt _ _)
  generalize hq : (if v2 - v1 ≥ v3 - v2 then ((-1 : Int), ((v2 - v1 : Nat) : Int), s1)
      else (((s1.nactive : Int) - 1), ((v3 - v2 : Nat) : Int), { s1 with longcode := mash s1.longcode (v3 - v2 : Nat) })) = q at h
  have hq3 := hs3 q hq.symm
  obtain ⟨bp, bs, s3⟩ := q
  dsimp only at h hq3
  split at h
  · simp at h
  rename_i r hf
  have := frags_lc P _ _ _ _ hq3 hf
  split at h <;> (simp only [Option.some.injEq] at h; subst h; exact this)

theorem trivCell_lc {P : Par} {s t : St} {v1 : Nat} (h : trivCell P v1 s = some t) : t.longcode < 32768 := by
  unfold trivCell at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (rw [pushSmaller_lc h]; (try dsimp only); exact Proofs.RefineSg.mash_lt _ _)
    | (simp only [Option.some.injEq] at h; subst h; (try dsimp only); exact Proofs.RefineSg.mash_lt _ _)

theorem ntCell_lc {P : Par} {s t : St} {v1 : Nat} (h : ntCell P v1 s = some t) : t.longcode < 32768 := by
  unfold ntCell at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | exact extra_lc h
    | (rw [pushSmaller_lc h]; (try dsimp only); exact Proofs.RefineSg.mash_lt _ _)
    | (simp only [Option.some.injEq] at h; subst h; (try dsimp only); exact Proofs.RefineSg.mash_lt _ _)

theorem divide_lc (P : Par) (triv : Bool) : ∀ f i hc (s t : St), s.longcode < 32768 →
    divide P triv f i hc s = some t → t.longcode < 32768
  | 0, _, _, s, t, hl, h => by simp only [divide, Option.some.injEq] at h; subst h; exact hl
  | f + 1, i, hc, s, t, hl, h => by
    simp only [divide] at h
    split at h
    · split at h
      · cases h
      · rename_i s1 hs1
        refine divide_lc P triv f _ hc _ t ?_ h
        split at hs1
        · exact trivCell_lc hs1
        · exact ntCell_lc hs1
    · simp only [Option.some.injEq] at h; subst h; exact hl

theorem step_lc {P : Par} {s s' : St} (h : step P s = some s') : s'.longcode < 32768 := by
  rw [step_eq] at h
  split at h
  · cases h
  · exact divide_lc P _ _ _ _ _ _ (by unfold sorted; ((try dsimp only); exact Proofs.RefineSg.mash_lt _ _)) h

/-- A splitter keeps the state well formed. -/
theorem wf_step (P : Par) (s s' : St) (hW : Wf P s) (hc : Cond P s) (h : step P s = some s') : Wf P s' :=
  wf_of_inv P s' hW.dims (Proofs.RefineSg.inv_step hW.dims hW.inv hc h) (by have := step_lc h; omega)

/-- Before a division: `Inv` of the sorted state and the hit cells in range. -/
theorem div_pre (P : Par) (s s2 : St) (hc : Nat) (hW : Wf P s) (hC : Cond P s)
    (hh : hitsOf P (pre P s).1 (pre P s).2.1 (pre P s).2.2 = some (s2, hc)) :
    Proofs.RefineSg.Inv P (sorted s2 hc) ∧ hc ≤ P.n ∧
      ∀ i < hc, 0 ≤ (sorted s2 hc).hcl i ∧ (sorted s2 hc).hcl i < P.n := by
  have e : pre P s = ((Proofs.RefineSg.selectSt P s).1, (Proofs.RefineSg.selectSt P s).2.1,
      Proofs.RefineSg.preHits P s) := by
    unfold pre pick Proofs.RefineSg.preHits Proofs.RefineSg.selectSt Proofs.RefineSg.reset1St
      Proofs.RefineSg.delSt
    cases firstTrivial P s <;> rfl
  have e2 : ∀ i t x, hitsOf P i t x = Proofs.RefineSg.hitsSt P t i x := by
    intro i t x; cases t <;> rfl
  rw [e, e2] at hh
  dsimp only at hh
  obtain ⟨hsi, hIs, -⟩ := Proofs.RefineSg.select_facts hW.dims hW.inv hC.1
  have hIp : Proofs.RefineSg.Inv P (Proofs.RefineSg.preHits P s) :=
    Proofs.RefineSg.reset1_inv hW.dims (Proofs.RefineSg.del_inv hW.dims hIs _)
  obtain ⟨hI1, hcn, hcl⟩ := Proofs.RefineSg.hits_facts hW.dims hIp hsi hh
  obtain ⟨hI2, hcl2⟩ := Proofs.RefineSg.shell_facts hW.dims hI1 hcn hcl
  exact ⟨hI2, hcn, hcl2⟩

end NautyVerified.Hybrid.SgAsm
