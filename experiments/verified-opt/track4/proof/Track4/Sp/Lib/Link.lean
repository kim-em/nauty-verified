import Track4.Sp.Lib.NautyStateSpec
import HexGraphIso.Nauty.Sparse.SearchBounds
import HexGraphIso.Nauty.Sparse.TargetValid
import HexGraphIso.Nauty.Sparse.TargetDispatch
import HexGraphIso.Nauty.Sparse.PolicyScratch
import HexGraphIso.Nauty.Sparse.RefineBounds
import NautyVerified.Spec.SparseRefine
import NautyVerified.Spec.SparseInfRun

/-!
# The sparse search model in the dense shape, and its link to HexGraphIso's sparse policy

The dense search proofs run over HexGraphIso's dense node operations (`Hex.GraphIso.Nauty.visit`,
`chooseTarget`, `classify`, and the graph procedures `refine`, `targetcell`, `maketargetcell`,
`isautom`, `testcanlab`, `updatecan`). `Track4.Sp.Hx` restates each over the input graph
`ctx : Hex.SparseGraph n` and the sparse state `Search n` (= `Sparse.State n`), with the dense
definitions' text and the graph procedures the sparse ones the C calls (`Sparse.refine` with fresh
scratch, `Sparse.targetcell`, …: the `dispatch_sparse` contracts of `Lib/SparseDispatch.lean`).
`gen/port_sparse.py` renames `Hex.GraphIso.Nauty.<op>` to `Track4.Sp.Hx.<op>` for these, so a
copied segment proof computes the same states the dense one does.

HexGraphIso's sparse node `Generic.node` at `Sparse.policy` (`hexNode`, the node contracts'
post) differs from the `Hx` operations only in the ghost refinement scratch of the carried store
(`Sparse.Storage`) and in `order` (Clight `Proofs/Search/Node/Policy.lean`'s `Same`, copied):

* `visit_numcells`, `visit_code`, `visit_same`: `Sparse.visit` is `Hx.visit` up to `Same`
  (`refineWith_refine`, on a node whose partition is ready, `SparseVisitOk`);
* `target_eq`, `target_same`: `Sparse.chooseTarget` is `Hx.chooseTarget` (= Clight
  `chooseTargetG sparseOps`) up to `Same` (`maketargetCached_eq`, `SparseTargetOk`);
* `classify_eq`: `Sparse.classify` is `Hx.classify` (definitionally);
* `child_same`, `recover_same`, `afterSweep_same`: the policy's `child`, `recover`, `afterSweep`
  are HexGraphIso's shared ones up to `Same`;
* the `*_inv` lemmas: the policy keeps `Scratch.Bounded` (Clight `sparseLink`'s `Inv`);
* `NautyStatics_same`: the memory representation reads nothing `Same` does not keep.

The CompCert-free statements and proofs are copied from `NautyVerified/Proofs/Search/Node/Policy.lean`,
`Proofs/Dispatch/Sparse/Link.lean` and `Proofs/Search/Node/SparseLaws.lean` (CompCert modules,
not importable here).
-/

namespace Track4.Sp.Hx

open Hex.GraphIso.Nauty (VSet Leaf cellEnd worksetOf scatter)

variable {n : Nat}

/-! ## The graph procedures (the `dispatch_sparse` contracts' models) -/

/-- `refine_sg` (both refinement slots): fresh-scratch `Sparse.refine`. -/
abbrev refine (ctx : Hex.SparseGraph n) (level : Nat) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) : Hex.GraphIso.Nauty.Sparse.RefineSt n :=
  Hex.GraphIso.Nauty.Sparse.refine (.ofGraph ctx) level lab ptn active numcells

/-- `targetcell_sg`. -/
abbrev targetcell (ctx : Hex.SparseGraph n) (lab ptn : Array Nat) (level tcLevel : Nat)
    (hint : Int) : Nat :=
  Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph ctx) lab ptn level tcLevel hint

/-- `maketargetcell` with `targetcell_sg` (the dense definition's text; Clight `mtcOf`). -/
def maketargetcell (ctx : Hex.SparseGraph n) (lab ptn : Array Nat) (level tcLevel : Nat)
    (hint : Int) : Nat × VSet n × Nat :=
  let i := targetcell ctx lab ptn level tcLevel hint
  let j := cellEnd ptn level (i + 1)
  (i, worksetOf n lab i j, j - i + 1)

/-- `isautom_sg`. -/
abbrev isautom (ctx : Hex.SparseGraph n) (perm : Array Nat) : Bool :=
  Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph ctx) perm

/-- `testcanlab_sg` against the store's rows. -/
abbrev testcanlab (ctx : Hex.SparseGraph n) (canong : Hex.GraphIso.Nauty.Sparse.Storage n)
    (lab : Array Nat) : Int × Nat :=
  Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph ctx) canong.toRows lab

/-- `updatecan_sg` on the store's rows (the scratch is kept). -/
abbrev updatecan (ctx : Hex.SparseGraph n) (canong : Hex.GraphIso.Nauty.Sparse.Storage n)
    (lab : Array Nat) (samerows : Nat) : Hex.GraphIso.Nauty.Sparse.Storage n :=
  canong.update (.ofGraph ctx) lab samerows

/-! ## The node operations, in the dense text -/

/-- Count and refine a node (dense `visit` with `refine_sg`; Clight `visitStG`). -/
def visit (ctx : Hex.SparseGraph n) (level numcells : Nat) (st : Track4.Sp.NautyState.Search n) :
    Nat × Nat × Track4.Sp.NautyState.Search n := Id.run do
  let mut st := { st with numnodes := st.numnodes + 1 }
  let rs := refine ctx level st.lab st.ptn st.active numcells
  st := { st with lab := rs.lab, ptn := rs.ptn, active := rs.active }
  return (rs.numcells, rs.longcode, st)

/-- Choose a target cell (dense `chooseTarget` with `maketargetcell` over `targetcell_sg`;
Clight `chooseTargetG sparseOps`). -/
def chooseTarget (first : Bool) (ctx : Hex.SparseGraph n) (tcLevel level numcells : Nat)
    (st : Track4.Sp.NautyState.Search n) : Int × VSet n × Nat × Track4.Sp.NautyState.Search n :=
  Id.run do
  let mut st := st
  let mut tc : Int := -1
  let mut tcell := VSet.empty
  let mut size := 0
  if (if first then numcells != n
      else numcells < n && (st.eqlevFirst == level || st.compCanon >= 0)) then
    let hinted := !first && st.compCanon < 0
    let hint := if hinted then st.firsttc[level]! else -1
    let (pos, cell, count) := maketargetcell ctx st.lab st.ptn level tcLevel hint
    tc := Int.ofNat pos
    tcell := cell
    size := count
    if hinted && tc != st.firsttc[level]! then
      st := { st with eqlevFirst := level - 1 }
    st := { st with tctotal := st.tctotal + size }
  if first then
    st := { st with firsttc := st.firsttc.set! level tc }
  return (tc, tcell, size, st)

/-- Classify an off-path node (dense `classify` with the sparse procedures). -/
def classify (ctx : Hex.SparseGraph n) (level numcells : Nat)
    (st : Track4.Sp.NautyState.Search n) : Leaf × Track4.Sp.NautyState.Search n := Id.run do
  let mut st := st
  if st.eqlevFirst != level && st.compCanon < 0 then
    return (.bad, st)
  if numcells != n then
    return (.internal, st)
  if st.eqlevFirst == level then
    st := scatter st.firstlab st
    if st.gcaFirst >= st.noncheaplevel || isautom ctx st.workperm then
      return (.autoFirst, st)
  let mut sr := 0
  if st.compCanon == 0 then
    if level < st.canonlevel then
      st := { st with compCanon := 1 }
    else
      st := { st with
        canong := updatecan ctx st.canong st.canonlab st.samerows
        samerows := n }
      let (c, s) := testcanlab ctx st.canong st.lab
      st := { st with compCanon := c }
      sr := s
  if st.compCanon == 0 then
    st := scatter st.canonlab st
    return (.autoCanon, st)
  else if st.compCanon > 0 then
    return (.better sr, st)
  else
    return (.bad, st)

theorem classify_eq (ctx : Hex.SparseGraph n) (level numcells : Nat)
    (st : Track4.Sp.NautyState.Search n) :
    classify ctx level numcells st =
      Hex.GraphIso.Nauty.Sparse.classify (.ofGraph ctx) level numcells st := rfl

/-- `maketargetcell` is Clight's `mtcOf` of `targetcell_sg`'s result. -/
theorem maketargetcell_eq (ctx : Hex.SparseGraph n) (lab ptn : Array Nat) (level tcLevel : Nat)
    (hint : Int) :
    maketargetcell ctx lab ptn level tcLevel hint =
      (targetcell ctx lab ptn level tcLevel hint,
        worksetOf n lab (targetcell ctx lab ptn level tcLevel hint)
          (cellEnd ptn level (targetcell ctx lab ptn level tcLevel hint + 1)),
        cellEnd ptn level (targetcell ctx lab ptn level tcLevel hint + 1) -
          targetcell ctx lab ptn level tcLevel hint + 1) := rfl

end Track4.Sp.Hx

namespace Track4.Sp.NautyState

open Hex.GraphIso.Nauty

variable {n : Nat}

/-! ## `Same` (Clight `Policy.lean`, at the sparse operations) -/

/-- `s` and `t` agree on every field except the carried store and `order`, and the stores
have the same rows. -/
structure Same (s t : Search n) : Prop where
  eq : ∃ c o, t = { s with canong := c, order := o }
  rows : s.canong.toRows = t.canong.toRows

theorem Same.refl (s : Search n) : Same s s :=
  ⟨⟨s.canong, s.order, rfl⟩, rfl⟩

theorem Same.symm {s t : Search n} (h : Same s t) : Same t s := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := h
  exact ⟨⟨s.canong, s.order, rfl⟩, r.symm⟩

theorem Same.trans {s t u : Search n} (h : Same s t) (h' : Same t u) : Same s u := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := h
  obtain ⟨⟨c', o', rfl⟩, r'⟩ := h'
  exact ⟨⟨c', o', rfl⟩, r.trans r'⟩

/-- A field `Same` keeps. -/
theorem Same.field {s t : Search n} (h : Same s t) {α : Type} (f : Search n → α)
    (hf : ∀ c o, f { s with canong := c, order := o } = f s) : f t = f s := by
  obtain ⟨⟨c, o, rfl⟩, -⟩ := h
  exact hf c o

/-! ## What the policy's operations are -/

theorem cellEnd_succ {ptn : Array Nat} {level a : Nat} (ha : a < ptn.size)
    (hgt : ptn[a]! > level) : cellEnd ptn level a = cellEnd ptn level (a + 1) := by
  unfold cellEnd
  rw [show ptn.size - a = (ptn.size - (a + 1)) + 1 by omega, cellEnd.go, ite_eq_left hgt]

/-- A nontrivial cell exists, so `Sparse.targetcell` picks the start of one. -/
theorem targetcell_mem' (G : Hex.SparseGraph n) (lab ptn : Array Nat) (level tcLevel : Nat)
    (hint : Int) (hp : lab.toList.Perm (List.range n)) (hs : ptn.size = n)
    (hend : ptn[n - 1]! ≤ level) (hne : Sparse.Target.nontrivial (cells ptn level n) ≠ []) :
    Sparse.targetcell (.ofGraph G) lab ptn level tcLevel hint ∈
      Sparse.Target.nontrivial (cells ptn level n) := by
  obtain ⟨l, hl⟩ := Hex.GraphIso.Label.ofArray?_exists hp
  let idx := Sparse.indexCells n lab ptn level (.replicate n n) (.replicate n 0)
  let scratch : Sparse.Scratch := { Sparse.Scratch.fresh n with cellstart := idx.1, cellend := idx.2 }
  have hi := Sparse.indexCells_valid lab ptn (.replicate n n) (.replicate n 0) level hs hend
    (fun i hi => Sparse.perm_bound hp hi) (fun i j hi hj he => Sparse.perm_injective hp hi hj he)
    (by simp) (by simp)
  exact Sparse.targetcell_mem G lab ptn level tcLevel hint scratch l hl hs hend hi hne

/-- `Sparse.maketargetcell` is `Hx.maketargetcell` (nautil.c's cell scan from the target's
start). -/
theorem maketargetcell_mtc (G : Hex.SparseGraph n) (lab ptn : Array Nat) (level tcLevel : Nat)
    (hint : Int) (hp : lab.toList.Perm (List.range n)) (hs : ptn.size = n)
    (hend : ptn[n - 1]! ≤ level) (hne : Sparse.Target.nontrivial (cells ptn level n) ≠ []) :
    Sparse.maketargetcell (.ofGraph G) lab ptn level tcLevel hint =
      Track4.Sp.Hx.maketargetcell G lab ptn level tcLevel hint := by
  have hm := targetcell_mem' G lab ptn level tcLevel hint hp hs hend hne
  have hb := Sparse.Target.bound hs hend hm
  have ho := (Sparse.Target.open_of_mem hs hend hm).1
  unfold Sparse.maketargetcell Track4.Sp.Hx.maketargetcell Track4.Sp.Hx.targetcell
  simp only []
  rw [← cellEnd_succ (by omega) ho]

/-- `Sparse.targetcell` on a partition with fewer than `n` cells: below `n`, at an open
position. -/
theorem sparse_targetcell_lt (G : Hex.SparseGraph n) (lab ptn : Array Nat) (level tcLevel : Nat)
    (hint : Int) (hp : lab.toList.Perm (List.range n)) (hs : ptn.size = n)
    (hend : ptn[n - 1]! ≤ level) (hc : bcount ptn level n < n) :
    Sparse.targetcell (.ofGraph G) lab ptn level tcLevel hint < n ∧
      level < ptn[Sparse.targetcell (.ofGraph G) lab ptn level tcLevel hint]! := by
  have hm := Sparse.targetcell_nontrivial G lab ptn level tcLevel hint hp hs hend hc
  exact ⟨Sparse.Target.bound hs hend hm, (Sparse.Target.open_of_mem hs hend hm).1⟩

/-- What `Sparse.visit` needs (Clight `SparseVisitOk`, at the input graph): the node's
partition facts `refineWith_refine` reads. -/
def SparseVisitOk (level : Nat) (st : Search n) : Prop :=
  st.lab.toList.Perm (List.range n) ∧ st.ptn.size = n ∧ st.ptn[n - 1]! ≤ level ∧
    ∀ v, st.active.mem v = true → v = 0 ∨ st.ptn[v - 1]! ≤ level

/-- What `Sparse.chooseTarget` needs (Clight `SparseTargetOk`): `maketargetCached_eq`'s
conditions, the nontrivial cell whenever the node has fewer than `n` cells. -/
def SparseTargetOk (level numcells : Nat) (st : Search n) : Prop :=
  st.lab.toList.Perm (List.range n) ∧ st.ptn.size = n ∧ st.ptn[n - 1]! ≤ level ∧
    Sparse.Scratch.Valid n st.lab st.ptn level st.canong.scratch ∧
    (numcells ≠ n → Sparse.Target.nontrivial (cells st.ptn level n) ≠ [])

theorem sparse_visit_eq {G : Hex.SparseGraph n} {level numcells : Nat} {st : Search n}
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) (h : SparseVisitOk level st) :
    let a := Sparse.refineWith (.ofGraph G) level st.lab st.ptn st.active numcells
      st.canong.scratch
    let b := Sparse.refine (.ofGraph G) level st.lab st.ptn st.active numcells
    a.lab = b.lab ∧ a.ptn = b.ptn ∧ a.active = b.active ∧ a.numcells = b.numcells ∧
      a.longcode = b.longcode := by
  obtain ⟨hp, hs, hend, ha⟩ := h
  exact NautyVerified.Spec.refineWith_refine G level st.lab st.ptn st.active numcells _ hp hs
    hend ha hb

/-- **The policy's `visit` gives `Hx.visit`'s numbers.** -/
theorem visit_numcells {G : Hex.SparseGraph n} {level numcells : Nat} {st : Search n}
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) (h : SparseVisitOk level st) :
    (Sparse.visit (.ofGraph G) level numcells st).1 = (Hx.visit G level numcells st).1 :=
  (sparse_visit_eq (G := G) (numcells := numcells) hb h).2.2.2.1

theorem visit_code {G : Hex.SparseGraph n} {level numcells : Nat} {st : Search n}
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) (h : SparseVisitOk level st) :
    (Sparse.visit (.ofGraph G) level numcells st).2.1 = (Hx.visit G level numcells st).2.1 :=
  (sparse_visit_eq (G := G) (numcells := numcells) hb h).2.2.2.2

/-- **The policy's `visit` is `Hx.visit` up to `Same`.** -/
theorem visit_same {G : Hex.SparseGraph n} {level numcells : Nat} {st : Search n}
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) (h : SparseVisitOk level st) :
    Same (Hx.visit G level numcells st).2.2 (Sparse.visit (.ofGraph G) level numcells st).2.2 := by
  have e := sparse_visit_eq (G := G) (numcells := numcells) hb h
  refine ⟨⟨{ st.canong with scratch := (Sparse.refineWith (.ofGraph G) level st.lab st.ptn
    st.active numcells st.canong.scratch).toScratch }, st.order, ?_⟩, rfl⟩
  unfold Sparse.visit Hx.visit
  simp only [Id.run, pure, e.1, e.2.1, e.2.2.1]

theorem visit_inv (G : Hex.SparseGraph n) (level numcells : Nat) (st : Search n)
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) :
    Sparse.Scratch.Bounded n (Sparse.visit (.ofGraph G) level numcells st).2.2.canong.scratch :=
  Sparse.visit_bounded (.ofGraph G) level numcells st hb

/-- `Sparse.chooseTarget` is `Hx.chooseTarget` with the scratch `maketargetCached` leaves. -/
theorem sparse_chooseTarget_eq (first : Bool) {G : Hex.SparseGraph n} (tcLevel : Nat)
    {level numcells : Nat} {st : Search n} (h : SparseTargetOk level numcells st) :
    ∃ c : Sparse.Storage n, c.toRows = st.canong.toRows ∧
      Sparse.chooseTarget first (.ofGraph G) tcLevel level numcells st =
        let r := Hx.chooseTarget first G tcLevel level numcells st
        (r.1, r.2.1, r.2.2.1, { r.2.2.2 with canong := c }) := by
  obtain ⟨hp, hs, hend, hv, hne⟩ := h
  by_cases hg : (if first then numcells != n
      else numcells < n && (st.eqlevFirst == level || st.compCanon >= 0)) = true
  · have hn : numcells ≠ n := by
      cases first
      · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hg
        omega
      · simpa using hg
    have he : ∀ hint, (Sparse.maketargetCached (.ofGraph G) st.lab st.ptn level tcLevel hint
        st.canong.scratch).1 = (Track4.Sp.Hx.maketargetcell G st.lab st.ptn level tcLevel hint).1 ∧
        (Sparse.maketargetCached (.ofGraph G) st.lab st.ptn level tcLevel hint
          st.canong.scratch).2.1 =
            (Track4.Sp.Hx.maketargetcell G st.lab st.ptn level tcLevel hint).2.1 ∧
        (Sparse.maketargetCached (.ofGraph G) st.lab st.ptn level tcLevel hint
          st.canong.scratch).2.2.1 =
            (Track4.Sp.Hx.maketargetcell G st.lab st.ptn level tcLevel hint).2.2 := by
      intro hint
      have e := Sparse.maketargetCached_eq G st.lab st.ptn level tcLevel hint st.canong.scratch
        (Hex.GraphIso.Label.ofArray?_exists hp).choose
        (Hex.GraphIso.Label.ofArray?_exists hp).choose_spec hs hend hv (hne hn)
      rw [maketargetcell_mtc G _ _ _ _ _ hp hs hend (hne hn)] at e
      exact ⟨congrArg (·.1) e, congrArg (·.2.1) e, congrArg (·.2.2) e⟩
    refine ⟨{ st.canong with scratch := (Sparse.maketargetCached (.ofGraph G) st.lab st.ptn level
      tcLevel (if !first && st.compCanon < 0 then st.firsttc[level]! else -1)
      st.canong.scratch).2.2.2 }, rfl, ?_⟩
    unfold Sparse.chooseTarget Hx.chooseTarget
    simp only [Id.run, pure, hg, ite_true]
    have he1 := fun hint => (he hint).1
    have he2 := fun hint => (he hint).2.1
    have he3 := fun hint => (he hint).2.2
    simp only [he1, he2, he3]
    cases first <;> by_cases hc : st.compCanon < 0 <;> simp [hc] <;> split <;> simp_all
  · refine ⟨st.canong, rfl, ?_⟩
    unfold Sparse.chooseTarget Hx.chooseTarget
    simp only [Id.run, pure, hg, Bool.false_eq_true, ite_false]
    cases first <;> rfl

/-- **The policy's `chooseTarget` gives `Hx.chooseTarget`'s target.** -/
theorem target_eq (first : Bool) {G : Hex.SparseGraph n} (tcLevel : Nat) {level numcells : Nat}
    {st : Search n} (h : SparseTargetOk level numcells st) :
    (Sparse.chooseTarget first (.ofGraph G) tcLevel level numcells st).1 =
        (Hx.chooseTarget first G tcLevel level numcells st).1 ∧
      (Sparse.chooseTarget first (.ofGraph G) tcLevel level numcells st).2.1 =
        (Hx.chooseTarget first G tcLevel level numcells st).2.1 ∧
      (Sparse.chooseTarget first (.ofGraph G) tcLevel level numcells st).2.2.1 =
        (Hx.chooseTarget first G tcLevel level numcells st).2.2.1 := by
  obtain ⟨c, -, e⟩ := sparse_chooseTarget_eq first (G := G) tcLevel h
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem chooseTarget_canong (first : Bool) (G : Hex.SparseGraph n) (tcLevel level numcells : Nat)
    (st : Search n) : (Hx.chooseTarget first G tcLevel level numcells st).2.2.2.canong = st.canong := by
  unfold Hx.chooseTarget
  cases first <;> simp only [Id.run, pure] <;> (repeat' split) <;> simp

/-- **The policy's `chooseTarget` is `Hx.chooseTarget` up to `Same`.** -/
theorem target_same (first : Bool) {G : Hex.SparseGraph n} (tcLevel : Nat) {level numcells : Nat}
    {st : Search n} (h : SparseTargetOk level numcells st) :
    Same (Hx.chooseTarget first G tcLevel level numcells st).2.2.2
      (Sparse.chooseTarget first (.ofGraph G) tcLevel level numcells st).2.2.2 := by
  obtain ⟨c, hc, e⟩ := sparse_chooseTarget_eq first (G := G) tcLevel h
  rw [e]
  refine ⟨⟨c, _, rfl⟩, ?_⟩
  show (Hx.chooseTarget first G tcLevel level numcells st).2.2.2.canong.toRows = c.toRows
  rw [chooseTarget_canong, hc]

theorem target_inv (first : Bool) (G : Hex.SparseGraph n) (tcLevel level numcells : Nat)
    (st : Search n) (hb : Sparse.Scratch.Bounded n st.canong.scratch) :
    Sparse.Scratch.Bounded n
      (Sparse.chooseTarget first (.ofGraph G) tcLevel level numcells st).2.2.2.canong.scratch :=
  Sparse.chooseTarget_bounded first (.ofGraph G) tcLevel level numcells st hb

theorem classify_inv (G : Hex.SparseGraph n) (level numcells : Nat) (st : Search n)
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) :
    Sparse.Scratch.Bounded n (Hx.classify G level numcells st).2.canong.scratch := by
  rw [Track4.Sp.Hx.classify_eq, Sparse.classify_scratch]
  exact hb

/-- The policy's `child`: HexGraphIso's, then `Storage.invalidate`. -/
theorem child_same (first : Bool) (level tc tv : Nat) (st : Search n) :
    Same (child first level tc tv st)
      (Generic.Policy.child (γ := Sparse.Graph n) first level tc tv st) :=
  ⟨⟨_, _, rfl⟩, rfl⟩

theorem child_inv (first : Bool) (level tc tv : Nat) (st : Search n)
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) :
    Sparse.Scratch.Bounded n
      (Generic.Policy.child (γ := Sparse.Graph n) first level tc tv st).canong.scratch :=
  (Sparse.child_valid first level tc tv st hb).toBounded

/-- The policy's `recover`: HexGraphIso's, then `Storage.invalidate`. -/
theorem recover_same (inf level : Nat) (st : Search n) :
    Same (recover inf level st) (Generic.Policy.recover (γ := Sparse.Graph n) inf level st) :=
  ⟨⟨_, _, rfl⟩, rfl⟩

theorem recover_inv (inf level : Nat) (st : Search n)
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) :
    Sparse.Scratch.Bounded n
      (Generic.Policy.recover (γ := Sparse.Graph n) inf level st).canong.scratch :=
  (Sparse.recover_valid inf level st hb).toBounded

/-- The policy's `afterSweep` also multiplies `order` on the first path. -/
theorem afterSweep_same (first : Bool) (level size index : Nat) (st : Search n) :
    Same (afterSweep first level size index st)
      (Generic.Policy.afterSweep (γ := Sparse.Graph n) first level size index st) := by
  cases first
  · exact Same.refl _
  · exact ⟨⟨_, _, rfl⟩, rfl⟩

theorem afterSweep_inv (G : Hex.SparseGraph n) (first : Bool) (level size index : Nat)
    (st : Search n) (hb : Sparse.Scratch.Bounded n st.canong.scratch) :
    Sparse.Scratch.Bounded n
      (Generic.Policy.afterSweep (γ := Sparse.Graph n) first level size index st).canong.scratch :=
  (Sparse.boundsPolicy (.ofGraph G) 0 0).afterSweep first level size index st hb

/-! ## The memory representation reads nothing `Same` does not keep -/

theorem SInv.same {s t : Search n} (h : SInv s) (hs : Same s t) : SInv t := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := hs
  exact { h with canongSize := by rw [← r]; exact h.canongSize }

theorem SInv_same {s t : Search n} (hs : Same s t) : SInv s ↔ SInv t :=
  ⟨fun h => h.same hs, fun h => h.same hs.symm⟩

theorem ArraysAt_same {S : SLoc} {ctx : Hex.SparseGraph n} {s t : Search n} (hs : Same s t) :
    ArraysAt S ctx s = ArraysAt S ctx t := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := hs
  exact (ArraysAt_congr (by simp only [arrs, r])).symm

/-- **`NautyStatics` reads nothing `Same` does not keep** (Clight `SearchAtG.same`). -/
theorem NautyStatics_same {S : SLoc} {ctx : Hex.SparseGraph n} {s t : Search n} {pre nsp : Bool}
    {chain : List TcNode} (hs : Same s t) :
    NautyStatics S ctx s pre nsp chain = NautyStatics S ctx t pre nsp chain := by
  have hi := SInv_same hs
  have ha := ArraysAt_same (S := S) (ctx := ctx) hs
  obtain ⟨⟨c, o, rfl⟩, -⟩ := hs
  funext m
  simp only [NautyStatics, ha, hi]
  rfl

/-! ## The root call -/

open NautyVerified.Spec.SearchInf in
/-- The root call of `nauty()` on a sparse graph satisfies `sparseNodeOk` (Clight
`sparseNodeOk_init`, with the fresh scratch's bound). -/
theorem sparseNodeOk_init {k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n) :
    let p := Sparse.initialPartitionWith n k G.coloring.cells.toArray Fin.val
    sparseNodeOk G true 1 p.2.length (sparseInitialC (.ofGraph G.graph) p.1 p.2) := by
  intro p
  refine ⟨SparseNodeOk.root G hn0, ⟨fun v hv => ?_, initActive_card n _⟩,
    (Sparse.Scratch.fresh_valid n #[] #[] 1).toBounded⟩
  have hok := (Sparse.NodeInv.initial G hn0).spec.node
  rcases hok.starts v hv with h | h
  · exact .inl h
  · right
    show (initPtn n nautyInfinity p.2)[v - 1]! ≤ 1
    have h' : (initPtn n (n + 2) p.2)[v - 1]! ≤ 1 := h
    rw [← initPtn_map (a := n + 2) (b := nautyInfinity) (by omega), getElem!_map_phi (by omega),
      phi_ne (show (initPtn n (n + 2) p.2)[v - 1]! ≠ n + 2 by omega)]
    exact h'

end Track4.Sp.NautyState
