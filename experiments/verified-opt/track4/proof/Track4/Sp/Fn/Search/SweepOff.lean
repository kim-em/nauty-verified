import Track4.Sp.Fn.Search.Sweep
import HexGraphIso.Nauty.Policy.Storage

/-!
# The off-path sweep at `Sparse.policy` (hand-maintained; spOtherA)

The off-path counterparts of `Sp/Fn/Search/Sweep.lean`'s section 2, for `othernode0`:
`otherChild` (dense text at the policy; `otherChild_eq` is `rfl` against
`Track4Sweep.otherChildG`), `sweep_false_none/some`, `node_false_succ`, and the sweep invariant
`SweepOkOff` (= `SparseSweepOff₀ ∧ Store ∧ GcaSw ∧ Scratch.Bounded`; `.1` is the renamed-run part
as in dense), `nodeOk_sweepOff`, `sweepOkOff_tc`, `sparseNodeOk_childOff`, `sweepOkOff_next`,
`SweepOkOff.pos`.
-/

namespace Track4SpSweep

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec.SearchInf
open Track4.Sp.NautyState (nautyInf sparseNodeOk child_inv recover_inv)

set_option linter.unusedSimpArgs false

variable {n : Nat}

local notation "SState" => Track4.Sp.NautyState.Search

/-- One child of an off-path sweep (the policy's `otherChildG` in the dense text). -/
def otherChild (ctx : Hex.SparseGraph n) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n)
    (st : SState n) : Exit × VSet n × SState n :=
  let r := Generic.node false (Sparse.Graph.ofGraph ctx) inf tl fuel (level + 1) (nc + 1)
    (childP false level tc tv st)
  let st := { r.2 with fixedpts := r.2.fixedpts.erase tv }
  match r.1 with
  | .fuel => (.fuel, tcell, st)
  | .unwind target short =>
    if target < level then (.unwind target short, tcell, st) else
      let tcell := if short then shortprune tcell st else tcell
      let tcell := if tv == tv1 then longprune tcell st.fixedpts st.autos else tcell
      (.done, tcell, recoverP inf level st)
  | .done =>
    let tcell := if tv == tv1 then longprune tcell st.fixedpts st.autos else tcell
    (.done, tcell, recoverP inf level st)

theorem otherChild_eq (ctx : Hex.SparseGraph n) (inf tl fuel level nc tc tv1 tv : Nat)
    (tcell : VSet n) (st : SState n) :
    otherChild ctx inf tl fuel level nc tc tv1 tv tcell st =
      Track4Sweep.otherChildG (Sparse.Graph.ofGraph ctx) inf tl fuel level nc tc tv1 tv tcell st :=
  rfl

theorem sweep_false_none (ctx : Hex.SparseGraph n) (inf tl fuel cfuel level nc tc tv1 index : Nat)
    (tcell : VSet n) (st : SState n) :
    Generic.sweep false (Sparse.Graph.ofGraph ctx) inf tl fuel cfuel level nc tc tv1 none tcell
      index st = (.done, index, st) :=
  Track4Sweep.sweep_false_noneG (P := Sparse.policy (n := n)) (Sparse.Graph.ofGraph ctx) inf tl fuel
    cfuel level nc tc tv1 index tcell st

theorem sweep_false_some (ctx : Hex.SparseGraph n) (inf tl fuel cfuel level nc tc tv1 tv index : Nat)
    (tcell : VSet n) (st : SState n) :
    Generic.sweep false (Sparse.Graph.ofGraph ctx) inf tl fuel (cfuel + 1) level nc tc tv1 (some tv)
        tcell index st =
      match otherChild ctx inf tl fuel level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        Generic.sweep false (Sparse.Graph.ofGraph ctx) inf tl fuel cfuel level nc tc tv1
          (tcell'.nextElem (some tv)) tcell' index st'
      | (e, _, st') => (e, index, st') := by
  rw [Track4Sweep.sweep_false_someG (P := Sparse.policy (n := n)), ← otherChild_eq]
  generalize otherChild ctx inf tl fuel level nc tc tv1 tv tcell st = r
  rcases r with ⟨_ | _ | _, a, b⟩ <;> rfl

/-- `node false` with fuel left, as `othernode0` runs it (the policy's operations). -/
theorem node_false_succ (ctx : Hex.SparseGraph n) (inf tl fuel level nc : Nat) (st : SState n) :
    Generic.node false (Sparse.Graph.ofGraph ctx) inf tl (fuel + 1) level nc st =
      let v := Sparse.visit (.ofGraph ctx) level nc st
      let st₁ := compareCodes level v.2.1 v.2.2
      let ct := Sparse.chooseTarget false (.ofGraph ctx) tl level v.1 st₁
      let cl := Sparse.classify (.ofGraph ctx) level v.1 ct.2.2.2
      let lx := leafExit cl.1 level cl.2
      match lx.1 with
      | .done =>
        let tv := ct.2.1.nextElem none
        let sw := Generic.sweep false (Sparse.Graph.ofGraph ctx) inf tl fuel (n + 1) level v.1
          ct.1.toNat (tv.getD 0) tv ct.2.1 0 (cheapCheck false level lx.2)
        match sw.1 with
        | .done => (.unwind (level - 1) false, afterSweepP false level ct.2.2.1 sw.2.1 sw.2.2)
        | _ => (sw.1, sw.2.2)
      | _ => (lx.1, lx.2) :=
  Track4Sweep.node_false_succG (P := Sparse.policy (n := n)) (Sparse.Graph.ofGraph ctx) inf tl fuel
    level nc st

/-! ## The off-path sweep invariant -/

/-- The sweep invariant of an off-path node: `SparseSweepOff`'s three conjuncts (`.1` is the
renamed-run part, as dense `SweepOkOff.1`) and the scratch bound. -/
def SweepOkOff {k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (level numcells tc : Nat)
    (cell : VSet n) (cursor : Option Nat) (st : SState n) : Prop :=
  SparseSweepOff₀ G level numcells tc cell cursor st ∧ Sparse.Store G.graph st ∧ GcaSw level st ∧
    Sparse.Scratch.Bounded n st.canong.scratch

theorem SweepOkOff.toSparse {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc : Nat} {cell : VSet n} {cursor : Option Nat} {st : SState n}
    (h : SweepOkOff G level numcells tc cell cursor st) :
    SparseSweepOff G level numcells tc cell cursor st := ⟨h.1, h.2.1, h.2.2.1⟩

theorem SweepOkOff.bounded {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc : Nat} {cell : VSet n} {cursor : Option Nat} {st : SState n}
    (h : SweepOkOff G level numcells tc cell cursor st) :
    Sparse.Scratch.Bounded n st.canong.scratch := h.2.2.2

theorem SweepOkOff.gca {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc : Nat} {cell : VSet n} {cursor : Option Nat} {st : SState n}
    (h : SweepOkOff G level numcells tc cell cursor st) : GcaSw level st := h.2.2.1

/-- An off-path node that continues to its sweep starts it in `SweepOkOff` (dense
`NautyVerified.Spec.SearchInf.nodeOk_sweepOff`, at the policy's states). -/
theorem nodeOk_sweepOff {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level numcells : Nat}
    {st : SState n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : sparseNodeOk G false level numcells st) (tcLevel : Nat) :
    let g : Sparse.Graph n := .ofGraph G.graph
    let v := Sparse.visit g level numcells st
    let st₁ := compareCodes level v.2.1 v.2.2
    let ct := Sparse.chooseTarget false g tcLevel level v.1 st₁
    let cl := Sparse.classify g level v.1 ct.2.2.2
    let lx := leafExit cl.1 level cl.2
    lx.1 = .done →
      SweepOkOff G level v.1 ct.1.toNat ct.2.1 (ct.2.1.nextElem none) (cheapCheck false level lx.2) :=
  fun hd => by
    obtain ⟨h1, h2, h3⟩ := sparse_sweepOff_start hn0 hn h.1 tcLevel hd
    refine ⟨h1, h2, h3, ?_⟩
    have hint := (leafExit_done _ _ _).1 hd
    have hlx : ∀ (l : Leaf) (s : SState n), l = .internal → (leafExit l level s).2 = s := by
      intro l s e; rw [e]; rfl
    rw [hlx _ _ hint]
    have hb := Sparse.chooseTarget_bounded false (.ofGraph G.graph) tcLevel level
      (Sparse.visit (.ofGraph G.graph) level numcells st).1
      (compareCodes level (Sparse.visit (.ofGraph G.graph) level numcells st).2.1
        (Sparse.visit (.ofGraph G.graph) level numcells st).2.2)
      (by
        rw [Hex.GraphIso.Nauty.SearchState.compare_storage]
        exact Sparse.visit_bounded (.ofGraph G.graph) level numcells st h.2.2)
    have hc := Track4.Sp.NautyState.classify_inv G.graph level
      (Sparse.visit (.ofGraph G.graph) level numcells st).1 _ hb
    rw [Track4.Sp.Hx.classify_eq] at hc
    unfold cheapCheck
    split <;> exact hc

/-- The target cell of an off-path sweep starts a cell. -/
theorem sweepOkOff_tc {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv : Nat}
    {cell : VSet n} {st : SState n}
    (h : SweepOkOff G level nc tc cell (some tv) st) : tc = 0 ∨ st.ptn[tc - 1]! ≤ level := by
  obtain ⟨⟨t, s, rfl, -, hok, htarget, hcur, -⟩, -⟩ := h
  exact sparse_sweep_tc t hok htarget (hcur tv rfl)

/-- The current vertex is in the target cell, which is a cell of `lab` from `tc` (dense
`SweepOkOff₀.pos'`). -/
theorem SweepOkOff.pos {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv : Nat}
    {cell : VSet n} {st : SState n}
    (h : SweepOkOff G level nc tc cell (some tv) st) :
    tv < n ∧ tc < n ∧ ∃ j, tc ≤ j ∧ j < n ∧ st.lab[j]! = tv := by
  obtain ⟨⟨t, st₀, rfl, -, -, htarget, hcur, -⟩, -⟩ := h
  exact sparse_sweep_args t htarget (hcur tv rfl)

/-- **Each child of an off-path sweep is called in `sparseNodeOk`** (dense `nodeOk_childOff`). -/
theorem sparseNodeOk_childOff {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv : Nat}
    {cell : VSet n} {st : SState n} (hn0 : 0 < n)
    (h : SweepOkOff G level nc tc cell (some tv) st) :
    sparseNodeOk G false (level + 1) (nc + 1) (childP false level tc tv st) :=
  ⟨sparse_sweepOff_child hn0 h.toSparse,
    activeOk_childP false level nc tc tv st (sweepOkOff_tc h),
    child_inv false level tc tv st h.bounded⟩

/-- A child step of an off-path sweep that does not end it leaves `SweepOkOff`. -/
theorem sweepOkOff_next {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc tv1 tv : Nat} {cell : VSet n} {st : SState n} (hn0 : 0 < n)
    (hn : n + 2 < nautyInfinity) (h : SweepOkOff G level numcells tc cell (some tv) st)
    (ctx : Hex.SparseGraph n) (hctx : ctx = G.graph) (fuel : Nat)
    (hdone : (otherChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).1 = .done) :
    SweepOkOff G level numcells tc
      (otherChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).2.1
      ((otherChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).2.1.nextElem (some tv))
      (otherChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).2.2 := by
  subst hctx
  have hs := sparse_sweepOff_next (tv1 := tv1) hn0 hn h.toSparse fuel hdone
  refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
  have hb := h.bounded
  rw [otherChild_eq] at hdone ⊢
  unfold Track4Sweep.otherChildG at hdone ⊢
  have hn1 := Sparse.node_bounded (.ofGraph G.graph) false nautyInf 100 fuel (level + 1)
    (numcells + 1) (childP false level tc tv st) (child_inv false level tc tv st hb)
  generalize Generic.node false (Sparse.Graph.ofGraph G.graph) nautyInf 100 fuel (level + 1)
    (numcells + 1) (Generic.Policy.child (n := n) false level tc tv st) = r at hn1 hdone ⊢
  obtain ⟨e, s⟩ := r
  have hs' : Sparse.Scratch.Bounded n
      (Generic.Policy.leaveChild (σ := SState n) (n := n) (γ := Sparse.Graph n) tv s).canong.scratch :=
    hn1
  cases e with
  | fuel => simp at hdone
  | unwind tg sh =>
    by_cases ht : tg < level
    · simp [ht] at hdone
    · simp only [ht, ite_false]
      exact recover_inv _ _ _ hs'
  | done => exact recover_inv _ _ _ hs'

end Track4SpSweep
