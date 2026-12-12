import Track4.Fn.Search.SInv
import NautyVerified.Spec.Gca

/-!
# The sweep invariants and the node/sweep unfoldings (shared by `firstpathnode0` and `othernode0`)

Verbatim port of the CompCert-free Clight files
`NautyVerified/Proofs/Search/Node/FirstHex.lean`, `OtherHex.lean`, `GcaSteps.lean`, `OkOff.lean`
and `OkFirst.lean` (each depends on CompCert only through its imports). The statements and
proofs are unchanged; only the imports and the namespace differ (`Track4Sweep` instead of
`NautyVerified.Proofs.Search`). Each section below names its source file.

* `firstChild`, `sweep_true_none/some`, `node_true_succ` (FirstHex); `otherChild`,
  `sweep_false_none/some`, `node_false_succ` (OtherHex): `node`/`sweep` in nauty.c's order.
* `GcaSw` steps (GcaSteps), `sweepOkOff_next` (OkOff).
* `SweepOkFirst₀`, `SweepOkFirst`, `nodeOk_sweepFirst`, `sweepOkFirst_child`,
  `sweepOkFirst_next` (OkFirst).
-/


/-! # Source: `NautyVerified/Proofs/Search/Node/FirstHex.lean` (verbatim) -/

/-!
# HexGraphIso's first-path node, step by step

`node_true_succ` and `sweep_true_some` unfold `node true` and one step of
`sweep true` into the order nauty.c's `firstpathnode0` runs them: refine
(`visit`), record the code (`recordFirst`), choose the target cell
(`chooseTarget true`), install the first leaf (`firstterminal`) or test for a
cheap automorphism (`cheapCheck true`), then sweep the target cell. Each
vertex whose orbit it represents (`firstChild`) is individualized (`child`),
recursed on (the first vertex on the first path, the others off it), recorded
after the first child (`afterChildFirst`), erased from the fixed points, and on
return the cell is pruned (`shortprune` on request) and the partition
recovered (`recover`).
-/

namespace Track4Sweep

open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

variable {n : Nat}

/-- One vertex of a first-path sweep: the exit, the pruned target cell, the state. -/
def firstChild (ctx : Ctx n) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n)
    (st : Search n) : Exit × VSet n × Search n :=
  if st.orbits[tv]! == tv then
    let r := node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1) (child true level tc tv st)
    let s := if tv == tv1 then afterChildFirst level tv1 r.2 else r.2
    let s := { s with fixedpts := s.fixedpts.erase tv }
    match r.1 with
    | .fuel => (.fuel, tcell, s)
    | .unwind target short =>
      if target < level then (.unwind target short, tcell, s) else
        ((.done), (if short then shortprune tcell s else tcell), Hex.GraphIso.Nauty.recover inf level s)
    | .done => (.done, tcell, Hex.GraphIso.Nauty.recover inf level s)
  else (.done, tcell, st)

theorem sweep_true_none (ctx : Ctx n) (inf tl fuel cfuel level nc tc tv1 index : Nat)
    (tcell : VSet n) (st : Search n) :
    sweep true ctx inf tl fuel cfuel level nc tc tv1 none tcell index st = (.done, index, st) := by
  rw [sweep]

theorem sweep_true_some (ctx : Ctx n) (inf tl fuel cfuel level nc tc tv1 tv index : Nat)
    (tcell : VSet n) (st : Search n) :
    sweep true ctx inf tl fuel (cfuel + 1) level nc tc tv1 (some tv) tcell index st =
      match firstChild ctx inf tl fuel level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        sweep true ctx inf tl fuel cfuel level nc tc tv1 (tcell'.nextElem (some tv)) tcell'
          (if st'.orbits[tv]! == tv1 then index + 1 else index) st'
      | (e, _, st') => (e, index, st') := by
  rw [sweep]
  simp only [Id.run, pure, firstChild, Bool.not_true, Bool.false_or, Bool.true_and]
  by_cases ho : (st.orbits[tv]! == tv) = true
  · simp only [ho, ite_true]
    rcases (node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1) (child true level tc tv st)).1 with
      _ | ⟨target, short⟩ | _
    · cases htv : tv == tv1 <;> simp only [htv, ite_true, ite_false, Bool.false_eq_true] <;> rfl
    · by_cases ht : target < level
      · cases htv : tv == tv1 <;> simp [ht, htv]
      · cases htv : tv == tv1 <;> cases short <;> simp only [ht, htv, ite_true, ite_false,
          Bool.false_eq_true, Bool.not_true, Bool.false_and] <;> rfl
    · cases htv : tv == tv1 <;> simp only [htv, ite_true, ite_false, Bool.false_eq_true,
        Bool.not_true, Bool.false_and] <;> rfl
  · simp only [ho, Bool.false_eq_true, ite_false]

/-- `node true` with fuel left, as `firstpathnode0` runs it. -/
theorem node_true_succ (ctx : Ctx n) (inf tl fuel level nc : Nat) (st : Search n) :
    node true ctx inf tl (fuel + 1) level nc st =
      let v := visit ctx level nc st
      let st₁ := recordFirst level v.2.1 v.2.2
      let ct := chooseTarget true ctx tl level v.1 st₁
      if v.1 = n then (.unwind (level - 1) false, firstterminal level ct.2.2.2) else
        let tv := ct.2.1.nextElem none
        let sw := sweep true ctx inf tl fuel (n + 1) level v.1 ct.1.toNat (tv.getD 0) tv ct.2.1 0
          (cheapCheck true level ct.2.2.2)
        match sw.1 with
        | .done => (.unwind (level - 1) false, afterSweep true level ct.2.2.1 sw.2.1 sw.2.2)
        | _ => (sw.1, sw.2.2) := by
  rw [node]
  simp only [Id.run, pure, ite_true]
  by_cases hv : (visit ctx level nc st).1 = n
  · simp [hv]
  · simp only [hv, ite_false, beq_iff_eq]
    split <;> rename_i h <;> simp only [h]

/-! ### For any search policy

The same steps for `Generic.node` and `Generic.sweep` at any policy `P`
(`firstChildG`, `sweep_true_someG`, `node_true_succG`). -/

section Generic

open Generic (Policy)

variable {σ γ : Type} [P : Generic.Policy σ n (γ := γ)]

/-- `firstChild` for the policy `P`. -/
def firstChildG (ctx : γ) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n) (st : σ) :
    Exit × VSet n × σ :=
  if Policy.orbit (n := n) st tv == tv then
    let r := Generic.node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1)
      (Policy.child (n := n) true level tc tv st)
    let s := if tv == tv1 then Policy.afterChildFirst (n := n) level tv1 r.2 else r.2
    let s := Policy.leaveChild (n := n) tv s
    match r.1 with
    | .fuel => (.fuel, tcell, s)
    | .unwind target short =>
      if target < level then (.unwind target short, tcell, s) else
        ((.done), (if short then Policy.shortprune (n := n) tcell s else tcell),
          Policy.recover (n := n) inf level s)
    | .done => (.done, tcell, Policy.recover (n := n) inf level s)
  else (.done, tcell, st)

theorem sweep_true_noneG (ctx : γ) (inf tl fuel cfuel level nc tc tv1 index : Nat)
    (tcell : VSet n) (st : σ) :
    Generic.sweep true ctx inf tl fuel cfuel level nc tc tv1 none tcell index st =
      (.done, index, st) := by
  rw [Generic.sweep]

theorem sweep_true_someG (ctx : γ) (inf tl fuel cfuel level nc tc tv1 tv index : Nat)
    (tcell : VSet n) (st : σ) :
    Generic.sweep true ctx inf tl fuel (cfuel + 1) level nc tc tv1 (some tv) tcell index st =
      match firstChildG ctx inf tl fuel level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        Generic.sweep true ctx inf tl fuel cfuel level nc tc tv1 (tcell'.nextElem (some tv)) tcell'
          (if Policy.orbit (n := n) st' tv == tv1 then index + 1 else index) st'
      | (e, _, st') => (e, index, st') := by
  rw [Generic.sweep]
  unfold Generic.sweepStep Generic.advance Generic.resume
  simp only [Id.run, pure, firstChildG, Bool.not_true, Bool.false_or, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ite_false]
  by_cases ho : (Policy.orbit (n := n) st tv == tv) = true
  · simp only [ho, ite_true]
    rcases (Generic.node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1)
        (Policy.child (n := n) true level tc tv st)).1 with _ | ⟨target, short⟩ | _
    · cases htv : tv == tv1 <;> simp only [htv, ite_true, ite_false, Bool.false_eq_true] <;> rfl
    · by_cases ht : target < level
      · cases htv : tv == tv1 <;> simp [ht, htv]
      · cases htv : tv == tv1 <;> cases short <;> simp only [ht, htv, ite_true, ite_false,
          Bool.false_eq_true, Bool.not_true, Bool.false_and] <;> rfl
    · cases htv : tv == tv1 <;> simp only [htv, ite_true, ite_false, Bool.false_eq_true,
        Bool.not_true, Bool.false_and] <;> rfl
  · simp only [ho, Bool.false_eq_true, ite_false]

/-- `node true` with fuel left, for the policy `P`. -/
theorem node_true_succG (ctx : γ) (inf tl fuel level nc : Nat) (st : σ) :
    Generic.node true ctx inf tl (fuel + 1) level nc st =
      let v := Policy.visit (n := n) ctx level nc st
      let st₁ := Policy.recordFirst (n := n) level v.2.1 v.2.2
      let ct := Policy.chooseTarget (n := n) true ctx tl level v.1 st₁
      if v.1 = n then (.unwind (level - 1) false, Policy.firstterminal (n := n) level ct.2.2.2) else
        let tv := ct.2.1.nextElem none
        let sw := Generic.sweep true ctx inf tl fuel (n + 1) level v.1 ct.1.toNat (tv.getD 0) tv
          ct.2.1 0 (Policy.cheapCheck (n := n) true level ct.2.2.2)
        match sw.1 with
        | .done => (.unwind (level - 1) false,
            Policy.afterSweep (n := n) true level ct.2.2.1 sw.2.1 sw.2.2)
        | _ => (sw.1, sw.2.2) := by
  rw [Generic.node]
  unfold Generic.nodeStep
  simp only [Id.run, pure, ite_true]
  by_cases hv : (Policy.visit (n := n) ctx level nc st).1 = n
  · simp [hv]
  · simp only [hv, ite_false, beq_iff_eq]
    split <;> rename_i h <;> simp only [h]

end Generic

end Track4Sweep


/-! # Source: `NautyVerified/Proofs/Search/Node/OtherHex.lean` (verbatim) -/

/-!
# HexGraphIso's off-path node, step by step

`node_false_succ` and `sweep_false_some` unfold `node false` and one step of
`sweep false` into the order nauty.c's `othernode0` runs them: refine
(`visit`), compare codes (`compareCodes`), choose the target cell
(`chooseTarget false`), classify the node (`classify`, `leafExit`), test for a
cheap automorphism (`cheapCheck false`), then sweep the target cell; each child
(`otherChild`) individualizes a vertex (`child`), recurses, erases the fixed
point, and on return prunes the cell (`shortprune` on request, `longprune`
after the first child) and recovers the partition (`recover`).
-/

namespace Track4Sweep

open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

variable {n : Nat}

/-- One child of an off-path sweep: the exit, the pruned target cell, the state. -/
def otherChild (ctx : Ctx n) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n)
    (st : Search n) : Exit × VSet n × Search n :=
  let r := node false ctx inf tl fuel (level + 1) (nc + 1) (child false level tc tv st)
  let st := { r.2 with fixedpts := r.2.fixedpts.erase tv }
  match r.1 with
  | .fuel => (.fuel, tcell, st)
  | .unwind target short =>
    if target < level then (.unwind target short, tcell, st) else
      let tcell := if short then shortprune tcell st else tcell
      let tcell := if tv == tv1 then longprune tcell st.fixedpts st.autos else tcell
      (.done, tcell, Hex.GraphIso.Nauty.recover inf level st)
  | .done =>
    let tcell := if tv == tv1 then longprune tcell st.fixedpts st.autos else tcell
    (.done, tcell, Hex.GraphIso.Nauty.recover inf level st)

theorem sweep_false_none (ctx : Ctx n) (inf tl fuel cfuel level nc tc tv1 index : Nat)
    (tcell : VSet n) (st : Search n) :
    sweep false ctx inf tl fuel cfuel level nc tc tv1 none tcell index st = (.done, index, st) := by
  rw [sweep]

theorem sweep_false_some (ctx : Ctx n) (inf tl fuel cfuel level nc tc tv1 tv index : Nat)
    (tcell : VSet n) (st : Search n) :
    sweep false ctx inf tl fuel (cfuel + 1) level nc tc tv1 (some tv) tcell index st =
      match otherChild ctx inf tl fuel level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        sweep false ctx inf tl fuel cfuel level nc tc tv1 (tcell'.nextElem (some tv)) tcell' index st'
      | (e, _, st') => (e, index, st') := by
  rw [sweep]
  simp only [Id.run, pure, otherChild, Bool.not_false, Bool.true_or, ite_true,
    Bool.false_and, Bool.false_eq_true, ite_false]
  rcases (node false ctx inf tl fuel (level + 1) (nc + 1) (child false level tc tv st)).1 with
    _ | ⟨target, short⟩ | _
  · cases htv : tv == tv1 <;> simp only [htv, Bool.true_and, ite_true, ite_false,
      Bool.false_eq_true] <;> rfl
  · by_cases ht : target < level
    · simp [ht]
    · cases htv : tv == tv1 <;> cases short <;> simp only [ht, htv, Bool.true_and, ite_true,
        ite_false, Bool.false_eq_true] <;> rfl
  · rfl

/-- `node false` with fuel left, as `othernode0` runs it. -/
theorem node_false_succ (ctx : Ctx n) (inf tl fuel level nc : Nat) (st : Search n) :
    node false ctx inf tl (fuel + 1) level nc st =
      let v := visit ctx level nc st
      let st₁ := compareCodes level v.2.1 v.2.2
      let ct := chooseTarget false ctx tl level v.1 st₁
      let cl := classify ctx level v.1 ct.2.2.2
      let lx := leafExit cl.1 level cl.2
      match lx.1 with
      | .done =>
        let tv := ct.2.1.nextElem none
        let sw := sweep false ctx inf tl fuel (n + 1) level v.1 ct.1.toNat (tv.getD 0) tv ct.2.1 0
          (cheapCheck false level lx.2)
        match sw.1 with
        | .done => (.unwind (level - 1) false, afterSweep false level ct.2.2.1 sw.2.1 sw.2.2)
        | _ => (sw.1, sw.2.2)
      | _ => (lx.1, lx.2) := by
  rw [node]
  simp only [Id.run, pure, Bool.false_eq_true, ite_false]
  rcases (leafExit (classify ctx level (visit ctx level nc st).1
      (chooseTarget false ctx tl level (visit ctx level nc st).1
        (compareCodes level (visit ctx level nc st).2.1 (visit ctx level nc st).2.2)).2.2.2).1 level
      (classify ctx level (visit ctx level nc st).1
      (chooseTarget false ctx tl level (visit ctx level nc st).1
        (compareCodes level (visit ctx level nc st).2.1 (visit ctx level nc st).2.2)).2.2.2).2).1 with
    _ | _ | _ <;> rfl

/-! ### For any search policy

The same steps for `Generic.node` and `Generic.sweep` at any policy `P`
(`otherChildG`, `sweep_false_someG`, `node_false_succG`). -/

section Generic

open Generic (Policy)

variable {σ γ : Type} [P : Generic.Policy σ n (γ := γ)]

/-- `otherChild` for the policy `P`. -/
def otherChildG (ctx : γ) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n) (st : σ) :
    Exit × VSet n × σ :=
  let r := Generic.node false ctx inf tl fuel (level + 1) (nc + 1)
    (Policy.child (n := n) false level tc tv st)
  let st := Policy.leaveChild (n := n) tv r.2
  match r.1 with
  | .fuel => (.fuel, tcell, st)
  | .unwind target short =>
    if target < level then (.unwind target short, tcell, st) else
      let tcell := if short then Policy.shortprune (n := n) tcell st else tcell
      let tcell := if tv == tv1 then Policy.longprune (n := n) tcell st else tcell
      (.done, tcell, Policy.recover (n := n) inf level st)
  | .done =>
    let tcell := if tv == tv1 then Policy.longprune (n := n) tcell st else tcell
    (.done, tcell, Policy.recover (n := n) inf level st)

theorem sweep_false_noneG (ctx : γ) (inf tl fuel cfuel level nc tc tv1 index : Nat)
    (tcell : VSet n) (st : σ) :
    Generic.sweep false ctx inf tl fuel cfuel level nc tc tv1 none tcell index st =
      (.done, index, st) := by
  rw [Generic.sweep]

theorem sweep_false_someG (ctx : γ) (inf tl fuel cfuel level nc tc tv1 tv index : Nat)
    (tcell : VSet n) (st : σ) :
    Generic.sweep false ctx inf tl fuel (cfuel + 1) level nc tc tv1 (some tv) tcell index st =
      match otherChildG ctx inf tl fuel level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        Generic.sweep false ctx inf tl fuel cfuel level nc tc tv1 (tcell'.nextElem (some tv))
          tcell' index st'
      | (e, _, st') => (e, index, st') := by
  rw [Generic.sweep]
  unfold Generic.sweepStep Generic.advance Generic.resume
  simp only [Id.run, pure, otherChildG, Bool.not_false, Bool.true_or, ite_true,
    Bool.false_and, Bool.false_eq_true, ite_false]
  rcases (Generic.node false ctx inf tl fuel (level + 1) (nc + 1)
      (Policy.child (n := n) false level tc tv st)).1 with _ | ⟨target, short⟩ | _
  · cases htv : tv == tv1 <;> simp only [htv, Bool.true_and, ite_true, ite_false,
      Bool.false_eq_true] <;> rfl
  · by_cases ht : target < level
    · simp [ht]
    · cases htv : tv == tv1 <;> cases short <;> simp only [ht, htv, Bool.true_and, ite_true,
        ite_false, Bool.false_eq_true] <;> rfl
  · rfl

/-- `node false` with fuel left, for the policy `P`. -/
theorem node_false_succG (ctx : γ) (inf tl fuel level nc : Nat) (st : σ) :
    Generic.node false ctx inf tl (fuel + 1) level nc st =
      let v := Policy.visit (n := n) ctx level nc st
      let st₁ := Policy.compareCodes (n := n) level v.2.1 v.2.2
      let ct := Policy.chooseTarget (n := n) false ctx tl level v.1 st₁
      let cl := Policy.classify (n := n) ctx level v.1 ct.2.2.2
      let lx := Policy.leafExit (n := n) cl.1 level cl.2
      match lx.1 with
      | .done =>
        let tv := ct.2.1.nextElem none
        let sw := Generic.sweep false ctx inf tl fuel (n + 1) level v.1 ct.1.toNat (tv.getD 0) tv
          ct.2.1 0 (Policy.cheapCheck (n := n) false level lx.2)
        match sw.1 with
        | .done => (.unwind (level - 1) false,
            Policy.afterSweep (n := n) false level ct.2.2.1 sw.2.1 sw.2.2)
        | _ => (sw.1, sw.2.2)
      | _ => (lx.1, lx.2) := by
  rw [Generic.node]
  unfold Generic.nodeStep
  simp only [Id.run, pure, Bool.false_eq_true, ite_false]
  split <;> rename_i h <;> simp only [h] <;> rfl

end Generic

end Track4Sweep


/-! # Source: `NautyVerified/Proofs/Search/Node/GcaSteps.lean` (verbatim) -/

/-!
# The level counters across a sweep step

`GcaSw` survives every child step of an off-path sweep (`gcaSw_otherChild`)
and every first-path child step once the first child is done
(`gcaSw_firstChild`); a child of a sweep in `GcaSw` is called in `GcaOk`
(`gcaOk_child`).
-/

namespace Track4Sweep

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec.SearchInf

set_option linter.unusedSimpArgs false

variable {n : Nat}

theorem recover_gcaFirst (inf level : Nat) (st : Search n) :
    (Hex.GraphIso.Nauty.recover inf level st).gcaFirst = st.gcaFirst :=
  (gcaPolicy (Ctx.mk #[]) inf 0).recover level st

theorem gcaSw_recover {inf level : Nat} {st : Search n} (h : st.gcaFirst ≤ level) :
    GcaSw level (Hex.GraphIso.Nauty.recover inf level st) := by
  refine ⟨by rw [recover_gcaFirst]; exact h, recover_canon_le level st, ?_⟩
  rw [recover_noncheap]; split <;> omega

theorem gcaSw_otherChild {ctx : Ctx n} {inf tl fuel level nc tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (h : GcaSw level st)
    (hd : (otherChild ctx inf tl fuel level nc tc tv1 tv cell st).1 = .done) :
    GcaSw level (otherChild ctx inf tl fuel level nc tc tv1 tv cell st).2.2 := by
  have hg : ({ (node false ctx inf tl fuel (level + 1) (nc + 1) (child false level tc tv st)).2 with
      fixedpts := (node false ctx inf tl fuel (level + 1) (nc + 1)
        (child false level tc tv st)).2.fixedpts.erase tv } : Search n).gcaFirst ≤ level := by
    show (node false ctx inf tl fuel (level + 1) (nc + 1) (child false level tc tv st)).2.gcaFirst ≤ level
    rw [node_gca]
    have := gcaF_child false level tc tv st
    unfold gcaF at this; simp only [Prod.mk.injEq] at this
    rw [this.1]; exact h.1
  unfold otherChild at hd ⊢
  generalize node false ctx inf tl fuel (level + 1) (nc + 1) (child false level tc tv st) = r at hg hd ⊢
  obtain ⟨e, s⟩ := r
  cases e with
  | fuel => cases hd
  | done => exact gcaSw_recover hg
  | unwind target short =>
    dsimp only at hd ⊢
    by_cases ht : target < level
    · simp only [ht, ite_true] at hd; cases hd
    · simp only [ht, ite_false]; exact gcaSw_recover hg

theorem gcaSw_firstChild {ctx : Ctx n} {inf tl fuel level nc tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (h : tv ≠ tv1 → GcaSw level st)
    (hd : (firstChild ctx inf tl fuel level nc tc tv1 tv cell st).1 = .done)
    (hskip : (st.orbits[tv]! == tv) = false → tv ≠ tv1) :
    GcaSw level (firstChild ctx inf tl fuel level nc tc tv1 tv cell st).2.2 := by
  unfold firstChild at hd ⊢
  by_cases ho : (st.orbits[tv]! == tv) = true
  · simp only [ho, ite_true] at hd ⊢
    have hg : (if (tv == tv1) = true then afterChildFirst level tv1
        (node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1) (child true level tc tv st)).2 else
        (node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1) (child true level tc tv st)).2).gcaFirst
        ≤ level := by
      by_cases he : (tv == tv1) = true
      · simp only [he, ite_true]; exact Nat.le_refl _
      · have hne : tv ≠ tv1 := by simpa using he
        simp only [he, Bool.false_eq_true, ite_false]
        have hf : (tv == tv1) = false := by simpa using he
        rw [node_gca]
        have := gcaF_child true level tc tv st
        unfold gcaF at this; simp only [Prod.mk.injEq] at this
        rw [this.1]; exact (h hne).1
    generalize node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1) (child true level tc tv st) = r
      at hg hd ⊢
    obtain ⟨e, s⟩ := r
    cases e with
    | fuel => cases hd
    | done => exact gcaSw_recover hg
    | unwind target short =>
      dsimp only at hd ⊢
      by_cases ht : target < level
      · simp only [ht, ite_true] at hd; cases hd
      · simp only [ht, ite_false]; exact gcaSw_recover hg
  · have hf : (st.orbits[tv]! == tv) = false := by simpa using ho
    simp only [ho, Bool.false_eq_true, ite_false]
    exact h (hskip hf)

end Track4Sweep


/-! # Source: `NautyVerified/Proofs/Search/Node/OkOff.lean` (verbatim) -/

/-!
# The off-path sweep keeps `SweepOkOff`

`sweepOkOff_next`: a child step of an off-path sweep (`otherChild`, run with
`inf = nautyInfinity`) that does not end the sweep leaves the pruned cell and
the recovered state in `SweepOkOff`, ready for the next vertex.
-/

namespace Track4Sweep

open Hex.GraphIso Hex.GraphIso.Nauty
open NautyVerified.Spec.SearchInf

set_option linter.unusedSimpArgs false

variable {n k : Nat}

theorem sweepOkOff_next {G : Colored n k} {level numcells tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SweepOkOff G level numcells tc cell (some tv) st) (ctx : Ctx n) (tcLevel fuel : Nat)
    (hdone : (otherChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).1 = .done) :
    SweepOkOff G level numcells tc
      (otherChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.1
      ((otherChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.1.nextElem (some tv))
      (otherChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.2 := by
  obtain ⟨h, hg⟩ := h
  refine ⟨?_, gcaSw_otherChild hg hdone⟩
  obtain ⟨t, st₀, rfl, hlevel, hok, htarget, hcur, hinv, last, hd, ha⟩ := h
  have htv := hcur tv rfl
  have hln := level_le_of_ok hok
  have R := reachPolicy G ctx tcLevel hn0
  have D := depthPolicy ctx (n + 2) tcLevel last
  have F := referencePolicy ctx (n + 2) tcLevel
  have hch := R.child false level numcells tc tv cell st₀ hlevel hok htarget htv
  have hcd := D.child false level tc tv st₀ hd
  have hcf := F.child false level tc tv st₀
  dsimp only [policy, Generic.Policy.child] at hch hcd hcf
  obtain ⟨hokc, hceff⟩ := hch
  -- the child call
  have hpost := Generic.node_sound (infPolicy (G := G) (ctx := ctx) (tcLevel := tcLevel)
    (B := nautyInfinity) hn0 hn) false fuel (level + 1) (numcells + 1) (child false level tc tv st₀)
    ⟨by omega, hokc⟩
  obtain ⟨hdreach, himp⟩ := hpost
  obtain ⟨hoff, -⟩ := himp (child_inv hinv fun h => absurd h (by decide))
  have hac : AgreeTo (last + 1) t (child false level tc tv st₀).firsttc := by
    rw [(ref_fields hcf).1]; exact ha
  obtain ⟨heq, hdd, hfd, hinvd⟩ := hoff rfl last t hcd hac
  rw [← node_eq_generic, ← node_eq_generic] at heq
  rw [← node_eq_generic] at hdreach hdd hfd hinvd
  unfold otherChild at hdone ⊢
  rw [child_tw t false level tc tv st₀ (by omega), heq] at hdone ⊢
  generalize node false ctx (n + 2) tcLevel fuel (level + 1) (numcells + 1)
    (child false level tc tv st₀) = rd at hdreach hdd hfd hinvd hdone ⊢
  obtain ⟨exit, s8⟩ := rd
  dsimp only at hdreach hdd hfd hinvd hdone ⊢
  simp only [Nat.add_sub_cancel] at hdreach
  let s9 : Search n := { s8 with fixedpts := s8.fixedpts.erase tv }
  have e9 : ({ tw (phi (n + 2) nautyInfinity) t s8 with
      fixedpts := (tw (phi (n + 2) nautyInfinity) t s8).fixedpts.erase tv } : Search n) =
      tw (phi (n + 2) nautyInfinity) t s9 := rfl
  have hout : SearchOut G level level st₀ s9 := (R.leave tv s8).out (hceff s8 hdreach)
  have hd9 : Depth last s9 := hdd
  have hi9 : Inv s9 := hinvd
  have ha9 : AgreeTo (last + 1) t s9.firsttc := by
    show AgreeTo (last + 1) t s8.firsttc
    rw [hfd, (ref_fields hcf).1]; exact ha
  -- the continuation, for a pruned cell `cell'`
  have hres : ∀ cell' : VSet n, (∀ v, cell'.mem v = true → cell.mem v = true) →
      SweepOkOff₀ G level numcells tc (if (tv == tv1) = true then longprune cell' s9.fixedpts s9.autos else cell')
        ((if (tv == tv1) = true then longprune cell' s9.fixedpts s9.autos else cell').nextElem (some tv))
        (recover nautyInfinity level (tw (phi (n + 2) nautyInfinity) t s9)) := by
    intro cell' hsub
    have hr := R.recover level numcells st₀ s9 hlevel hok hout
    have hrd := D.recover level s9 hd9
    have hrf := F.recover level s9
    dsimp only [policy, Generic.Policy.recover] at hr hrd hrf
    have hri : Inv (recover (n + 2) level s9) := by
      refine ⟨?_, by rw [(ref_fields hrf).2]; exact hi9.2.1, leafI_recover hi9.2.2 (n + 2) level⟩
      rw [recover_noncheap]; split <;> omega
    have hsub' : ∀ v, (if (tv == tv1) = true then longprune cell' s9.fixedpts s9.autos else cell').mem v = true →
        cell.mem v = true := by
      intro v hv
      split at hv
      · exact hsub v (R.long cell' s9 v hv)
      · exact hsub v hv
    rw [recover_tw t level s9 (by omega) (by omega)]
    refine ⟨t, recover (n + 2) level s9, rfl, hlevel, hr.ok, (htarget.subset hsub').of_out hr.effect,
      fun v hv => VSet.nextElem_mem hv, hri, last, hrd, ?_⟩
    rw [(ref_fields hrf).1]; exact ha9
  cases exit with
  | fuel => cases hdone
  | done =>
    simp only [e9] at hdone ⊢
    exact hres cell fun _ hv => hv
  | unwind target short =>
    by_cases hlt : target < level
    · simp only [hlt, ite_true] at hdone; cases hdone
    · simp only [hlt, ite_false, e9] at hdone ⊢
      have e4 : shortprune cell (tw (phi (n + 2) nautyInfinity) t s9) = shortprune cell s9 := rfl
      cases short with
      | true =>
        simp only [ite_true, e4]
        exact hres (shortprune cell s9) fun v hv => R.short cell s9 v hv
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact hres cell fun _ hv => hv

end Track4Sweep


/-! # Source: `NautyVerified/Proofs/Search/Node/OkFirst.lean` (verbatim) -/

/-!
# `NodeOk` along a first-path node

`SweepOkFirst G level numcells tc tv1 cell cursor st`: the state of a
first-path sweep is the renamed image of an `(n + 2)`-run state meeting the
inf contract's sweep precondition: before the first child (the cursor at
`tv1`) with the identity orbits and the first-path codes so far, after it
(the cursor past `tv1`) with a first leaf found.

`nodeOk_sweepFirst`: a first-path node that is not a leaf starts its sweep in
`SweepOkFirst` at its first target vertex. `sweepOkFirst_child`: each child
call satisfies `NodeOk` (on the first path for the first vertex, off it for
the others). `sweepOkFirst_next`: a child step (`firstChild`) that does not end
the sweep leaves `SweepOkFirst` for the rest.
-/

namespace Track4Sweep

open Hex.GraphIso Hex.GraphIso.Nauty
open NautyVerified.Spec.SearchInf

set_option linter.unusedSimpArgs false

variable {n k : Nat}

/-- The renamed-run part of `SweepOkFirst`. -/
def SweepOkFirst₀ (G : Colored n k) (level numcells tc tv1 : Nat) (cell : VSet n)
    (cursor : Option Nat) (st : Search n) : Prop :=
  ∃ t st₂, st = tw (phi (n + 2) nautyInfinity) t st₂ ∧ 1 ≤ level ∧ SearchOk G level numcells st₂ ∧
    Generic.Target (fun st => st) level tc cell st₂ ∧ (∀ v, cursor = some v → cell.mem v = true) ∧
    Inv st₂ ∧
    ((cursor = some tv1 ∧ OrbId st₂ ∧ AgreeTo level t st₂.firsttc) ∨
      (Generic.Past true tv1 cursor ∧ ∃ last, Depth last st₂ ∧ AgreeTo (last + 1) t st₂.firsttc))

/-- The sweep invariant of a first-path node: the renamed-run part, and the level
counters (`GcaSw`) whenever the cursor is past the first child. -/
def SweepOkFirst (G : Colored n k) (level numcells tc tv1 : Nat) (cell : VSet n)
    (cursor : Option Nat) (st : Search n) : Prop :=
  SweepOkFirst₀ G level numcells tc tv1 cell cursor st ∧
    ∀ v, cursor = some v → v ≠ tv1 → GcaSw level st

/-- The renamed-run part of `nodeOk_sweepFirst`. -/
theorem nodeOk_sweepFirst₀ {G : Colored n k} {level numcells : Nat} {st : Search n}
    (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) (h : NodeOk₀ G true level numcells st)
    (ctx : Ctx n) (tcLevel : Nat) :
    let v := visit ctx level numcells st
    let st₁ := recordFirst level v.2.1 v.2.2
    let ct := chooseTarget true ctx tcLevel level v.1 st₁
    v.1 ≠ n → ∃ tv1, ct.2.1.nextElem none = some tv1 ∧
      SweepOkFirst₀ G level v.1 ct.1.toNat tv1 ct.2.1 (some tv1) (cheapCheck true level ct.2.2.2) := by
  obtain ⟨t, st₀, rfl, hlevel, hok, hinv, hfirst, -⟩ := h
  obtain ⟨horb, ha⟩ := hfirst rfl
  have hln := level_le_of_ok hok
  have hL1 : level < n + 2 := by omega
  have hL2 : level < nautyInfinity := by omega
  have R := reachPolicy G ctx tcLevel hn0
  have hv := R.visit level numcells st₀ hlevel hok
  have hvi : Inv (visit ctx level numcells st₀).2.2 := hinv
  have hvo : OrbId (visit ctx level numcells st₀).2.2 := horb
  have hva : AgreeTo (level - 1) t (visit ctx level numcells st₀).2.2.firsttc := ha
  have hcode := (depthPolicy ctx (n + 2) tcLevel 0).code level numcells st₀
  dsimp only [policy, Generic.Policy.visit] at hv hcode ⊢
  rw [visit_tw t ctx level numcells st₀ hL1 hL2]
  generalize visit ctx level numcells st₀ = r at hv hvi hvo hva hcode ⊢
  obtain ⟨nc, code, s1⟩ := r
  obtain ⟨hok1, -⟩ := hv
  dsimp only at hok1 hvi hvo hva hcode ⊢
  rw [recordFirst_tw]
  have hrl := R.record level code nc s1 hok1
  dsimp only [policy, Generic.Policy.recordFirst] at hrl
  have hri : Inv (recordFirst level code s1) := ⟨hvi.1, by simp [recordFirst, hvi.2.1],
    leafI_record hvi.2.2 hcode⟩
  have hro : OrbId (recordFirst level code s1) := hvo
  have hra : AgreeTo (level - 1) t (recordFirst level code s1).firsttc := hva
  generalize recordFirst level code s1 = s2 at hrl hri hro hra ⊢
  rw [chooseTarget_tw t true ctx tcLevel level nc s2 hL1 hL2 (fun h => absurd h (by decide))]
  have htr := R.target true level nc s2 hlevel hrl.ok
  dsimp only [policy, Generic.Policy.chooseTarget] at htr
  have hcs := chooseFirst_fields ctx tcLevel level nc s2
  have hcell := first_cell_some (ctx := ctx) (tcLevel := tcLevel) hn0 hlevel hrl.ok
  generalize chooseTarget true ctx tcLevel level nc s2 = c at htr hcs hcell ⊢
  obtain ⟨tc, cell, size, s3⟩ := c
  obtain ⟨htl, htarget⟩ := htr
  dsimp only at htl htarget hcs hcell ⊢
  simp only [ite_true]
  intro hnc
  have hi3 : Inv s3 := by rw [hcs]; exact hri
  have ho3 : OrbId s3 := by rw [hcs]; exact hro
  have ha3 : AgreeTo level (t.set! level tc) s3.firsttc := by
    rw [hcs]
    have := hra.set tc
    rwa [Nat.sub_add_cancel hlevel] at this
  obtain ⟨v, hv⟩ := hcell hnc
  rw [cheapCheck_tw (t.set! level tc) true level s3 hL1 hL2]
  have hchr := R.cheap true level nc s3 htl.ok
  dsimp only [policy, Generic.Policy.cheapCheck] at hchr
  have hcheq : ∃ k', cheapCheck true level s3 = { s3 with noncheaplevel := k' } ∧ k' ≤ n + 1 := by
    unfold cheapCheck; split
    · exact ⟨level + 1, rfl, by omega⟩
    · exact ⟨s3.noncheaplevel, rfl, hi3.1⟩
  obtain ⟨k', hk', hk'le⟩ := hcheq
  refine ⟨v, hv, t.set! level tc, cheapCheck true level s3, rfl, hlevel, hchr.ok,
    htarget.of_out hchr.effect, fun w hw => by cases hw; exact VSet.nextElem_mem hv,
    ⟨by rw [hk']; exact hk'le, by rw [hk']; exact hi3.2.1, leafI_cheap hi3.2.2 true level⟩, .inl ⟨rfl, by rw [hk']; exact ho3, by rw [hk']; exact ha3⟩⟩

/-- A first-path node that is not a leaf starts its sweep in `SweepOkFirst`. -/
theorem nodeOk_sweepFirst {G : Colored n k} {level numcells : Nat} {st : Search n}
    (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) (h : NodeOk G true level numcells st)
    (ctx : Ctx n) (tcLevel : Nat) :
    let v := visit ctx level numcells st
    let st₁ := recordFirst level v.2.1 v.2.2
    let ct := chooseTarget true ctx tcLevel level v.1 st₁
    v.1 ≠ n → ∃ tv1, ct.2.1.nextElem none = some tv1 ∧
      SweepOkFirst G level v.1 ct.1.toNat tv1 ct.2.1 (some tv1) (cheapCheck true level ct.2.2.2) :=
  fun hv => by
    obtain ⟨tv1, he, hs⟩ := nodeOk_sweepFirst₀ hn0 hn h.1 ctx tcLevel hv
    exact ⟨tv1, he, hs, fun v hc hne => absurd (Option.some.inj hc).symm hne⟩

/-- The renamed-run part of `sweepOkFirst_child`. -/
theorem sweepOkFirst_child₀ {G : Colored n k} {level numcells tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (hn0 : 0 < n) (h : SweepOkFirst₀ G level numcells tc tv1 cell (some tv) st)
    (ctx : Ctx n) (tcLevel : Nat) :
    NodeOk₀ G (tv == tv1) (level + 1) (numcells + 1) (child true level tc tv st) := by
  obtain ⟨t, st₀, rfl, hlevel, hok, htarget, hcur, hinv, hph⟩ := h
  have hln := level_le_of_ok hok
  have R := reachPolicy G ctx tcLevel hn0
  have F := referencePolicy ctx (n + 2) tcLevel
  have hch := R.child true level numcells tc tv cell st₀ hlevel hok htarget (hcur tv rfl)
  have hcf := F.child true level tc tv st₀
  dsimp only [policy, Generic.Policy.child] at hch hcf
  rw [child_tw t true level tc tv st₀ (by omega)]
  rcases hph with ⟨hc, horb, ha⟩ | ⟨hpast, last, hd, ha⟩
  · have htv : tv = tv1 := Option.some.inj hc
    subst htv
    simp only [beq_self_eq_true]
    refine ⟨t, child true level tc tv st₀, rfl, by omega, hch.1, child_inv hinv (fun _ => VSet.mem_lt (hcur tv rfl)),
      fun _ => ⟨child_orbId horb, ?_⟩, fun h => absurd h (by decide)⟩
    rw [(ref_fields hcf).1, Nat.add_sub_cancel]; exact ha
  · have hlt := hpast rfl tv rfl
    have hne : (tv == tv1) = false := by simp; omega
    rw [hne]
    have D := depthPolicy ctx (n + 2) tcLevel last
    have hcd := D.child true level tc tv st₀ hd
    dsimp only [policy, Generic.Policy.child] at hcd
    refine ⟨t, child true level tc tv st₀, rfl, by omega, hch.1, child_inv hinv (fun _ => VSet.mem_lt (hcur tv rfl)),
      fun h => absurd h (by decide), fun _ => ⟨last, hcd, ?_⟩⟩
    rw [(ref_fields hcf).1]; exact ha

/-- Each child of a first-path sweep is called in `NodeOk`. -/
theorem sweepOkFirst_child {G : Colored n k} {level numcells tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (hn0 : 0 < n) (h : SweepOkFirst G level numcells tc tv1 cell (some tv) st)
    (ctx : Ctx n) (tcLevel : Nat) :
    NodeOk G (tv == tv1) (level + 1) (numcells + 1) (child true level tc tv st) :=
  ⟨sweepOkFirst_child₀ hn0 h.1 ctx tcLevel, fun hf =>
    gcaOk_child (h.2 tv rfl (by simpa using hf)) true tc tv⟩

/-- The renamed-run part of `sweepOkFirst_next`. -/
theorem sweepOkFirst_next₀ {G : Colored n k} {level numcells tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SweepOkFirst₀ G level numcells tc tv1 cell (some tv) st) (ctx : Ctx n) (tcLevel fuel : Nat)
    (hdone : (firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).1 = .done) :
    SweepOkFirst₀ G level numcells tc tv1
      (firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.1
      ((firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.1.nextElem (some tv))
      (firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.2 := by
  obtain ⟨t, st₀, rfl, hlevel, hok, htarget, hcur, hinv, hph⟩ := h
  have htv := hcur tv rfl
  have hln := level_le_of_ok hok
  have R := reachPolicy G ctx tcLevel hn0
  have F := referencePolicy ctx (n + 2) tcLevel
  have hle : tv1 ≤ tv := by
    rcases hph with ⟨hc, -⟩ | ⟨hpast, -⟩
    · exact Nat.le_of_eq (Option.some.inj hc).symm
    · exact Nat.le_of_lt (hpast rfl tv rfl)
  -- the continuation after the child: prune, recover, sweep on
  have hres : ∀ (t' : Array Int) (last : Nat) (s9 : Search n) (cell' : VSet n),
      SearchOut G level level st₀ s9 → Depth last s9 → Inv s9 → AgreeTo (last + 1) t' s9.firsttc →
      (∀ v, cell'.mem v = true → cell.mem v = true) →
      SweepOkFirst₀ G level numcells tc tv1 cell' (cell'.nextElem (some tv))
        (recover nautyInfinity level (tw (phi (n + 2) nautyInfinity) t' s9)) := by
    intro t' last s9 cell' hout hd9 hi9 ha9 hsub
    have D := depthPolicy ctx (n + 2) tcLevel last
    have hr := R.recover level numcells st₀ s9 hlevel hok hout
    have hrd := D.recover level s9 hd9
    have hrf := F.recover level s9
    dsimp only [policy, Generic.Policy.recover] at hr hrd hrf
    have hri : Inv (recover (n + 2) level s9) := by
      refine ⟨?_, by rw [(ref_fields hrf).2]; exact hi9.2.1, leafI_recover hi9.2.2 (n + 2) level⟩
      rw [recover_noncheap]; split <;> omega
    rw [recover_tw t' level s9 (by omega) (by omega)]
    refine ⟨t', recover (n + 2) level s9, rfl, hlevel, hr.ok, (htarget.subset hsub).of_out hr.effect,
      fun v hv => VSet.nextElem_mem hv, hri, .inr ⟨?_, last, hrd, ?_⟩⟩
    · intro _ v hv
      have := (VSet.nextElem_eq_some_iff.mp hv).2.1
      change tv + 1 ≤ v at this
      omega
    · rw [(ref_fields hrf).1]; exact ha9
  unfold firstChild at hdone ⊢
  have eo : (tw (phi (n + 2) nautyInfinity) t st₀).orbits = st₀.orbits := rfl
  by_cases ho : (st₀.orbits[tv]! == tv) = true
  · simp only [eo, ho, ite_true] at hdone ⊢
    have hch := R.child true level numcells tc tv cell st₀ hlevel hok htarget htv
    have hcf := F.child true level tc tv st₀
    dsimp only [policy, Generic.Policy.child] at hch hcf
    obtain ⟨hokc, hceff⟩ := hch
    rw [child_tw t true level tc tv st₀ (by omega)] at hdone ⊢
    have hpost := Generic.node_sound (infPolicy (G := G) (ctx := ctx) (tcLevel := tcLevel)
      (B := nautyInfinity) hn0 hn) (tv == tv1) fuel (level + 1) (numcells + 1)
      (child true level tc tv st₀) ⟨by omega, hokc⟩
    obtain ⟨hdreach, himp⟩ := hpost
    obtain ⟨hoffP, hfirstP⟩ := himp (child_inv hinv fun _ => VSet.mem_lt htv)
    rcases hph with ⟨hc, horb, ha⟩ | ⟨hpast, last, hd, ha⟩
    · -- the first child, on the first path
      have htv1 : tv = tv1 := Option.some.inj hc
      subst htv1
      simp only [beq_self_eq_true, ite_true] at hdone hoffP hfirstP hdreach ⊢
      have hac : AgreeTo (level + 1 - 1) t (child true level tc tv st₀).firsttc := by
        rw [(ref_fields hcf).1, Nat.add_sub_cancel]; exact ha
      obtain ⟨t', heq, hph', hinvd⟩ := hfirstP trivial t (child_orbId horb) hac
      rw [← node_eq_generic, ← node_eq_generic] at heq
      rw [← node_eq_generic] at hph' hinvd hdreach
      rw [heq] at hdone ⊢
      generalize node true ctx (n + 2) tcLevel fuel (level + 1) (numcells + 1)
        (child true level tc tv st₀) = rd at hdreach hph' hinvd hdone ⊢
      obtain ⟨exit, s8⟩ := rd
      dsimp only at hdreach hph' hinvd hdone ⊢
      simp only [Nat.add_sub_cancel] at hdreach
      let s9 : Search n := { afterChildFirst level tv s8 with
        fixedpts := (afterChildFirst level tv s8).fixedpts.erase tv }
      have e9 : ({ afterChildFirst level tv (tw (phi (n + 2) nautyInfinity) t' s8) with
          fixedpts := (afterChildFirst level tv (tw (phi (n + 2) nautyInfinity) t' s8)).fixedpts.erase tv } :
          Search n) = tw (phi (n + 2) nautyInfinity) t' s9 := rfl
      have hout : SearchOut G level level st₀ s9 :=
        (R.leave tv _).out ((R.afterChild level tv s8).out (hceff s8 hdreach))
      cases exit with
      | fuel => cases hdone
      | done =>
        obtain ⟨last, hd8, ha8⟩ := hph'.resolve_left (by intro h; cases h)
        simp only [e9]
        exact hres t' last s9 cell hout hd8 hinvd ha8 fun _ hv => hv
      | unwind target short =>
        obtain ⟨last, hd8, ha8⟩ := hph'.resolve_left (by intro h; cases h)
        by_cases hlt : target < level
        · simp only [hlt, ite_true] at hdone; cases hdone
        · simp only [hlt, ite_false, e9]
          cases short with
          | true =>
            simp only [ite_true]
            exact hres t' last s9 (shortprune cell s9) hout hd8 hinvd ha8 fun v hv => R.short cell s9 v hv
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact hres t' last s9 cell hout hd8 hinvd ha8 fun _ hv => hv
    · -- a later child, off the first path
      have hlt := hpast rfl tv rfl
      have hne : (tv == tv1) = false := by simp; omega
      simp only [hne, Bool.false_eq_true, ite_false] at hdone hoffP hfirstP hdreach ⊢
      have D := depthPolicy ctx (n + 2) tcLevel last
      have hcd := D.child true level tc tv st₀ hd
      dsimp only [policy, Generic.Policy.child] at hcd
      have hac : AgreeTo (last + 1) t (child true level tc tv st₀).firsttc := by
        rw [(ref_fields hcf).1]; exact ha
      obtain ⟨heq, hdd, hfd, hinvd⟩ := hoffP trivial last t hcd hac
      rw [← node_eq_generic, ← node_eq_generic] at heq
      rw [← node_eq_generic] at hdd hfd hinvd hdreach
      rw [heq] at hdone ⊢
      generalize node false ctx (n + 2) tcLevel fuel (level + 1) (numcells + 1)
        (child true level tc tv st₀) = rd at hdreach hdd hfd hinvd hdone ⊢
      obtain ⟨exit, s8⟩ := rd
      dsimp only at hdreach hdd hfd hinvd hdone ⊢
      simp only [Nat.add_sub_cancel] at hdreach
      let s9 : Search n := { s8 with fixedpts := s8.fixedpts.erase tv }
      have e9 : ({ tw (phi (n + 2) nautyInfinity) t s8 with
          fixedpts := (tw (phi (n + 2) nautyInfinity) t s8).fixedpts.erase tv } : Search n) =
          tw (phi (n + 2) nautyInfinity) t s9 := rfl
      have hout : SearchOut G level level st₀ s9 := (R.leave tv s8).out (hceff s8 hdreach)
      have ha9 : AgreeTo (last + 1) t s9.firsttc := by
        show AgreeTo (last + 1) t s8.firsttc
        rw [hfd, (ref_fields hcf).1]; exact ha
      cases exit with
      | fuel => cases hdone
      | done =>
        simp only [e9]
        exact hres t last s9 cell hout hdd hinvd ha9 fun _ hv => hv
      | unwind target short =>
        by_cases hlt' : target < level
        · simp only [hlt', ite_true] at hdone; cases hdone
        · simp only [hlt', ite_false, e9]
          cases short with
          | true =>
            simp only [ite_true]
            exact hres t last s9 (shortprune cell s9) hout hdd hinvd ha9 fun v hv => R.short cell s9 v hv
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact hres t last s9 cell hout hdd hinvd ha9 fun _ hv => hv
  · -- a vertex in an earlier child's orbit: skipped
    simp only [eo, ho, Bool.false_eq_true, ite_false] at hdone ⊢
    rcases hph with ⟨hc, horb, -⟩ | ⟨hpast, last, hd, ha⟩
    · have htv1 : tv = tv1 := Option.some.inj hc
      subst htv1
      exact absurd (by simp [horb tv (VSet.mem_lt htv)]) ho
    · refine ⟨t, st₀, rfl, hlevel, hok, htarget, fun v hv => VSet.nextElem_mem hv, hinv,
        .inr ⟨Generic.Past.next (fun _ => hpast rfl tv rfl), last, hd, ha⟩⟩

/-- A child step of a first-path sweep that does not end it leaves `SweepOkFirst`. -/
theorem sweepOkFirst_next {G : Colored n k} {level numcells tc tv1 tv : Nat} {cell : VSet n}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SweepOkFirst G level numcells tc tv1 cell (some tv) st) (ctx : Ctx n) (tcLevel fuel : Nat)
    (hdone : (firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).1 = .done) :
    SweepOkFirst G level numcells tc tv1
      (firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.1
      ((firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.1.nextElem (some tv))
      (firstChild ctx nautyInfinity tcLevel fuel level numcells tc tv1 tv cell st).2.2 := by
  refine ⟨sweepOkFirst_next₀ hn0 hn h.1 ctx tcLevel fuel hdone, fun _ _ _ => ?_⟩
  refine gcaSw_firstChild (fun hne => h.2 tv rfl hne) hdone fun hf heq => ?_
  obtain ⟨⟨t, st₀, rfl, -, -, -, hcur, -, hph⟩, -⟩ := h
  rcases hph with ⟨-, horb, -⟩ | ⟨hpast, -⟩
  · have h1 := horb tv (VSet.mem_lt (hcur tv rfl))
    have : ((tw (phi (n + 2) nautyInfinity) t st₀).orbits[tv]! == tv) = true := by
      show (st₀.orbits[tv]! == tv) = true
      simp [h1]
    rw [hf] at this; cases this
  · have := hpast rfl tv rfl
    omega

/-- The state of an off-path sweep satisfies `PartOk`. -/
theorem SweepOkOff.part {G : Colored n k} {level numcells tc : Nat} {cell : VSet n}
    {cursor : Option Nat} {st : Search n} (hn : n + 2 < nautyInfinity)
    (h : SweepOkOff G level numcells tc cell cursor st) : PartOk G level numcells st := by
  obtain ⟨⟨t, st₂, rfl, -, hok, -⟩, -⟩ := h
  exact PartOk.of_tw hn hok t

/-- The state of a first-path sweep satisfies `PartOk`. -/
theorem SweepOkFirst.part {G : Colored n k} {level numcells tc tv1 : Nat} {cell : VSet n}
    {cursor : Option Nat} {st : Search n} (hn : n + 2 < nautyInfinity)
    (h : SweepOkFirst G level numcells tc tv1 cell cursor st) : PartOk G level numcells st := by
  obtain ⟨⟨t, st₂, rfl, -, hok, -⟩, -⟩ := h
  exact PartOk.of_tw hn hok t

/-- The target cell of a sweep is a cell of the partition: its members are in
range and it starts at `tc`. -/
theorem SweepOkOff.target {G : Colored n k} {level numcells tc : Nat} {cell : VSet n}
    {cursor : Option Nat} {st : Search n} (h : SweepOkOff G level numcells tc cell cursor st) :
    ∃ st₂, Generic.Target (fun st => st) level tc cell st₂ ∧ st₂.lab = st.lab := by
  obtain ⟨⟨t, st₂, rfl, -, -, htarget, -⟩, -⟩ := h
  exact ⟨st₂, htarget, rfl⟩

theorem SweepOkFirst.target {G : Colored n k} {level numcells tc tv1 : Nat} {cell : VSet n}
    {cursor : Option Nat} {st : Search n} (h : SweepOkFirst G level numcells tc tv1 cell cursor st) :
    ∃ st₂, Generic.Target (fun st => st) level tc cell st₂ ∧ st₂.lab = st.lab := by
  obtain ⟨⟨t, st₂, rfl, -, -, htarget, -⟩, -⟩ := h
  exact ⟨st₂, htarget, rfl⟩

end Track4Sweep
