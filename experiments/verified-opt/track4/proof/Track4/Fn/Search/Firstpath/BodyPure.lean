import Track4.Fn.Search.Firstpath.Loop

/-!
# `firstpathnode0`: the model facts the body composition needs

* `firstChild_unwind_lt`, `sweep_unwind_lt`: the sweep's unwind targets are below `level`;
* `sweep_index_le`: the sweep's orbit index grows by at most its fuel;
* `ctOf_tc_nonneg`: off the leaf, the target cell's index is `≥ 0`;
* `sinv_st2`, `pf_st3`: `SInv` after the refinement and `PartFacts` at `choose_proc`;
* `hexNode_true_eq`: `hexNode true` as `node_true_succ` unfolds it.
-/

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Search
open Hex.GraphIso.Nauty (Search VSet)

theorem firstChild_unwind_lt {n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n}
    {inf tl fuel level nc tc tv1 tv : Nat} {cl : VSet n} {st : Search n} {tg : Nat} {sh : Bool}
    (h : (Track4Sweep.firstChild ctx inf tl fuel level nc tc tv1 tv cl st).1 = .unwind tg sh) :
    tg < level := by
  unfold Track4Sweep.firstChild at h
  by_cases ho : (st.orbits[tv]! == tv) = true
  · rw [_root_.if_pos ho] at h
    dsimp only at h
    generalize Hex.GraphIso.Nauty.node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1)
      (Hex.GraphIso.Nauty.child true level tc tv st) = r at h
    obtain ⟨e, s⟩ := r
    cases e with
    | fuel => simp at h
    | done => simp at h
    | unwind t s' =>
      by_cases ht : t < level
      · simp [ht] at h; omega
      · simp [ht] at h
  · rw [if_neg ho] at h; simp at h

theorem sweep_unwind_lt {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (inf tl fuel level nc tc tv1 : Nat) :
    ∀ (c : Nat) (cur : Option Nat) (cl : VSet n) (idx : Nat) (st : Search n) (tg : Nat) (sh : Bool),
    (Hex.GraphIso.Nauty.sweep true ctx inf tl fuel c level nc tc tv1 cur cl idx st).1 = .unwind tg sh →
    tg < level := by
  intro c
  induction c with
  | zero =>
    intro cur cl idx st tg sh h
    cases cur with
    | none => rw [Track4Sweep.sweep_true_none] at h; simp at h
    | some tv => rw [Hex.GraphIso.Nauty.sweep] at h; simp at h
  | succ c ih =>
    intro cur cl idx st tg sh h
    cases cur with
    | none => rw [Track4Sweep.sweep_true_none] at h; simp at h
    | some tv =>
      rw [Track4Sweep.sweep_true_some] at h
      generalize hf : Track4Sweep.firstChild ctx inf tl fuel level nc tc tv1 tv cl st = f at h
      obtain ⟨e, cl', st'⟩ := f
      cases e with
      | done => exact ih _ _ _ _ _ _ h
      | unwind t s =>
        simp only at h
        have := congrArg Prod.fst hf
        rw [h] at this
        exact firstChild_unwind_lt this
      | fuel => simp at h

theorem sweep_index_le {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (inf tl fuel level nc tc tv1 : Nat) :
    ∀ (c : Nat) (cur : Option Nat) (cl : VSet n) (idx : Nat) (st : Search n),
    (Hex.GraphIso.Nauty.sweep true ctx inf tl fuel c level nc tc tv1 cur cl idx st).2.1 ≤ idx + c := by
  intro c
  induction c with
  | zero =>
    intro cur cl idx st
    cases cur with
    | none => rw [Track4Sweep.sweep_true_none]; simp
    | some tv => rw [Hex.GraphIso.Nauty.sweep]; simp
  | succ c ih =>
    intro cur cl idx st
    cases cur with
    | none => rw [Track4Sweep.sweep_true_none]; simp
    | some tv =>
      rw [Track4Sweep.sweep_true_some]
      generalize Track4Sweep.firstChild ctx inf tl fuel level nc tc tv1 tv cl st = f
      obtain ⟨e, cl', st'⟩ := f
      cases e with
      | done =>
        refine Nat.le_trans (ih _ _ _ _) ?_
        split <;> omega
      | unwind t s => simp only; omega
      | fuel => simp only; omega

theorem ctOf_tc_nonneg {n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n} {level nc : Nat} {st : Search n}
    (h : ncvOf ctx level nc st ≠ n) : 0 ≤ (ctOf ctx level nc st).1 := by
  simp only [ctOf, Hex.GraphIso.Nauty.chooseTarget, Id.run]
  simp [h, pure]


theorem pf_st3 {n k : Nat} {G : Hex.GraphIso.Colored n k} {level nc : Nat} {st : Search n}
    (hn0 : 0 < n) (hnl : n < 1073741824) (h1 : 1 ≤ level)
    (h : NautyVerified.Spec.SearchInf.NodeOk G true level nc st) (ctx : Hex.GraphIso.Nauty.Ctx n) :
    NautyVerified.Spec.SearchInf.PartFacts n level (ncvOf ctx level nc st) (st3 ctx level nc st) := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hp := NautyVerified.Spec.SearchInf.PartOk.visit hn0 hn h1
    (NautyVerified.Spec.SearchInf.PartOk.of_nodeOk hn h) ctx
  have hp' : NautyVerified.Spec.SearchInf.PartOk G level (ncvOf ctx level nc st) (st3 ctx level nc st) :=
    hp.frame rfl rfl (.inl rfl)
  exact hp'.facts hn0 hn

theorem sinv_st2 {n k : Nat} {G : Hex.GraphIso.Colored n k} {level nc : Nat} {st : Search n}
    (hn0 : 0 < n) (hnl : n < 1073741824) (h1 : 1 ≤ level) (hs : SInv st)
    (h : NautyVerified.Spec.SearchInf.NodeOk G true level nc st) (ctx : Hex.GraphIso.Nauty.Ctx n) :
    SInv (st2 ctx level nc st) := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hp := NautyVerified.Spec.SearchInf.PartOk.visit hn0 hn h1
    (NautyVerified.Spec.SearchInf.PartOk.of_nodeOk hn h) ctx
  have hp' : NautyVerified.Spec.SearchInf.PartOk G level (ncvOf ctx level nc st) (st2 ctx level nc st) :=
    hp.frame rfl rfl (.inl rfl)
  exact SInv.of (hp'.facts hn0 hn)
    (hs.rest.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- `hexNode true` with the fuel `node_true_succ` needs. -/
theorem hexNode_true_eq {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n)
    (hl : level ≤ n) :
    hexNode true ctx level nc st =
      Hex.GraphIso.Nauty.node true ctx nautyInf 100 (nodeFuel n (level + 1) + 1) level nc st := by
  simp only [hexNode]
  congr 1
  simp only [nodeFuel]; omega


section int
variable {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n) (tv1 : Nat)

/-- The node's sweep, off the leaf. -/
abbrev nodeSw : Hex.GraphIso.Nauty.Exit × Nat × Search n :=
  swR ctx level (ncvOf ctx level nc st) (ctOf ctx level nc st).1.toNat tv1 (n + 1) (some tv1)
    (ctOf ctx level nc st).2.1 0 (st6 ctx level nc st)

theorem hexNode_int (hl : level ≤ n) (hnc : ncvOf ctx level nc st ≠ n)
    (hne : (ctOf ctx level nc st).2.1.nextElem none = some tv1) :
    hexNode true ctx level nc st =
      match (nodeSw ctx level nc st tv1).1 with
      | .done => (.unwind (level - 1) false, Hex.GraphIso.Nauty.afterSweep true level
          (ctOf ctx level nc st).2.2.1 (nodeSw ctx level nc st tv1).2.1 (nodeSw ctx level nc st tv1).2.2)
      | _ => ((nodeSw ctx level nc st tv1).1, (nodeSw ctx level nc st tv1).2.2) := by
  rw [hexNode_true_eq ctx level nc st hl, Track4Sweep.node_true_succ]
  have e1 : (Hex.GraphIso.Nauty.visit ctx level nc st).1 = ncvOf ctx level nc st := rfl
  simp only [e1, hnc, if_false]
  have e2 : (Hex.GraphIso.Nauty.chooseTarget true ctx 100 level (ncvOf ctx level nc st)
      (Hex.GraphIso.Nauty.recordFirst level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
        (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)) = ctOf ctx level nc st := rfl
  simp only [e2, hne, Option.getD_some]
  rfl

theorem emWords_int (h1 : 1 ≤ level) (hl : level ≤ n) (hnc : ncvOf ctx level nc st ≠ n)
    (hne : (ctOf ctx level nc st).2.1.nextElem none = some tv1) :
    emWords ctx true level nc st =
      swE ctx level (ncvOf ctx level nc st) (ctOf ctx level nc st).1.toNat tv1 (n + 1) (some tv1)
        (ctOf ctx level nc st).2.1 (st6 ctx level nc st) := by
  rw [Track4Emit.emLawFirst ctx level nc st h1 hl]
  have e1 : (Hex.GraphIso.Nauty.visit ctx level nc st).1 = ncvOf ctx level nc st := rfl
  simp only [e1, hnc, if_false]
  have e2 : (Hex.GraphIso.Nauty.chooseTarget true ctx 100 level (ncvOf ctx level nc st)
      (Hex.GraphIso.Nauty.recordFirst level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
        (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)) = ctOf ctx level nc st := rfl
  simp only [e2, hne, Option.getD_some]

theorem ctOf_size_le (h1 : 1 ≤ level)
    (hpf : NautyVerified.Spec.SearchInf.PartFacts n level (ncvOf ctx level nc st) (st3 ctx level nc st))
    (hnc : ncvOf ctx level nc st ≠ n) : (ctOf ctx level nc st).2.2.1 ≤ n := by
  have hlt : ncvOf ctx level nc st < n := by have := hpf.numcellsLe; omega
  have hb := (mtc_bounds (ctx := ctx) hpf h1 hlt).2.1
  simp only [ctOf, Hex.GraphIso.Nauty.chooseTarget, Id.run]
  simp [hnc, pure, hb]

end int

end Track4.Search.Firstpath
