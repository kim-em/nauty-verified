import Track4.Fn.Search.Othernode.ChooseProc
import Track4.Fn.Search.Emit

/-!
# `othernode0`: the model facts the body composition needs

* `oclassify_int`: an internal classification leaves the state alone and has `numcells ≠ n`;
* `opf_cmp`, `osinv_st2`: `PartFacts` at `ochoose_proc` and `SInv` after the refinement;
* `ogca_ct`: the level counters at the leaf (`GcaOk` through the three steps);
* `ohexNode_eq`, `ohexNode_leaf`, `oemWords_leaf`: `hexNode false` and its words at a leaf;
* `ohexNode_int`, `oemWords_int`: the same off the leaf, through the sweep.
-/

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open Track4.Search.Firstpath (ncvOf)

variable {n : Nat}

theorem oclassify_int {ctx : Hex.GraphIso.Nauty.Ctx n} {level nc : Nat} {st : Search n}
    (h : (Hex.GraphIso.Nauty.classify ctx level nc st).1 = .internal) :
    nc ≠ n ∧ Hex.GraphIso.Nauty.classify ctx level nc st = (.internal, st) :=
  ⟨((Hex.GraphIso.Nauty.classify_internal ctx level nc st).mp h).2,
    Hex.GraphIso.Nauty.classify_internal_state h⟩

theorem opf_cmp {k : Nat} {G : Hex.GraphIso.Colored n k} {level nc : Nat} {st : Search n}
    (hn0 : 0 < n) (hnl : n < 1073741824) (h1 : 1 ≤ level)
    (h : NautyVerified.Spec.SearchInf.NodeOk G false level nc st) (ctx : Hex.GraphIso.Nauty.Ctx n) :
    NautyVerified.Spec.SearchInf.PartFacts n level (ncvOf ctx level nc st) (ocmpOf ctx level nc st) := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hp := NautyVerified.Spec.SearchInf.PartOk.visit hn0 hn h1
    (NautyVerified.Spec.SearchInf.PartOk.of_nodeOk hn h) ctx
  exact (hp.compareCodes _).facts hn0 hn

theorem osinv_st2 {k : Nat} {G : Hex.GraphIso.Colored n k} {level nc : Nat} {st : Search n}
    (hn0 : 0 < n) (hnl : n < 1073741824) (h1 : 1 ≤ level) (hs : SInv st)
    (h : NautyVerified.Spec.SearchInf.NodeOk G false level nc st) (ctx : Hex.GraphIso.Nauty.Ctx n) :
    SInv (Track4.Search.Firstpath.st2 ctx level nc st) := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hp := NautyVerified.Spec.SearchInf.PartOk.visit hn0 hn h1
    (NautyVerified.Spec.SearchInf.PartOk.of_nodeOk hn h) ctx
  have hp' : NautyVerified.Spec.SearchInf.PartOk G level (ncvOf ctx level nc st)
      (Track4.Search.Firstpath.st2 ctx level nc st) :=
    hp.frame rfl rfl (.inl rfl)
  exact SInv.of (hp'.facts hn0 hn)
    (hs.rest.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- The level counters of the state `processnode` sees, from `GcaOk` at the node. -/
theorem ogca_ct {level : Nat} {st : Search n} (ctx : Hex.GraphIso.Nauty.Ctx n) (nc : Nat)
    (h : NautyVerified.Spec.SearchInf.GcaOk level st) :
    (octOf ctx level nc st).2.2.2.gcaFirst < level ∧ (octOf ctx level nc st).2.2.2.gcaCanon < level ∧
      (octOf ctx level nc st).2.2.2.noncheaplevel ≤ level := by
  have hf : NautyVerified.Spec.SearchInf.gcaF (octOf ctx level nc st).2.2.2 =
      NautyVerified.Spec.SearchInf.gcaF st := by
    show NautyVerified.Spec.SearchInf.gcaF (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level
      (Hex.GraphIso.Nauty.visit ctx level nc st).1
      (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
        (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)).2.2.2 = _
    rw [NautyVerified.Spec.SearchInf.gcaF_target, NautyVerified.Spec.SearchInf.gcaF_compare,
      NautyVerified.Spec.SearchInf.gcaF_visit]
  unfold NautyVerified.Spec.SearchInf.gcaF at hf
  simp only [Prod.mk.injEq] at hf
  obtain ⟨e1, e2, e3⟩ := hf
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e3]; exact h3⟩

theorem oleafExit_int (level : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.leafExit .internal level st = (.done, st) := rfl

/-- `hexNode false` with the fuel `node_false_succ` needs. -/
theorem ohexNode_eq (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n)
    (hl : level ≤ n) :
    hexNode false ctx level nc st =
      Hex.GraphIso.Nauty.node false ctx nautyInf 100 (nodeFuel n (level + 1) + 1) level nc st := by
  simp only [hexNode]
  congr 1
  simp only [nodeFuel]; omega

section leaf
variable (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n)

/-- The classification of the node. -/
abbrev oclOf : Hex.GraphIso.Nauty.Leaf × Search n :=
  Hex.GraphIso.Nauty.classify ctx level (ncvOf ctx level nc st) (octOf ctx level nc st).2.2.2

theorem ohexNode_leaf (hl : level ≤ n) (hc : (oclOf ctx level nc st).1 ≠ .internal) :
    hexNode false ctx level nc st =
      Hex.GraphIso.Nauty.leafExit (oclOf ctx level nc st).1 level (oclOf ctx level nc st).2 := by
  rw [ohexNode_eq ctx level nc st hl, Track4Sweep.node_false_succ]
  have hnd : (Hex.GraphIso.Nauty.leafExit (oclOf ctx level nc st).1 level
      (oclOf ctx level nc st).2).1 ≠ .done := fun h => hc ((Hex.GraphIso.Nauty.leafExit_done _ _ _).1 h)
  generalize hp : Hex.GraphIso.Nauty.leafExit (oclOf ctx level nc st).1 level
      (oclOf ctx level nc st).2 = p at hnd
  have e0 : Hex.GraphIso.Nauty.leafExit (Hex.GraphIso.Nauty.classify ctx level
      (Hex.GraphIso.Nauty.visit ctx level nc st).1
      (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)).2.2.2).1 level
      (Hex.GraphIso.Nauty.classify ctx level (Hex.GraphIso.Nauty.visit ctx level nc st).1
      (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)).2.2.2).2 = p := hp
  simp only [e0]
  try (obtain ⟨e, s⟩ := p
       cases e with
       | done => exact absurd rfl hnd
       | unwind => rfl
       | fuel => rfl)

theorem oclOf_emitted : (oclOf ctx level nc st).2.emitted = st.emitted := by
  have e1 := Track4Emit.emitted_of_log (Track4Emit.classify_log ctx level (ncvOf ctx level nc st)
    (octOf ctx level nc st).2.2.2)
  have e2 := Track4Emit.emitted_of_log (Track4Emit.target_log false ctx 100 level
    (ncvOf ctx level nc st) (ocmpOf ctx level nc st))
  have e3 := Track4Emit.emitted_of_log (Hex.GraphIso.Nauty.Emission.compare_log level
    (ocodeOf ctx level nc st) (Track4.Search.Firstpath.st2 ctx level nc st))
  rw [e1]
  show (octOf ctx level nc st).2.2.2.emitted = _
  rw [e2]
  show (ocmpOf ctx level nc st).emitted = _
  rw [e3]

theorem oemWords_leaf (hl : level ≤ n) (hc : (oclOf ctx level nc st).1 ≠ .internal) :
    emWords ctx false level nc st =
      gensWords (added (oclOf ctx level nc st).2
        (Hex.GraphIso.Nauty.leafExit (oclOf ctx level nc st).1 level (oclOf ctx level nc st).2).2) n := by
  rw [emWords, ohexNode_leaf ctx level nc st hl hc]
  exact congrArg (gensWords · n) (Track4Emit.added_congr (oclOf_emitted ctx level nc st).symm rfl)

/-- The node's sweep, off the leaf, from its first vertex `tv1`. -/
abbrev onodeSw (tv1 : Nat) : Hex.GraphIso.Nauty.Exit × Nat × Search n :=
  Hex.GraphIso.Nauty.sweep false ctx nautyInf 100 (nodeFuel n (level + 1)) (n + 1) level
    (ncvOf ctx level nc st) (octOf ctx level nc st).1.toNat tv1 (some tv1) (octOf ctx level nc st).2.1 0
    (Hex.GraphIso.Nauty.cheapCheck false level (octOf ctx level nc st).2.2.2)

theorem ohexNode_int (hl : level ≤ n) (hc : (oclOf ctx level nc st).1 = .internal) (tv1 : Nat)
    (hne : (octOf ctx level nc st).2.1.nextElem none = some tv1) :
    hexNode false ctx level nc st =
      match (onodeSw ctx level nc st tv1).1 with
      | .done => (.unwind (level - 1) false, (onodeSw ctx level nc st tv1).2.2)
      | _ => ((onodeSw ctx level nc st tv1).1, (onodeSw ctx level nc st tv1).2.2) := by
  rw [ohexNode_eq ctx level nc st hl, Track4Sweep.node_false_succ]
  have e := (oclassify_int hc).2
  have e1 : Hex.GraphIso.Nauty.classify ctx level (Hex.GraphIso.Nauty.visit ctx level nc st).1
      (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)).2.2.2 =
      (.internal, (octOf ctx level nc st).2.2.2) := e
  simp only [e1, oleafExit_int]
  have e2 : (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)) = octOf ctx level nc st := rfl
  simp only [e2, hne, Option.getD_some]
  rfl

theorem ohexNode_none (hl : level ≤ n) (hc : (oclOf ctx level nc st).1 = .internal)
    (hne : (octOf ctx level nc st).2.1.nextElem none = none) :
    hexNode false ctx level nc st =
      (.unwind (level - 1) false, Hex.GraphIso.Nauty.cheapCheck false level (octOf ctx level nc st).2.2.2) := by
  rw [ohexNode_eq ctx level nc st hl, Track4Sweep.node_false_succ]
  have e1 : Hex.GraphIso.Nauty.classify ctx level (Hex.GraphIso.Nauty.visit ctx level nc st).1
      (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)).2.2.2 =
      (.internal, (octOf ctx level nc st).2.2.2) := (oclassify_int hc).2
  simp only [e1, oleafExit_int]
  have e2 : (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)) = octOf ctx level nc st := rfl
  simp only [e2, hne, Track4Sweep.sweep_false_none, Hex.GraphIso.Nauty.afterSweep]
  try simp
  try rfl

theorem oemWords_int (h1 : 1 ≤ level) (hl : level ≤ n) (hc : (oclOf ctx level nc st).1 = .internal) :
    emWords ctx false level nc st =
      Track4Emit.sweepEm (emWords ctx) ctx level (ncvOf ctx level nc st) (octOf ctx level nc st).1.toNat
        (((octOf ctx level nc st).2.1.nextElem none).getD 0) (n + 1)
        ((octOf ctx level nc st).2.1.nextElem none) (octOf ctx level nc st).2.1
        (Hex.GraphIso.Nauty.cheapCheck false level (octOf ctx level nc st).2.2.2) := by
  rw [Track4Emit.emLawOff ctx level nc st h1 hl]
  have e1 : Hex.GraphIso.Nauty.classify ctx level (Hex.GraphIso.Nauty.visit ctx level nc st).1
      (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)).2.2.2 =
      (.internal, (octOf ctx level nc st).2.2.2) := (oclassify_int hc).2
  simp only [Track4Emit.procWords, Track4Emit.procExit, e1, oleafExit_int]
  have e2 : (Hex.GraphIso.Nauty.chooseTarget false ctx 100 level (Hex.GraphIso.Nauty.visit ctx level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level (Hex.GraphIso.Nauty.visit ctx level nc st).2.1
          (Hex.GraphIso.Nauty.visit ctx level nc st).2.2)) = octOf ctx level nc st := rfl
  simp only [e2]
  try simp
  try rfl

end leaf

end Track4.Search.Othernode
