import Track4.Sp.Fn.Search.Othernode.ChooseProc
import Track4.Sp.Fn.Search.Emit
import Track4.Sp.Fn.Search.EmitOff
import Track4.Sp.Fn.Search.SweepOff
import Track4.Sp.Fn.Search.Bridge2
import HexGraphIso.Nauty.Policy.Generic.ExitBound

/-!
# `othernode0`: the model facts the body composition needs (sparse; hand rewrite)

The segments up to `ochoose_proc` track `Hx`'s states (`ncvOf`, `ocmpOf`, `octOf`); the body
switches to the policy's (`ovP`, `octP`, `oclP`: what `hexNode false` = `Generic.node false` at
`Sparse.policy` computes) right after the target choice, with `other_bridge` (numbers equal,
states `Same`).

* `opf_cmp`, `osinv_st2`: `PartFacts` at `ochoose_proc` and `SInv` after the refinement;
* `other_bridge`: `Hx`'s cell count and target choice against the policy's;
* `oproc_leafI`, `ogca_ct`: what `processnode` may rely on, at the policy's chosen state;
* `oclassify_internal`, `onode_hDone`, `octP_tc_nonneg`: an internal classification;
* `onodeOk_unwind_lt`: the node unwinds strictly above itself;
* `ohexNode_eq`, `ohexNode_leaf`, `oemWords_leaf`: `hexNode false` and its words at a leaf;
* `ohexNode_int`, `ohexNode_none`, `oemWords_int`: the same off the leaf, through the sweep.
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Search.Firstpath (ncvOf)

variable {n : Nat}

/-! ## The policy's node steps -/

/-- The policy's visit. -/
abbrev ovP (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) : Nat × Nat × Search n :=
  Hex.GraphIso.Nauty.Sparse.visit (.ofGraph ctx) level nc st

/-- The policy's code comparison. -/
abbrev ocmpP (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) : Search n :=
  Hex.GraphIso.Nauty.compareCodes level (ovP ctx level nc st).2.1 (ovP ctx level nc st).2.2

/-- The policy's target choice. -/
abbrev octP (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Int × VSet n × Nat × Search n :=
  Hex.GraphIso.Nauty.Sparse.chooseTarget false (.ofGraph ctx) 100 level (ovP ctx level nc st).1
    (ocmpP ctx level nc st)

/-- The policy's classification. -/
abbrev oclP (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.Leaf × Search n :=
  Hex.GraphIso.Nauty.Sparse.classify (.ofGraph ctx) level (ovP ctx level nc st).1
    (octP ctx level nc st).2.2.2

theorem ocompareCodes_lab_ptn (level code : Nat) (s : Search n) :
    (Hex.GraphIso.Nauty.compareCodes level code s).lab = s.lab ∧
      (Hex.GraphIso.Nauty.compareCodes level code s).ptn = s.ptn := by
  unfold Hex.GraphIso.Nauty.compareCodes
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Hex.GraphIso.Nauty.SearchState.lab,
    apply_ite Hex.GraphIso.Nauty.SearchState.ptn, ite_self]
  exact ⟨trivial, trivial⟩

/-- `PartFacts` at `ochoose_proc` (`Hx`'s cell count; from the policy's `sparse_visit_part`). -/
theorem opf_cmp {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat} {st : Search n}
    (hn0 : 0 < n) (hnl : n < 1073741824) (h : sparseNodeOk G false level nc st) :
    Track4.Sp.NautyState.PartFacts n level (ncvOf G.graph level nc st) (ocmpOf G.graph level nc st) := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hvo := sp_visitOk hn0 hn h
  obtain ⟨e1, e2⟩ := visitSt_lab_ptn (G := G.graph) (nc := nc) h.2.2 hvo
  have hp := (sparse_visit_part hn0 hn h.1.1).congr e1 e2
  have e3 : ncvOf G.graph level nc st = (Hex.GraphIso.Nauty.Sparse.visit (.ofGraph G.graph) level nc st).1 :=
    (visit_numcells (G := G.graph) (numcells := nc) h.2.2 hvo).symm
  rw [e3]
  obtain ⟨f1, f2⟩ := ocompareCodes_lab_ptn level (ocodeOf G.graph level nc st)
    (Track4.Sp.Search.Firstpath.st2 G.graph level nc st)
  exact hp.congr f1 f2

/-- `SInv` after the refinement. -/
theorem osinv_st2 {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat} {st : Search n}
    (hn0 : 0 < n) (hnl : n < 1073741824) (hs : SInv st) (h : sparseNodeOk G false level nc st) :
    SInv (Track4.Sp.Search.Firstpath.st2 G.graph level nc st) := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hp := (SInv.visitSt hn0 hn hs h).2
  exact SInv.of (hp.congr rfl rfl)
    (hs.rest.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- **`Hx`'s off-path node against the policy's**: the cell count, target, cell and size are
the policy's and the chosen states are `Same`. -/
theorem other_bridge {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hnl : n < 1073741824) (h : sparseNodeOk G false level nc st) :
    ncvOf G.graph level nc st = (ovP G.graph level nc st).1 ∧
      (octOf G.graph level nc st).1 = (octP G.graph level nc st).1 ∧
      (octOf G.graph level nc st).2.1 = (octP G.graph level nc st).2.1 ∧
      (octOf G.graph level nc st).2.2.1 = (octP G.graph level nc st).2.2.1 ∧
      Same (octOf G.graph level nc st).2.2.2 (octP G.graph level nc st).2.2.2 := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hb := h.2.2
  have hvo := sp_visitOk hn0 hn h
  have e1 : (Track4.Sp.Hx.visit G.graph level nc st).1 = (ovP G.graph level nc st).1 :=
    (visit_numcells (G := G.graph) (numcells := nc) hb hvo).symm
  have e2 : (Track4.Sp.Hx.visit G.graph level nc st).2.1 = (ovP G.graph level nc st).2.1 :=
    (visit_code (G := G.graph) (numcells := nc) hb hvo).symm
  have hs : Same (Hex.GraphIso.Nauty.compareCodes level (Track4.Sp.Hx.visit G.graph level nc st).2.1
      (Track4.Sp.Hx.visit G.graph level nc st).2.2) (ocmpP G.graph level nc st) := by
    rw [e2]; exact (visit_same (G := G.graph) (numcells := nc) hb hvo).compareCodes level _
  have hto := sp_targetOk_compare hn0 hn h.1.1
  obtain ⟨a1, a2, a3, a4⟩ := hxTarget_congr false G.graph 100 level
    (Track4.Sp.Hx.visit G.graph level nc st).1 hs
  obtain ⟨b1, b2, b3⟩ := target_eq false (G := G.graph) 100 hto
  have b4 := target_same false (G := G.graph) 100 hto
  refine ⟨e1, ?_, ?_, ?_, ?_⟩
  · show (Track4.Sp.Hx.chooseTarget false G.graph 100 level (Track4.Sp.Hx.visit G.graph level nc st).1
      (Hex.GraphIso.Nauty.compareCodes level (Track4.Sp.Hx.visit G.graph level nc st).2.1
        (Track4.Sp.Hx.visit G.graph level nc st).2.2)).1 = _
    rw [a1, e1, ← b1]
  · show (Track4.Sp.Hx.chooseTarget false G.graph 100 level (Track4.Sp.Hx.visit G.graph level nc st).1
      (Hex.GraphIso.Nauty.compareCodes level (Track4.Sp.Hx.visit G.graph level nc st).2.1
        (Track4.Sp.Hx.visit G.graph level nc st).2.2)).2.1 = _
    rw [a2, e1, ← b2]
  · show (Track4.Sp.Hx.chooseTarget false G.graph 100 level (Track4.Sp.Hx.visit G.graph level nc st).1
      (Hex.GraphIso.Nauty.compareCodes level (Track4.Sp.Hx.visit G.graph level nc st).2.1
        (Track4.Sp.Hx.visit G.graph level nc st).2.2)).2.2.1 = _
    rw [a3, e1, ← b3]
  · refine a4.trans ?_
    rw [e1]; exact b4

/-! ## What `processnode` may rely on (dense `NodeProc.lean`, at the policy) -/

set_option mvcgen.warning false in
private theorem osp_leafF_target (first : Bool) (g : Hex.GraphIso.Nauty.Sparse.Graph n)
    (tcLevel level numcells : Nat) (st : Search n) :
    NautyVerified.Spec.SearchInf.leafF
        (Hex.GraphIso.Nauty.Sparse.chooseTarget first g tcLevel level numcells st).2.2.2 =
      NautyVerified.Spec.SearchInf.leafF st := by
  unfold Hex.GraphIso.Nauty.Sparse.chooseTarget
  apply Std.Do.Id.of_wp_run_eq rfl (fun out : Int × VSet n × Nat × Search n =>
    NautyVerified.Spec.SearchInf.leafF out.2.2.2 = NautyVerified.Spec.SearchInf.leafF st)
  mvcgen
  all_goals simp_all +zetaDelta [NautyVerified.Spec.SearchInf.leafF]

/-- The state an off-path node passes to `processnode` satisfies `LeafI` with the first-leaf
sentinel present (dense `proc_leafI`). -/
theorem oproc_leafI {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (h : sparseNodeOk G false level nc st) :
    NautyVerified.Spec.SearchInf.LeafI (octP G.graph level nc st).2.2.2 ∧
      NautyVerified.Spec.SearchInf.Sent (octP G.graph level nc st).2.2.2 := by
  obtain ⟨⟨⟨t, st₂, rfl, -, -, hinv, -, hoff⟩, -⟩, -⟩ := h
  obtain ⟨last, hd, -⟩ := hoff rfl
  have hl : NautyVerified.Spec.SearchInf.LeafI
      (NautyVerified.Spec.SearchInf.twG (NautyVerified.Spec.SearchInf.phi (n + 2)
        NautyVerified.Spec.SearchInf.nautyInfinity) t st₂) :=
    hinv.2.2.congr rfl rfl rfl rfl rfl rfl
  have hs : NautyVerified.Spec.SearchInf.Sent
      (NautyVerified.Spec.SearchInf.twG (NautyVerified.Spec.SearchInf.phi (n + 2)
        NautyVerified.Spec.SearchInf.nautyInfinity) t st₂) := ⟨last + 1, hd.2⟩
  refine ⟨NautyVerified.Spec.SearchInf.sparse_leafI_target
    (NautyVerified.Spec.SearchInf.leafI_compare
      (NautyVerified.Spec.SearchInf.sparse_leafI_visit hl _ level nc) _ _) false _ 100 level _, ?_⟩
  have e := osp_leafF_target false (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G.graph) 100 level
    (ovP G.graph level nc (NautyVerified.Spec.SearchInf.twG (NautyVerified.Spec.SearchInf.phi (n + 2)
        NautyVerified.Spec.SearchInf.nautyInfinity) t st₂)).1
    (ocmpP G.graph level nc (NautyVerified.Spec.SearchInf.twG (NautyVerified.Spec.SearchInf.phi (n + 2)
        NautyVerified.Spec.SearchInf.nautyInfinity) t st₂))
  unfold NautyVerified.Spec.SearchInf.leafF at e
  simp only [Prod.mk.injEq] at e
  apply hs.congr
  rw [e.2.2.1]
  exact NautyVerified.Spec.SearchInf.compare_firstcode _ _ _

/-- The level counters of the state `processnode` sees, from `GcaOk` at the node. -/
theorem ogca_ct {level : Nat} {st : Search n} (ctx : Hex.SparseGraph n) (nc : Nat)
    (h : NautyVerified.Spec.SearchInf.GcaOk level st) :
    (octP ctx level nc st).2.2.2.gcaFirst < level ∧ (octP ctx level nc st).2.2.2.gcaCanon < level ∧
      (octP ctx level nc st).2.2.2.noncheaplevel ≤ level := by
  have hf : NautyVerified.Spec.SearchInf.gcaF (octP ctx level nc st).2.2.2 =
      NautyVerified.Spec.SearchInf.gcaF st := by
    rw [NautyVerified.Spec.SearchInf.sparse_gcaF_target, NautyVerified.Spec.SearchInf.gcaF_compare]
    rfl
  unfold NautyVerified.Spec.SearchInf.gcaF at hf
  simp only [Prod.mk.injEq] at hf
  obtain ⟨e1, e2, e3⟩ := hf
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e3]; exact h3⟩

/-! ## The internal classification -/

theorem oclassify_internal (g : Hex.GraphIso.Nauty.Sparse.Graph n) (level numcells : Nat)
    (st : Search n) :
    (Hex.GraphIso.Nauty.Sparse.classify g level numcells st).1 = .internal ↔
      ¬ (st.eqlevFirst ≠ level ∧ st.compCanon < 0) ∧ numcells ≠ n := by
  unfold Hex.GraphIso.Nauty.Sparse.classify
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.fst]
  repeat' split
  all_goals simp_all only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    true_and, reduceCtorEq, not_false_eq_true]
  all_goals simp_all

theorem oclassify_int {g : Hex.GraphIso.Nauty.Sparse.Graph n} {level nc : Nat} {st : Search n}
    (h : (Hex.GraphIso.Nauty.Sparse.classify g level nc st).1 = .internal) :
    nc ≠ n ∧ Hex.GraphIso.Nauty.Sparse.classify g level nc st = (.internal, st) :=
  ⟨((oclassify_internal g level nc st).mp h).2, Hex.GraphIso.Nauty.Sparse.classify_internal_state h⟩

/-- `chooseTarget false` changes nothing when it does not choose. -/
theorem osp_chooseTarget_false_skip (g : Hex.GraphIso.Nauty.Sparse.Graph n) (tl level nc : Nat)
    (st : Search n) (h : ¬ (nc < n ∧ (st.eqlevFirst = level ∨ 0 ≤ st.compCanon))) :
    (Hex.GraphIso.Nauty.Sparse.chooseTarget false g tl level nc st).2.2.2 = st ∧
      (Hex.GraphIso.Nauty.Sparse.chooseTarget false g tl level nc st).1 = -1 := by
  unfold Hex.GraphIso.Nauty.Sparse.chooseTarget
  simp only [Bool.false_eq_true, ite_false, Id.run]
  split
  · rename_i hc
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, ge_iff_le] at hc
    exact h hc
  · exact ⟨rfl, rfl⟩

/-- The target of a choice that is made is a position (`≥ 0`). -/
theorem osp_chooseTarget_false_nonneg (g : Hex.GraphIso.Nauty.Sparse.Graph n) (tl level nc : Nat)
    (st : Search n) (h : nc < n ∧ (st.eqlevFirst = level ∨ 0 ≤ st.compCanon)) :
    0 ≤ (Hex.GraphIso.Nauty.Sparse.chooseTarget false g tl level nc st).1 := by
  unfold Hex.GraphIso.Nauty.Sparse.chooseTarget
  simp only [Bool.false_eq_true, ite_false, Id.run]
  split
  · simp only [pure, apply_ite Prod.fst]
    repeat' split
    all_goals first | exact Int.natCast_nonneg _ | simp
  · rename_i hc
    exfalso
    apply hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, ge_iff_le]
    exact h

/-- If the leaf code continues the node (`.done`), the node chose a target cell (dense
`node_hDone`, at the policy). -/
theorem onode_hDone {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hnl : n < 1073741824) (h : sparseNodeOk G false level nc st)
    (hd : (oclP G.graph level nc st).1 = .internal) :
    (ovP G.graph level nc st).1 < n ∧ 0 ≤ (octP G.graph level nc st).1 := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have hint := (oclassify_internal _ level _ _).1 hd
  have hle := (sparse_visit_part hn0 hn h.1.1).numcellsLe
  have hlt : (ovP G.graph level nc st).1 < n := by
    have := hint.2
    change (ovP G.graph level nc st).1 ≤ n at hle
    omega
  have hq : (ocmpP G.graph level nc st).eqlevFirst = level ∨ 0 ≤ (ocmpP G.graph level nc st).compCanon := by
    apply Classical.byContradiction
    intro hno
    have hskip := (osp_chooseTarget_false_skip (.ofGraph G.graph) 100 level (ovP G.graph level nc st).1
      (ocmpP G.graph level nc st)
      (fun hc => hno hc.2)).1
    have h1 := hint.1
    rw [show (octP G.graph level nc st).2.2.2 = ocmpP G.graph level nc st from hskip] at h1
    apply h1
    constructor
    · exact fun he => hno (.inl he)
    · have : ¬ 0 ≤ (ocmpP G.graph level nc st).compCanon := fun hc => hno (.inr hc)
      omega
  exact ⟨hlt, osp_chooseTarget_false_nonneg _ _ _ _ _ ⟨hlt, hq⟩⟩

/-- An off-path node in `sparseNodeOk` unwinds strictly above itself (dense `nodeOk_unwind_lt`). -/
theorem onodeOk_unwind_lt {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (h : sparseNodeOk G false level nc st) :
    ∀ tg s, (hexNode false G.graph level nc st).1 = .unwind tg s → tg < level := by
  have hl : 1 ≤ level := h.1.1.level_pos
  have hg := (h.1.2.2 rfl).2
  simp only [hexNode, hexNodeS]
  generalize nodeFuel n level = fuel
  cases fuel with
  | zero => simp [Hex.GraphIso.Nauty.Generic.node]
  | succ fuel =>
    rw [Hex.GraphIso.Nauty.Generic.node]
    apply Hex.GraphIso.Nauty.Generic.bound_node (fuel := fuel) ?_ _ 100 false level nc st hl
    · intro _
      dsimp only
      intro target short he0
      have he : (Hex.GraphIso.Nauty.leafExit (oclP G.graph level nc st).1 level
          (oclP G.graph level nc st).2).1 = .unwind target short := he0
      have hf : NautyVerified.Spec.SearchInf.gcaF (oclP G.graph level nc st).2 =
          NautyVerified.Spec.SearchInf.gcaF st := by
        rw [NautyVerified.Spec.SearchInf.sparse_gcaF_classify,
          NautyVerified.Spec.SearchInf.sparse_gcaF_target, NautyVerified.Spec.SearchInf.gcaF_compare]
        rfl
      unfold NautyVerified.Spec.SearchInf.gcaF at hf
      simp only [Prod.mk.injEq] at hf
      obtain ⟨e1, e2, e3⟩ := hf
      obtain ⟨g1, g2, g3⟩ := hg
      exact Hex.GraphIso.Nauty.leafExit_bound (by rw [e1]; exact g1) (by rw [e2]; exact g2)
        (by rw [e3]; exact g3) he
    · intro first level numcells tc tv1 cursor cell index st _
      exact Hex.GraphIso.Nauty.Generic.sweep_bound first _ _ _ fuel (n + 1)
        level numcells tc tv1 cursor cell index st

/-! ## `hexNode false` and its words -/

theorem oafterSweepP_false (level size index : Nat) (st : Search n) :
    Track4SpSweep.afterSweepP false level size index st = st := rfl

theorem oleafExit_int (level : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.leafExit .internal level st = (.done, st) := rfl

/-- `hexNode false` with the fuel `node_false_succ` needs. -/
theorem ohexNode_eq (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n)
    (hl : level ≤ n) :
    hexNode false ctx level nc st =
      Hex.GraphIso.Nauty.Generic.node false (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph ctx) nautyInf 100
        (nodeFuel n (level + 1) + 1) level nc st := by
  simp only [hexNode, hexNodeS]
  congr 1
  simp only [nodeFuel]; omega

section leaf
variable (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n)

theorem ohexNode_leaf (hl : level ≤ n) (hc : (oclP ctx level nc st).1 ≠ .internal) :
    hexNode false ctx level nc st =
      Hex.GraphIso.Nauty.leafExit (oclP ctx level nc st).1 level (oclP ctx level nc st).2 := by
  rw [ohexNode_eq ctx level nc st hl, Track4SpSweep.node_false_succ]
  have hnd : (Hex.GraphIso.Nauty.leafExit (oclP ctx level nc st).1 level
      (oclP ctx level nc st).2).1 ≠ .done :=
    fun h => hc ((Hex.GraphIso.Nauty.leafExit_done _ _ _).1 h)
  generalize hp : Hex.GraphIso.Nauty.leafExit (oclP ctx level nc st).1 level
      (oclP ctx level nc st).2 = p at hnd
  have e0 : Hex.GraphIso.Nauty.leafExit (Hex.GraphIso.Nauty.Sparse.classify (.ofGraph ctx) level
      (ovP ctx level nc st).1 (octP ctx level nc st).2.2.2).1 level
      (Hex.GraphIso.Nauty.Sparse.classify (.ofGraph ctx) level
      (ovP ctx level nc st).1 (octP ctx level nc st).2.2.2).2 = p := hp
  simp only [e0]
  try (obtain ⟨e, s⟩ := p
       cases e with
       | done => exact absurd rfl hnd
       | unwind => rfl
       | fuel => rfl)

private theorem osp_target_log (first : Bool) (g : Hex.GraphIso.Nauty.Sparse.Graph n)
    (tcLevel level numcells : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.Emission.log
        (Hex.GraphIso.Nauty.Sparse.chooseTarget first g tcLevel level numcells st).2.2.2 =
      Hex.GraphIso.Nauty.Emission.log st := by
  unfold Hex.GraphIso.Nauty.Sparse.chooseTarget
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Hex.GraphIso.Nauty.Emission.log]
  repeat' first | rfl | split

private theorem osp_classify_log (g : Hex.GraphIso.Nauty.Sparse.Graph n) (level numcells : Nat)
    (st : Search n) :
    Hex.GraphIso.Nauty.Emission.log (Hex.GraphIso.Nauty.Sparse.classify g level numcells st).2 =
      Hex.GraphIso.Nauty.Emission.log st := by
  unfold Hex.GraphIso.Nauty.Sparse.classify
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Hex.GraphIso.Nauty.Emission.log,
    Hex.GraphIso.Nauty.scatter_eq]
  simp only [Hex.GraphIso.Nauty.Emission.log, ite_self]

theorem oclP_emitted : (oclP ctx level nc st).2.emitted = st.emitted := by
  have e1 := Track4Emit.emitted_of_log (osp_classify_log (.ofGraph ctx) level (ovP ctx level nc st).1
    (octP ctx level nc st).2.2.2)
  have e2 := Track4Emit.emitted_of_log (osp_target_log false (.ofGraph ctx) 100 level
    (ovP ctx level nc st).1 (ocmpP ctx level nc st))
  have e3 := Track4Emit.emitted_of_log (Hex.GraphIso.Nauty.Emission.compare_log level
    (ovP ctx level nc st).2.1 (ovP ctx level nc st).2.2)
  rw [e1, e2, e3]
  rfl

theorem oemWords_leaf (hl : level ≤ n) (hc : (oclP ctx level nc st).1 ≠ .internal) :
    emWords ctx false level nc st =
      gensWords (added (oclP ctx level nc st).2
        (Hex.GraphIso.Nauty.leafExit (oclP ctx level nc st).1 level (oclP ctx level nc st).2).2) n := by
  rw [emWords, ohexNode_leaf ctx level nc st hl hc]
  exact congrArg (gensWords · n) (Track4Emit.added_congr (oclP_emitted ctx level nc st).symm rfl)

/-- The node's sweep, off the leaf, from its first vertex `tv1` (the policy's). -/
abbrev onodeSw (tv1 : Nat) : Hex.GraphIso.Nauty.Exit × Nat × Search n :=
  Hex.GraphIso.Nauty.Generic.sweep false (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph ctx) nautyInf 100
    (nodeFuel n (level + 1)) (n + 1) level
    (ovP ctx level nc st).1 (octP ctx level nc st).1.toNat tv1 (some tv1) (octP ctx level nc st).2.1 0
    (Hex.GraphIso.Nauty.cheapCheck false level (octP ctx level nc st).2.2.2)

theorem ohexNode_int (hl : level ≤ n) (hc : (oclP ctx level nc st).1 = .internal) (tv1 : Nat)
    (hne : (octP ctx level nc st).2.1.nextElem none = some tv1) :
    hexNode false ctx level nc st =
      match (onodeSw ctx level nc st tv1).1 with
      | .done => (.unwind (level - 1) false, (onodeSw ctx level nc st tv1).2.2)
      | _ => ((onodeSw ctx level nc st tv1).1, (onodeSw ctx level nc st tv1).2.2) := by
  rw [ohexNode_eq ctx level nc st hl, Track4SpSweep.node_false_succ]
  have e1 : Hex.GraphIso.Nauty.Sparse.classify (.ofGraph ctx) level (ovP ctx level nc st).1
      (octP ctx level nc st).2.2.2 = (.internal, (octP ctx level nc st).2.2.2) :=
    (oclassify_int hc).2
  simp only [ovP, ocmpP, octP] at e1 hne
  simp only [e1, oleafExit_int, hne, Option.getD_some, oafterSweepP_false]
  try rfl

theorem ohexNode_none (hl : level ≤ n) (hc : (oclP ctx level nc st).1 = .internal)
    (hne : (octP ctx level nc st).2.1.nextElem none = none) :
    hexNode false ctx level nc st =
      (.unwind (level - 1) false, Hex.GraphIso.Nauty.cheapCheck false level (octP ctx level nc st).2.2.2) := by
  rw [ohexNode_eq ctx level nc st hl, Track4SpSweep.node_false_succ]
  have e1 : Hex.GraphIso.Nauty.Sparse.classify (.ofGraph ctx) level (ovP ctx level nc st).1
      (octP ctx level nc st).2.2.2 = (.internal, (octP ctx level nc st).2.2.2) :=
    (oclassify_int hc).2
  simp only [ovP, ocmpP, octP] at e1 hne
  simp only [e1, oleafExit_int, hne, Track4SpSweep.sweep_false_none, oafterSweepP_false]
  try rfl

theorem oemWords_int (h1 : 1 ≤ level) (hl : level ≤ n) (hc : (oclP ctx level nc st).1 = .internal) :
    emWords ctx false level nc st =
      Track4SpEmit.sweepEm (emWords ctx) ctx level (ovP ctx level nc st).1 (octP ctx level nc st).1.toNat
        (((octP ctx level nc st).2.1.nextElem none).getD 0) (n + 1)
        ((octP ctx level nc st).2.1.nextElem none) (octP ctx level nc st).2.1
        (Hex.GraphIso.Nauty.cheapCheck false level (octP ctx level nc st).2.2.2) := by
  rw [Track4SpEmit.emLawOff ctx level nc st h1 hl]
  have e1 : Track4.Sp.Hx.classify ctx level (ovP ctx level nc st).1 (octP ctx level nc st).2.2.2 =
      (.internal, (octP ctx level nc st).2.2.2) := (oclassify_int hc).2
  simp only [ovP, ocmpP, octP] at e1
  simp only [Track4SpEmit.procWords, Track4SpEmit.procExit, e1, oleafExit_int]
  simp

end leaf

end Track4.Sp.Search.Othernode
