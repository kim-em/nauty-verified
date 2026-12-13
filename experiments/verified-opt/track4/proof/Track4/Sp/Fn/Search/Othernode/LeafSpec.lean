import Track4.Sp.Fn.Search.Othernode.ClassifyPure
import NautyVerified.Spec.SparseNodeOk

/-!
# `othernode0`'s leaf: the sparse classification unrolled (hand-maintained; spOtherC)

The dense `NautyVerified.Spec.{canonTestS, classifyCanon, classify_eq, classifyCanon_cases,
testcanlab_range}` (`Spec/Processnode.lean`) restated for `Track4.Sp.Hx.classify`
(= `Sparse.classify`), with the same shapes, so that the leaf segments keep their proofs:

* `ocanonTestS`, `oclassifyCanon` (the dense text over `Hx.updatecan`/`Hx.testcanlab`),
  `oclassify_eq`, `ocanonTestS_sr`, `oclassifyCanon_cases`, `otestcanlab_range`.
* `ostore_fits`: an installed store (`Sparse.Store`) leaves room for `updatecan_sg`
  (`Fits`, the precondition of `UpdatecanSgC`; Clight `sparse_store_fits`).
* `ostore_octP`: `Sparse.Store` at the state the leaf classifies (`Sparse.chooseTarget false`
  after `compareCodes` and the visit), from `sparseNodeOk G false`.
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState
open Hex.GraphIso.Nauty (VSet Leaf)

variable {n : Nat}

/-- `classify`'s comparison with the best leaf: the state after it and `sr` (dense
`canonTestS`). -/
def ocanonTestS (ctx : Hex.SparseGraph n) (level : Nat) (st : Search n) : Search n × Nat :=
  if st.compCanon = 0 then
    if level < st.canonlevel then ({ st with compCanon := 1 }, 0)
    else
      let st' : Search n := { st with
        canong := Track4.Sp.Hx.updatecan ctx st.canong st.canonlab st.samerows
        samerows := n }
      ({ st' with compCanon := (Track4.Sp.Hx.testcanlab ctx st'.canong st'.lab).1 },
        (Track4.Sp.Hx.testcanlab ctx st'.canong st'.lab).2)
  else (st, 0)

/-- The best-leaf comparison of `classify` (dense `classifyCanon`). -/
def oclassifyCanon (ctx : Hex.SparseGraph n) (level : Nat) (st : Search n) : Leaf × Search n :=
  let p := ocanonTestS ctx level st
  if p.1.compCanon = 0 then (.autoCanon, Hex.GraphIso.Nauty.scatter p.1.canonlab p.1)
  else if p.1.compCanon > 0 then (.better p.2, p.1)
  else (.bad, p.1)

/-- `testcanlab_sg`'s comparison is `-1`, `0` or `1`, its prefix at most `n` (dense
`testcanlab_range`). -/
theorem otestcanlab_range (ctx : Hex.SparseGraph n)
    (canong : Hex.GraphIso.Nauty.Sparse.Storage n) (lab : Array Nat) :
    -1 ≤ (Track4.Sp.Hx.testcanlab ctx canong lab).1 ∧
      (Track4.Sp.Hx.testcanlab ctx canong lab).1 ≤ 1 ∧
      (Track4.Sp.Hx.testcanlab ctx canong lab).2 ≤ n :=
  sparse_testcanlab_range _ _ _

theorem oclassifyCanon_eq (ctx : Hex.SparseGraph n) (level : Nat) (st : Search n) :
    oclassifyCanon ctx level st = Hex.GraphIso.Nauty.Sparse.canonVerdict (.ofGraph ctx) level st := by
  unfold oclassifyCanon ocanonTestS Hex.GraphIso.Nauty.Sparse.canonVerdict
  simp only [Id.run_pure, apply_ite Id.run]
  by_cases h0 : st.compCanon = 0
  · by_cases hl : level < st.canonlevel
    · simp [h0, hl]
    · simp only [h0, hl, ↓reduceIte, beq_self_eq_true, beq_iff_eq]
  · have h0' : (st.compCanon == 0) = false := by simpa using h0
    simp only [h0, h0', ↓reduceIte, Bool.false_eq_true]

/-- `classify` in the order of nauty's `processnode` (dense `classify_eq`). -/
theorem oclassify_eq (ctx : Hex.SparseGraph n) (level numcells : Nat) (st : Search n) :
    Track4.Sp.Hx.classify ctx level numcells st =
      if st.eqlevFirst ≠ level ∧ st.compCanon < 0 then (.bad, st)
      else if numcells ≠ n then (.internal, st)
      else if st.eqlevFirst = level then
        if st.gcaFirst ≥ st.noncheaplevel ∨
            Track4.Sp.Hx.isautom ctx (Hex.GraphIso.Nauty.scatter st.firstlab st).workperm = true then
          (.autoFirst, Hex.GraphIso.Nauty.scatter st.firstlab st)
        else oclassifyCanon ctx level (Hex.GraphIso.Nauty.scatter st.firstlab st)
      else oclassifyCanon ctx level st := by
  rw [Track4.Sp.Hx.classify_eq, Hex.GraphIso.Nauty.Sparse.classify_eq, oclassifyCanon_eq,
    oclassifyCanon_eq]
  have es : (Hex.GraphIso.Nauty.scatter st.firstlab st).gcaFirst = st.gcaFirst ∧
      (Hex.GraphIso.Nauty.scatter st.firstlab st).noncheaplevel = st.noncheaplevel := by
    simp [NautyVerified.Spec.scatter_eq]
  dsimp only
  rw [es.1, es.2]
  by_cases h1 : st.eqlevFirst ≠ level ∧ st.compCanon < 0
  · have h1' : (st.eqlevFirst != level && decide (st.compCanon < 0)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact h1
    rw [if_pos h1', if_pos h1]
  · have h1' : ¬ (st.eqlevFirst != level && decide (st.compCanon < 0)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact h1
    rw [if_neg h1', if_neg h1]
    by_cases h2 : numcells = n
    · have h2' : ¬ (numcells != n) = true := by simpa using h2
      rw [if_neg h2', if_neg (show ¬ numcells ≠ n from fun h => h h2)]
      by_cases h3 : st.eqlevFirst = level
      · have h3' : (st.eqlevFirst == level) = true := by simpa using h3
        rw [if_pos h3', if_pos h3]
        by_cases h4 : st.gcaFirst ≥ st.noncheaplevel ∨
            Track4.Sp.Hx.isautom ctx (Hex.GraphIso.Nauty.scatter st.firstlab st).workperm = true
        · have h4' : (decide (st.gcaFirst ≥ st.noncheaplevel) ||
              Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph ctx)
                (Hex.GraphIso.Nauty.scatter st.firstlab st).workperm) = true := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using h4
          rw [if_pos h4', if_pos h4]
        · have h4' : ¬ (decide (st.gcaFirst ≥ st.noncheaplevel) ||
              Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph ctx)
                (Hex.GraphIso.Nauty.scatter st.firstlab st).workperm) = true := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using h4
          rw [if_neg h4', if_neg h4]
      · have h3' : ¬ (st.eqlevFirst == level) = true := by simpa using h3
        rw [if_neg h3', if_neg h3]
    · have h2' : (numcells != n) = true := by simpa using h2
      rw [if_pos h2', if_pos h2]

theorem ocanonTestS_sr (ctx : Hex.SparseGraph n) (level : Nat) (st : Search n) :
    (ocanonTestS ctx level st).2 ≤ (ocanonTestS ctx level st).1.samerows := by
  unfold ocanonTestS; split
  · split
    · simp
    · exact (otestcanlab_range ctx _ _).2.2
  · simp

theorem oclassifyCanon_cases (ctx : Hex.SparseGraph n) (level : Nat) (st : Search n) :
    ((oclassifyCanon ctx level st).1 = .autoCanon ∧ (oclassifyCanon ctx level st).2.workperm =
        NautyVerified.Spec.scatterW (ocanonTestS ctx level st).1.canonlab
          (ocanonTestS ctx level st).1.lab (ocanonTestS ctx level st).1.workperm n) ∨
      (∃ s, (oclassifyCanon ctx level st).1 = .better s ∧
        s ≤ (oclassifyCanon ctx level st).2.samerows) ∨
      (oclassifyCanon ctx level st).1 = .bad := by
  unfold oclassifyCanon; simp only []
  split
  · left; exact ⟨rfl, by rw [NautyVerified.Spec.scatter_eq]⟩
  · split
    · right; left; exact ⟨_, rfl, ocanonTestS_sr ctx level st⟩
    · right; right; rfl

/-- An installed store leaves room for the rows `updatecan_sg` writes (Clight
`sparse_store_fits`). -/
theorem ostore_fits {G : Hex.SparseGraph n} {st : Search n}
    (h : Hex.GraphIso.Nauty.Sparse.Store G st) :
    Fits G st.canong.toRows st.canonlab st.samerows := by
  obtain ⟨l, hl, hp⟩ := h
  show Track4.SparseDispatch.startRows (.ofGraph G) st.canonlab st.samerows
    (Track4.SparseDispatch.baseRows st.canong.toRows st.samerows) (n - st.samerows) ≤
      st.canong.toRows.neighbors.size
  have hsr := hp.count_le
  have key : ∀ j, st.samerows + j ≤ n →
      Track4.SparseDispatch.startRows (.ofGraph G) st.canonlab st.samerows
        (Track4.SparseDispatch.baseRows st.canong.toRows st.samerows) j =
        (G.relabel l.perm).offsets[st.samerows + j]! := by
    intro j
    induction j with
    | zero =>
      intro _
      show Track4.SparseDispatch.baseRows st.canong.toRows st.samerows = _
      unfold Track4.SparseDispatch.baseRows
      split
      · rename_i h0; rw [h0, Nat.add_zero, Hex.SparseGraph.offset_zero]
      · exact hp.offsets_eq _ (Nat.le_refl _)
    | succ j ih =>
      intro hj
      have hi : st.samerows + j < n := by omega
      rw [Track4.SparseDispatch.startRows, ih (by omega)]
      have hd := (G.degree_relabel l.perm ⟨st.samerows + j, hi⟩)
      have hv : st.canonlab[st.samerows + j]! = (l.get ⟨st.samerows + j, hi⟩).val :=
        (Hex.GraphIso.Label.ofArray?_get hl (st.samerows + j) hi).symm
      have hm := (G.relabel l.perm).offset_mono (i := st.samerows + j) (j := st.samerows + j + 1)
        (by omega) (by omega)
      have hd' : (G.relabel l.perm).offsets[st.samerows + j + 1]! -
          (G.relabel l.perm).offsets[st.samerows + j]! =
          G.offsets[(l.get ⟨st.samerows + j, hi⟩).val + 1]! -
            G.offsets[(l.get ⟨st.samerows + j, hi⟩).val]! :=
        hd
      rw [hv, show st.samerows + (j + 1) = st.samerows + j + 1 by omega]
      show (G.relabel l.perm).offsets[st.samerows + j]! +
        (G.offsets[(l.get ⟨st.samerows + j, hi⟩).val + 1]! -
          G.offsets[(l.get ⟨st.samerows + j, hi⟩).val]!) =
        (G.relabel l.perm).offsets[st.samerows + j + 1]!
      omega
  rw [key _ (by omega), show st.samerows + (n - st.samerows) = n by omega,
    Hex.SparseGraph.offset_last, Hex.SparseGraph.neighbors_size_relabel, hp.neighbors_size,
    Hex.SparseGraph.neighbors_size_relabel]
  exact Nat.le_refl _

/-- The store at the state the leaf classifies is installed. -/
theorem ostore_octP {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity)
    (h : sparseNodeOk G false level nc st) (tl : Nat) :
    Hex.GraphIso.Nauty.Sparse.Store G.graph
      (Hex.GraphIso.Nauty.Sparse.chooseTarget false (.ofGraph G.graph) tl level
        (Hex.GraphIso.Nauty.Sparse.visit (.ofGraph G.graph) level nc st).1
        (Hex.GraphIso.Nauty.compareCodes level
          (Hex.GraphIso.Nauty.Sparse.visit (.ofGraph G.graph) level nc st).2.1
          (Hex.GraphIso.Nauty.Sparse.visit (.ofGraph G.graph) level nc st).2.2)).2.2.2 :=
  (NautyVerified.Spec.SearchInf.sparse_store_sweepOff tl level nc st (h.1.2.2 rfl).1
    (h.1.1.visit_parse hn0 hn)).1

end Track4.Sp.Search.Othernode
