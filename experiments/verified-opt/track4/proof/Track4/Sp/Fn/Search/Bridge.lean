import Track4.Sp.Fn.Search.SpFacts

/-!
# From the segments' `Hx` states to the policy's (spSearchB; shared with `othernode0`)

The segments of a node track `Hx.visit`, `recordFirst`, `Hx.chooseTarget`, `cheapCheck`
(`refine_sg`/`targetcell_sg` as nauty.c calls them); `hexNode` runs the policy's
`Sparse.visit`/`Sparse.chooseTarget`. Up to `Same` (same fields but for the carried store and
`order`) they agree:

* `Same.recordFirst`, `Same.cheapCheck`, `Same.firstterminal`: the
  record updates between them keep `Same`;
* `hxTarget_congr`: `Hx.chooseTarget` of `Same` states (it does not read the store);
* `sp_targetOk`, `sp_targetOk_record` (copies of Clight `sparse_targetOk` /
  `sparse_targetOk_node` at `first = true`, without the graph witness): `SparseTargetOk` of the
  policy's recorded state;
* **`first_bridge`**: at a `sparseNodeOk` node, `Hx`'s cell count, target, cell, size equal the
  policy's and the states after `cheapCheck` (and after `firstterminal`) are `Same`.
-/

namespace Track4.Sp.NautyState

open NautyVerified.Spec NautyVerified.Spec.SearchInf
open Hex.GraphIso.Nauty hiding Search

variable {n : Nat}

theorem Same.recordFirst {s t : Search n} (h : Same s t) (level code : Nat) :
    Same (recordFirst level code s) (recordFirst level code t) := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := h
  exact ⟨⟨c, o, rfl⟩, r⟩

theorem Same.cheapCheck {s t : Search n} (h : Same s t) (first : Bool) (level : Nat) :
    Same (cheapCheck first level s) (cheapCheck first level t) := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := h
  unfold Hex.GraphIso.Nauty.cheapCheck
  split
  · exact ⟨⟨c, o, rfl⟩, r⟩
  · exact ⟨⟨c, o, rfl⟩, r⟩

theorem Same.firstterminal {s t : Search n} (h : Same s t) (level : Nat) :
    Same (firstterminal level s) (firstterminal level t) := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := h
  exact ⟨⟨c, o, rfl⟩, r⟩

/-- `Hx.chooseTarget` does not read the carried store. -/
theorem hxTarget_congr (first : Bool) (G : Hex.SparseGraph n) (tl level nc : Nat) {s t : Search n}
    (h : Same s t) :
    (Track4.Sp.Hx.chooseTarget first G tl level nc s).1 =
        (Track4.Sp.Hx.chooseTarget first G tl level nc t).1 ∧
      (Track4.Sp.Hx.chooseTarget first G tl level nc s).2.1 =
        (Track4.Sp.Hx.chooseTarget first G tl level nc t).2.1 ∧
      (Track4.Sp.Hx.chooseTarget first G tl level nc s).2.2.1 =
        (Track4.Sp.Hx.chooseTarget first G tl level nc t).2.2.1 ∧
      Same (Track4.Sp.Hx.chooseTarget first G tl level nc s).2.2.2
        (Track4.Sp.Hx.chooseTarget first G tl level nc t).2.2.2 := by
  obtain ⟨⟨c, o, rfl⟩, r⟩ := h
  have hc := chooseTarget_canong first G tl level nc s
  have hc' := chooseTarget_canong first G tl level nc { s with canong := c, order := o }
  unfold Track4.Sp.Hx.chooseTarget at hc hc' ⊢
  cases first <;> simp only [Id.run, pure] at hc hc' ⊢ <;> (repeat' split) <;>
    simp_all <;> exact ⟨⟨c, o, rfl⟩, r⟩

/-! ## `SparseTargetOk` (Clight `SparseLaws.lean`, CompCert-free) -/

theorem sp_isCell_sameAt {level : Nat} {p q : Array Nat} (h : SameAt level p q) {a len : Nat}
    (hc : IsCell p level a len) : IsCell q level a len := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨h1, ?_, fun i hi hi' => (h.2 i).1 (h3 i hi hi'), (h.le _).1 h4⟩
  rcases h2 with h2 | h2
  · exact .inl h2
  · exact .inr ((h.le _).1 h2)

theorem sp_scratch_valid_sameAt {level : Nat} {lab p q : Array Nat} {s : Sparse.Scratch}
    (h : SameAt level p q) (hv : Sparse.Scratch.Valid n lab p level s) :
    Sparse.Scratch.Valid n lab q level s := by
  refine ⟨hv.toBounded, fun hi => ?_⟩
  obtain ⟨a, b, c, d⟩ := hv.indices hi
  have h' : SameAt level q p := ⟨h.1.symm, fun i => (h.2 i).symm⟩
  exact ⟨a, b, fun x len hc => c x len (sp_isCell_sameAt h' hc),
    fun x len hc => d x len (sp_isCell_sameAt h' hc)⟩

/-- What `Sparse.chooseTarget` needs, at a renamed `Ready` state (Clight `sparse_targetOk`). -/
theorem sp_targetOk {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level numcells : Nat}
    {s : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) (hlevel : 1 ≤ level)
    (h : Sparse.Ready G level numcells s) (t : Array Int) :
    SparseTargetOk level numcells (twG (phi (n + 2) nautyInfinity) t s) := by
  have hf := sparse_partFacts hn0 hn h.ok t
  have hln := sparse_level_le h
  have hp := sp_lab_perm hf.labSize hf.labSurj
  refine ⟨hp, hf.ptnSize, Nat.le_trans hf.ptnLast hlevel,
    sp_scratch_valid_sameAt (sameAt_map (by omega) (by omega) s.ptn) h.scratch, fun hnc => ?_⟩
  have hc : bcount (twG (phi (n + 2) nautyInfinity) t s).ptn level n < n := by
    have := hf.count; have := hf.numcellsLe; omega
  have hm := Sparse.targetcell_nontrivial G.graph _ _ level 100 (-1) hp hf.ptnSize
    (Nat.le_trans hf.ptnLast hlevel) hc
  intro he
  rw [he] at hm
  cases hm

/-- `SparseTargetOk` of the policy's recorded state at a first-path node (Clight
`sparse_targetOk_node`, `first = true`). -/
theorem sp_targetOk_record {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SparseNodeOk₀ G true level nc st) :
    SparseTargetOk level (Sparse.visit (.ofGraph G.graph) level nc st).1
      (recordFirst level (Sparse.visit (.ofGraph G.graph) level nc st).2.1
        (Sparse.visit (.ofGraph G.graph) level nc st).2.2) := by
  obtain ⟨t, s, rfl, hlevel, hni, -⟩ := h
  have hln := sparse_level_le' hni
  rw [sparse_visit_twG t _ level nc s (by omega) (by omega)]
  have hv := hni.visit_ready hn0 hlevel
  rw [recordFirst_twG]
  exact sp_targetOk hn0 hn hlevel (hv.record _).ready t

/-- `SparseVisitOk` at a `sparseNodeOk` node (as in `SInv.visitSt`). -/
theorem sp_visitOk {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {first : Bool} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : sparseNodeOk G first level nc st) : SparseVisitOk level st := by
  obtain ⟨⟨h0, -⟩, ha, -⟩ := h
  have hf := sparseNodeOk₀_partFacts hn0 hn h0
  obtain ⟨t, s, rfl, hl, hni, -⟩ := h0
  exact ⟨hni.spec.label, hf.ptnSize, Nat.le_trans hf.ptnLast hl, ha.1⟩

/-! ## The first-path bridge -/

/-- **`Hx`'s first-path node against the policy's.** With `v`, `ct` the policy's visit and
target choice, `Hx`'s cell count, target, cell and size are `v.1`, `ct.1`, `ct.2.1`, `ct.2.2.1`,
and the states are `Same`. -/
theorem first_bridge {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : sparseNodeOk G true level nc st) :
    let ctx := G.graph
    let w := Track4.Sp.Hx.visit ctx level nc st
    let cw := Track4.Sp.Hx.chooseTarget true ctx 100 level w.1 (recordFirst level w.2.1 w.2.2)
    let v := Sparse.visit (.ofGraph ctx) level nc st
    let ct := Sparse.chooseTarget true (.ofGraph ctx) 100 level v.1 (recordFirst level v.2.1 v.2.2)
    w.1 = v.1 ∧ cw.1 = ct.1 ∧ cw.2.1 = ct.2.1 ∧ cw.2.2.1 = ct.2.2.1 ∧ Same cw.2.2.2 ct.2.2.2 := by
  intro ctx w cw v ct
  have hb := h.2.2
  have hvo := sp_visitOk hn0 hn h
  have e1 : w.1 = v.1 := (visit_numcells (G := ctx) (numcells := nc) hb hvo).symm
  have e2 : w.2.1 = v.2.1 := (visit_code (G := ctx) (numcells := nc) hb hvo).symm
  have hs : Same (recordFirst level w.2.1 w.2.2) (recordFirst level v.2.1 v.2.2) := by
    rw [e2]; exact (visit_same (G := ctx) (numcells := nc) hb hvo).recordFirst level _
  have hto := sp_targetOk_record hn0 hn h.1.1
  obtain ⟨a1, a2, a3, a4⟩ := hxTarget_congr true ctx 100 level w.1 hs
  obtain ⟨b1, b2, b3⟩ := target_eq true (G := ctx) 100 hto
  have b4 := target_same true (G := ctx) 100 hto
  refine ⟨e1, ?_, ?_, ?_, ?_⟩
  · show (Track4.Sp.Hx.chooseTarget true ctx 100 level w.1 _).1 = _
    rw [a1, e1, ← b1]
  · show (Track4.Sp.Hx.chooseTarget true ctx 100 level w.1 _).2.1 = _
    rw [a2, e1, ← b2]
  · show (Track4.Sp.Hx.chooseTarget true ctx 100 level w.1 _).2.2.1 = _
    rw [a3, e1, ← b3]
  · refine a4.trans ?_
    rw [e1]; exact b4

end Track4.Sp.NautyState
