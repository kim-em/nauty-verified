import NautyVerified.Statement.Sparse
import NautyVerified.Statement.Dense

/-!
# What the sparse output means

The sparse counterparts of the corollaries in `Statement/Dense.lean`: they
restate HexGraphIso's correctness theorems for the parts of `expectedSparse G`.

* `sparseCanonRows_perm_iff`: the canonical rows the binary writes (block 4),
  each taken as a set of neighbours, together with the colour-class sizes, are
  a complete isomorphism invariant. nauty writes each row in its own unsorted
  order, so equality of rows is up to permutation (`sortedCanonRows_eq_iff`
  states it for the rows sorted).
* `sparseGenerators_correct`: the generators the binary writes (block 1) are
  automorphisms, and they generate the automorphism group.
* `sparseOrbits_correct`: the orbits the binary writes (block 3) are the
  automorphism group's orbits.
-/

namespace NautyVerified.Statement

open Hex.GraphIso

/-! ## The parts of `expectedSparse G` -/

/-- The generators the binary writes (block 1 of `expectedSparse G`), as
arrays of images: those HexGraphIso's search emits. -/
def sparseGens {n k : Nat} (G : Sparse.Colored n k) : List (Array Nat) :=
  (Nauty.Sparse.runColored G).emitted.toList

/-- The neighbours in row `i` of the canonical graph, in the order the binary
writes them (block 4 of `expectedSparse G` writes the degree, then these). -/
def sparseCanonRow {n k : Nat} (G : Sparse.Colored n k) (i : Nat) : List Int :=
  (Nauty.Sparse.runColored G).canong.toRows.neighbors.extract
    (Nauty.Sparse.runColored G).canong.toRows.offsets[i]!
    (Nauty.Sparse.runColored G).canong.toRows.offsets[i + 1]! |>.toList.map (fun (u : Nat) => (u : Int))

/-- The number of vertices of each colour. -/
def sparseColorCounts {n k : Nat} (G : Sparse.Colored n k) : List Nat :=
  colorCounts G.toDense

theorem expectedSparse_eq {n k : Nat} (G : Sparse.Colored n k) :
    expectedSparse G =
      (sparseGens G).flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) ++
      (2 :: (Nauty.Sparse.runColored G).canonlab.toList.map (fun (i : Nat) => (i : Int))) ++
      (3 :: (Nauty.Sparse.runColored G).orbits.toList.map (fun (i : Nat) => (i : Int))) ++
      (4 :: (List.range n).flatMap (fun i =>
        ((Nauty.Sparse.runColored G).canong.toRows.degree i : Int) :: sparseCanonRow G i)) ++
      (let st := Nauty.Sparse.runColored G
       [5, asInt st.numorbits, asInt st.numgenerators, asLong st.numnodes,
        asLong st.numbadleaves, asInt st.maxlevel, asLong st.tctotal,
        asLong st.canupdates, 0]) := rfl

/-! ## The canonical rows -/

/-- A written canonical row has the neighbours of HexGraphIso's canonical
form, in some order. -/
theorem sparseCanonRow_perm {n k : Nat} (G : Sparse.Colored n k) (i : Fin n) :
    (sparseCanonRow G i.val).Perm
      (((Sparse.canon G).graph.nbrs i).toList.map (fun u => (u.val : Int))) := by
  have h := (Nauty.Sparse.canong_rows G i).map (fun (u : Nat) => (u : Int))
  rw [List.map_map] at h
  exact h

theorem nbrs_eq_of_perm {n : Nat} {A B : Hex.SparseGraph n} (i : Fin n)
    (h : ((A.nbrs i).toList.map (fun u => (u.val : Int))).Perm
      ((B.nbrs i).toList.map (fun u => (u.val : Int)))) :
    (A.nbrs i).toList = (B.nbrs i).toList := by
  have hinj : Function.Injective (fun u : Fin n => (u.val : Int)) := by
    intro a b hab
    exact Fin.ext (Int.ofNat.inj hab)
  have hs : ∀ C : Hex.SparseGraph n,
      ((C.nbrs i).toList.map (fun u => (u.val : Int))).Pairwise (· < ·) := by
    intro C
    exact List.pairwise_map.mpr ((C.sorted i).imp fun hab => Int.ofNat_lt.mpr hab)
  have he := List.Perm.eq_of_pairwise (le := (· < ·))
    (fun a b _ _ hab hba => False.elim (Int.lt_irrefl a (Int.lt_trans hab hba))) (hs A) (hs B) h
  exact (List.map_inj_right (fun a b hab => hinj hab)).mp he

theorem canon_graph_eq_iff {n k : Nat} (G H : Sparse.Colored n k) :
    (Sparse.canon G).graph = (Sparse.canon H).graph ↔
      ∀ i : Fin n, (sparseCanonRow G i.val).Perm (sparseCanonRow H i.val) := by
  constructor
  · intro h i
    exact (sparseCanonRow_perm G i).trans (h ▸ (sparseCanonRow_perm H i).symm)
  · intro h
    apply Hex.SparseGraph.ext
    intro i j
    have hr := nbrs_eq_of_perm i
      (((sparseCanonRow_perm G i).symm.trans (h i)).trans (sparseCanonRow_perm H i))
    rw [Bool.eq_iff_iff, ← Hex.SparseGraph.mem_nbrs, ← Hex.SparseGraph.mem_nbrs,
      ← Array.mem_toList_iff, ← Array.mem_toList_iff, hr]

theorem canon_cells {n k : Nat} (G : Sparse.Colored n k) (x : Fin n) :
    ((Sparse.canon G).coloring.cells[x]).val = (Nauty.sortedColorSeq G.toDense)[x.val]! :=
  Sparse.canon_colors G x

theorem sortedColorSeq_eq_iff {n k : Nat} (G H : Sparse.Colored n k) :
    (Sparse.canon G).coloring = (Sparse.canon H).coloring ↔
      Nauty.sortedColorSeq G.toDense = Nauty.sortedColorSeq H.toDense := by
  constructor
  · intro h
    apply List.ext_getElem (by rw [Nauty.length_sortedColorSeq, Nauty.length_sortedColorSeq])
    intro i h1 h2
    have hi : i < n := by rwa [Nauty.length_sortedColorSeq] at h1
    have := canon_cells G ⟨i, hi⟩
    rw [h, canon_cells H ⟨i, hi⟩, getElem!_pos (Nauty.sortedColorSeq G.toDense) i h1,
      getElem!_pos (Nauty.sortedColorSeq H.toDense) i h2] at this
    exact this.symm
  · intro h
    have hc : (Sparse.canon G).coloring.cells = (Sparse.canon H).coloring.cells := by
      apply Vector.ext
      intro i hi
      have h1 := canon_cells G ⟨i, hi⟩
      have h2 := canon_cells H ⟨i, hi⟩
      rw [h] at h1
      exact Fin.ext (h1.trans h2.symm)
    cases hG : (Sparse.canon G).coloring
    cases hH : (Sparse.canon H).coloring
    rw [hG, hH] at hc
    cases hc
    rfl

/-- The canonical rows the binary writes, each as a set of neighbours,
together with the colour-class sizes, are a complete invariant: two coloured
sparse graphs have the same written rows up to the order within each row and
the same number of vertices of each colour exactly when they are isomorphic. -/
theorem sparseCanonRows_perm_iff {n k : Nat} (G H : Sparse.Colored n k) :
    ((∀ i : Fin n, (sparseCanonRow G i.val).Perm (sparseCanonRow H i.val)) ∧
      sparseColorCounts G = sparseColorCounts H) ↔ Sparse.Isomorphic G H := by
  rw [sparseColorCounts, sparseColorCounts, colorCounts, colorCounts, counts_eq_iff,
    Sparse.iso_iff_canon_eq, ← canon_graph_eq_iff, ← sortedColorSeq_eq_iff]
  constructor
  · rintro ⟨hg, hc⟩
    cases hG : Sparse.canon G
    cases hH : Sparse.canon H
    rw [hG, hH] at hg hc
    cases hg; cases hc; rfl
  · intro h
    exact ⟨by rw [h], by rw [h]⟩

/-- The written rows, each sorted. -/
def sortedCanonRows {n k : Nat} (G : Sparse.Colored n k) : List (List Int) :=
  (List.range n).map fun i => (sparseCanonRow G i).mergeSort (fun a b => decide (a ≤ b))

theorem perm_iff_mergeSort_eq (l₁ l₂ : List Int) :
    l₁.Perm l₂ ↔ l₁.mergeSort (fun a b => decide (a ≤ b)) = l₂.mergeSort (fun a b => decide (a ≤ b)) := by
  have htrans : ∀ a b c : Int, decide (a ≤ b) = true → decide (b ≤ c) = true →
      decide (a ≤ c) = true := by
    intro a b c hab hbc; simp only [decide_eq_true_eq] at *; exact Int.le_trans hab hbc
  have htot : ∀ a b : Int, (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Int.le_total a b
  constructor
  · intro h
    apply List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true)
      (fun a b _ _ hab hba => by simp only [decide_eq_true_eq] at hab hba; exact Int.le_antisymm hab hba)
      (List.pairwise_mergeSort htrans htot l₁) (List.pairwise_mergeSort htrans htot l₂)
    exact ((List.mergeSort_perm l₁ _).trans h).trans (List.mergeSort_perm l₂ _).symm
  · intro h
    exact ((List.mergeSort_perm l₁ _).symm.trans (by rw [h])).trans
      (List.mergeSort_perm l₂ _)

/-- The canonical rows the binary writes, each sorted, together with the
colour-class sizes, are a complete invariant: two coloured sparse graphs get
the same sorted rows and have the same number of vertices of each colour
exactly when they are isomorphic (`sparseCanonRows_perm_iff` with each row
sorted). -/
theorem sortedCanonRows_eq_iff {n k : Nat} (G H : Sparse.Colored n k) :
    (sortedCanonRows G = sortedCanonRows H ∧ sparseColorCounts G = sparseColorCounts H) ↔
      Sparse.Isomorphic G H := by
  rw [← sparseCanonRows_perm_iff, sortedCanonRows, sortedCanonRows, List.map_inj_left]
  simp only [List.mem_range, ← perm_iff_mergeSort_eq]
  exact ⟨fun ⟨h, hc⟩ => ⟨fun i => h i.val i.isLt, hc⟩, fun ⟨h, hc⟩ => ⟨fun i hi => h ⟨i, hi⟩, hc⟩⟩

/-! ## Generators and orbits -/

/-- A written generator is the array of images of one of `Sparse.Aut.gens G`. -/
theorem sparseGens_mem {n k : Nat} {G : Sparse.Colored n k} {p : Array Nat}
    (hp : p ∈ sparseGens G) :
    p.size = n ∧ ∃ q ∈ Sparse.Aut.gens G, ∀ i : Fin n, (q.get i).val = p[i.val]! := by
  rw [sparseGens, ← Nauty.Sparse.emittedGenerators_raw G] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  refine ⟨by simp, q, hq, fun i => ?_⟩
  rw [getElem!_pos _ i.val (by simp), Array.getElem_ofFn]

/-- The generators the binary writes (block 1) are automorphisms of `G`, and
every automorphism of `G` is a product of them (`Sparse.Aut.gens G` decodes
the written arrays, losing none: `sparseGens_decode`). -/
theorem sparseGenerators_correct {n k : Nat} (G : Sparse.Colored n k) :
    (∀ p ∈ sparseGens G, p.size = n ∧
      ∃ q, (∀ i : Fin n, (q.get i).val = p[i.val]!) ∧ Sparse.IsIso G G q) ∧
    ∀ q, Sparse.IsIso G G q → Perm.Generated (Sparse.Aut.gens G) q := by
  refine ⟨fun p hp => ?_, fun q hq => Sparse.Aut.complete G hq⟩
  obtain ⟨hs, q, hq, hv⟩ := sparseGens_mem hp
  exact ⟨hs, q, hv, Sparse.Aut.gens_isIso hq⟩

/-- `Sparse.Aut.gens G` is the decoding of the written generators, and each
written generator decodes. -/
theorem sparseGens_decode {n k : Nat} (G : Sparse.Colored n k) :
    Sparse.Aut.gens G = (sparseGens G).filterMap (Perm.ofNatArray? n) ∧
      ∀ p ∈ sparseGens G, (Perm.ofNatArray? n p).isSome := by
  refine ⟨rfl, fun p hp => ?_⟩
  obtain ⟨hs, q, _, hv⟩ := sparseGens_mem hp
  rw [Perm.ofNatArray?_eq hs hv]
  rfl

/-- The orbits the binary writes (block 3): two vertices get the same
representative exactly when an automorphism maps one to the other. -/
theorem sparseOrbits_correct {n k : Nat} (G : Sparse.Colored n k) (u v : Fin n) :
    (Nauty.Sparse.runColored G).orbits[u.val]! = (Nauty.Sparse.runColored G).orbits[v.val]! ↔
      Sparse.SameOrbit G u v :=
  Sparse.Aut.orbits_eq_iff_sameOrbit G u v

end NautyVerified.Statement
