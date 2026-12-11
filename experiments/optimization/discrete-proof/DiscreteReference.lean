import DiscreteRoot
import HexGraphIso.Nauty.Cert.CanonForm
import NautyVerified.Statement.Harness

namespace NautyVerified.Optimization.DiscreteReference

open Hex.GraphIso Hex.GraphIso.Nauty

/-- The harness output for a coloured graph with a discrete initial partition.
The label describes the permutation of the input graph used for the rows. -/
theorem expected_discrete {n k : Nat} (G : Colored n k) (l : Label n)
    (nonempty : 0 < n) (full : (initialPartition G).2.length = n)
    (size : (initialPartition G).1.size = n)
    (label : ∀ (i : Nat) (h : i < n), (l.get ⟨i, h⟩).val = (initialPartition G).1[i]!) :
    NautyVerified.Statement.expected G =
      (2 :: (initialPartition G).1.toList.map (fun (i : Nat) => (i : Int))) ++
      (3 :: (List.range n).map (fun (i : Nat) => (i : Int))) ++
      (4 :: (rowsOf (G.relabel l)).toList.flatMap
        (NautyVerified.Statement.rowWords (NautyVerified.Statement.setwordsNeeded n))) ++
      [5, NautyVerified.Statement.asInt n, 0, 1, 0, 1, 0, 1, 0] := by
  obtain ⟨_, horbits, _, hemitted, hresult, _⟩ :=
    run_discrete (rowsOf G) (initialPartition G).1 (initialPartition G).2 nonempty full
  have rows : rowsOf (G.relabel l) =
      Array.ofFn (fun i : Fin n => leafRow { g := rowsOf G } (initialPartition G).1 i.val) := by
    rw [rowsOf_relabel_eq_leafRows size label, leafRows_eq_map]
    apply Array.ext
    · simp
    · intro i hi hj
      simp
  have orbits : (Array.ofFn (fun i : Fin n => i.val)).toList = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  unfold NautyVerified.Statement.expected NautyVerified.Statement.finalState runColoredTraced
  dsimp only
  rw [horbits, hemitted, hresult, orbits, ← rows]
  rfl

private theorem canon_label {n k : Nat} (G : Colored n k)
    (nonempty : 0 < n) (full : (initialPartition G).2.length = n) :
    ∃ l : Label n, canon G = G.relabel l ∧
      ∀ (i : Nat) (h : i < n), (l.get ⟨i, h⟩).val = (initialPartition G).1[i]! := by
  obtain ⟨_, _, _, _, hresult, _⟩ :=
    run_discrete (rowsOf G) (initialPartition G).1 (initialPartition G).2 nonempty full
  have hcanonlab : (runColored G).canonlab = (initialPartition G).1 :=
    congrArg RunResult.canonlab hresult
  have hs := searchResult?_isSome G
  unfold searchResult? at hs
  cases e : Label.ofArray? n (runColored G).canonlab with
  | none => simp [e] at hs
  | some l =>
    refine ⟨l, by simp [canon, canonicalize, searchResult?, e], ?_⟩
    rw [← hcanonlab]
    exact Label.ofArray?_get e

/-- The serialized reference output with the canonical graph supplied by HexGraphIso. -/
theorem expected_canon_discrete {n k : Nat} (G : Colored n k)
    (nonempty : 0 < n) (full : (initialPartition G).2.length = n) :
    NautyVerified.Statement.expected G =
      (2 :: (initialPartition G).1.toList.map (fun (i : Nat) => (i : Int))) ++
      (3 :: (List.range n).map (fun (i : Nat) => (i : Int))) ++
      (4 :: (rowsOf (canon G)).toList.flatMap
        (NautyVerified.Statement.rowWords (NautyVerified.Statement.setwordsNeeded n))) ++
      [5, NautyVerified.Statement.asInt n, 0, 1, 0, 1, 0, 1, 0] := by
  obtain ⟨l, hcanon, hlabel⟩ := canon_label G nonempty full
  rw [hcanon]
  exact expected_discrete G l nonempty full (size_initialPartition G) hlabel

/-- An output bit at row i and column j reads the input bit at the
vertices named by the starting labelling. -/
theorem canon_adj_discrete {n k : Nat} (G : Colored n k)
    (nonempty : 0 < n) (full : (initialPartition G).2.length = n)
    (i j : Fin n) :
    (canon G).graph.adj i j =
      (rowsOf G)[(initialPartition G).1[i.val]!]!.mem (initialPartition G).1[j.val]! := by
  obtain ⟨l, hcanon, hlabel⟩ := canon_label G nonempty full
  rw [hcanon, Colored.adj_relabel, ← hlabel i.val i.isLt, ← hlabel j.val j.isLt,
    getElem!_rowsOf G (l.get i).isLt, mem_rowOf_lt G (l.get i).isLt (l.get j).isLt]

end NautyVerified.Optimization.DiscreteReference
