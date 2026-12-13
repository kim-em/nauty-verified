import Track4.Sp.Fn.Harness.MainQ
import NautyVerified.Spec.SparseInfRun
import HexGraphIso.Nauty.Sparse.Result
import HexGraphIso.Nauty.Sparse.Orbits
import HexGraphIso.Nauty.Sparse.GeneratedRoot

/-!
# The sparse `main` (chunk 0): what the output section writes is `expectedSparse G`

`out_allS`: the generators the root node emitted, then `midOutS` (tags 2, 3, 4) read off the
root's canonical labelling, orbits and the canonical store's arrays (`CanonRowsI` of the
final `updatecan`), then tag 5 and `statOutS` of the root's statistics, are
`expectedSparse G`. The pure arguments are copied from the Clight development
(`NautyVerified/Proofs/Sparsenauty/{Nauty,Spec}.lean`, `Proofs/SparseHarness/{Tail,Rows}.lean`,
`Statement/SparseOf.lean`), which is CompCert-dependent and cannot be imported.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainDefs (i32 i64)
open Track4.Sp.Search (emWords gensWords genWords added ctxOf)
open Track4.SparseDispatch (CanonRowsI baseRows)
open NautyVerified.Statement (maxN expectedSparse sparseOutput sparseRow asInt asLong)
open NautyVerified.Spec.SearchInf (twG phi nautyInfinity sparse_node_inf)

/-! ## Machine integers of small values -/

theorem i32_natS (v : Nat) : i32 (v : Int) = asInt v := by
  simp only [i32, asInt, BitVec.ofInt_natCast]

theorem i64_natS (v : Nat) : i64 (v : Int) = asLong v := by
  simp only [i64, asLong, BitVec.ofInt_natCast]

theorem i32_small {v : Nat} (h : v < 2 ^ 31) : i32 (v : Int) = v := by
  simp only [i32]
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem range_map_i32S {a : Array Nat} {n : Nat} (h : a.size = n) (hs : ∀ j < n, a[j]! < 2 ^ 31) :
    (List.range n).map (fun j => i32 (arrInt a j)) = a.toList.map (fun (i : Nat) => (i : Int)) := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, arrInt]
  have := hs i hi
  rw [getElem!_pos a i (by omega)] at this ⊢
  exact i32_small this

/-! ## The root node is HexGraphIso's run -/

/-- The root node's state is `runState`'s, up to `ptn` and `firsttc`. -/
theorem rootRes_tw {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n)
    (hmax : n ≤ maxN) : ∃ t', (rootRes G).2 = twG (phi (n + 2) nautyInfinity) t'
      (Hex.GraphIso.Nauty.Sparse.runState (.ofGraph G.graph) (rootPart G).1 (rootPart G).2).2 := by
  have hn : n + 2 < nautyInfinity := by
    have : maxN = 65536 := rfl
    show n + 2 < 2000000002; omega
  have hf : nodeFuel n 1 = n + 2 := by simp only [nodeFuel]; omega
  obtain ⟨t', h⟩ := sparse_node_inf G hn0 hn
  refine ⟨t', ?_⟩
  unfold Hex.GraphIso.Nauty.Sparse.runState
  rw [ite_eq_right (by simp; omega)]
  simp only [rootRes, hexNode, Track4.SparseDispatch.hexNodeS, hf]
  exact congrArg Prod.snd h

/-- `runColored` is `runState`'s state, finished. -/
theorem runColored_eqS {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) :
    Hex.GraphIso.Nauty.Sparse.runColored G = Hex.GraphIso.Nauty.Sparse.finish (.ofGraph G.graph)
      (Hex.GraphIso.Nauty.Sparse.runState (.ofGraph G.graph) (rootPart G).1 (rootPart G).2).2 :=
  rfl

/-- The fields of the root's state that `main` writes are `runColored G`'s. -/
structure SameRootS {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (rs : Search n) : Prop where
  canonlab : rs.canonlab = (Hex.GraphIso.Nauty.Sparse.runColored G).canonlab
  orbits : rs.orbits = (Hex.GraphIso.Nauty.Sparse.runColored G).orbits
  rows : Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph G.graph) rs.canong.toRows rs.canonlab
    rs.samerows = (Hex.GraphIso.Nauty.Sparse.runColored G).canong.toRows
  emitted : rs.emitted = (Hex.GraphIso.Nauty.Sparse.runColored G).emitted
  numorbits : rs.numorbits = (Hex.GraphIso.Nauty.Sparse.runColored G).numorbits
  numgenerators : rs.numgenerators = (Hex.GraphIso.Nauty.Sparse.runColored G).numgenerators
  numnodes : rs.numnodes = (Hex.GraphIso.Nauty.Sparse.runColored G).numnodes
  numbadleaves : rs.numbadleaves = (Hex.GraphIso.Nauty.Sparse.runColored G).numbadleaves
  maxlevel : rs.maxlevel = (Hex.GraphIso.Nauty.Sparse.runColored G).maxlevel
  tctotal : rs.tctotal = (Hex.GraphIso.Nauty.Sparse.runColored G).tctotal
  canupdates : rs.canupdates = (Hex.GraphIso.Nauty.Sparse.runColored G).canupdates

theorem sameRootS {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n)
    (hmax : n ≤ maxN) : SameRootS G (rootRes G).2 := by
  obtain ⟨t', h⟩ := rootRes_tw G hn0 hmax
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The generators -/

theorem genWords_eqS {n : Nat} {γ : Array Nat} (hs : γ.size = n) :
    genWords γ n = 1 :: γ.toList.map (fun (i : Nat) => (i : Int)) := by
  simp only [genWords, List.cons.injEq, true_and]
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    have hi : i < γ.size := by simpa [hs] using h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos γ i hi]

theorem gensWords_sizedS {n : Nat} (l : List (Array Nat)) (hl : ∀ γ ∈ l, γ.size = n) :
    gensWords l n = l.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [gensWords, List.flatMap_cons] at ih ⊢
    rw [ih (fun γ h => hl γ (List.mem_cons_of_mem _ h)), genWords_eqS (hl g List.mem_cons_self)]

/-- The words of `runColored G`'s emitted generators are `expectedSparse`'s first block. -/
theorem gensWords_emittedS {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) :
    gensWords (Hex.GraphIso.Nauty.Sparse.runColored G).emitted.toList n =
      (Hex.GraphIso.Nauty.Sparse.runColored G).emitted.toList.flatMap
        (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) := by
  refine gensWords_sizedS _ fun γ hγ => ?_
  rw [← Hex.GraphIso.Nauty.Sparse.emittedGenerators_raw G] at hγ
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hγ
  simp

/-- At the root, `emWords` is the words of HexGraphIso's emitted generators. -/
theorem emWords_rootS {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n)
    (hmax : n ≤ maxN) :
    emWords (ctxOf G) true 1 (rootCells G) (rootSt G) =
      gensWords (Hex.GraphIso.Nauty.Sparse.runColored G).emitted.toList n := by
  rw [emWords]
  simp only [added]
  rw [show (rootSt G).emitted = #[] from rfl, Array.size_empty, List.drop_zero]
  exact congrArg (gensWords · n) (congrArg Array.toList (sameRootS G hn0 hmax).emitted)

/-! ## The rows -/

/-- Offsets increase along the stored rows. -/
theorem offs_monoS {n : Nat} {R : Hex.GraphIso.Nauty.Sparse.Rows n} {sr : Nat}
    {vv dv ev : Nat → Int} (h : CanonRowsI R sr vv dv ev) {a : Nat} :
    ∀ {b : Nat}, a ≤ b → b ≤ sr → R.offsets[a]! ≤ R.offsets[b]!
  | 0, hab, _ => by rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
  | b + 1, hab, hb => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · exact Nat.le_trans (offs_monoS h (by omega) (by omega)) (h.mono b (by omega))
    · rw [show a = b + 1 by omega]; exact Nat.le_refl _

/-- An extracted range of an array, entry by entry. -/
theorem extract_toListS {a : Array Nat} {s t : Nat} (h : t ≤ a.size) :
    (a.extract s t).toList = (List.range (t - s)).map (fun j => a[s + j]!) := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [Array.getElem_toList, Array.getElem_extract, List.getElem_map, List.getElem_range]
  rw [getElem!_pos a (s + j) (by simp at h1; omega)]

/-- Row `i` as the rows loop writes it is `sparseRow`. -/
theorem rowOutS_eq {n : Nat} {R : Hex.GraphIso.Nauty.Sparse.Rows n} {vv dv ev : Nat → Int}
    (h : CanonRowsI R n vv dv ev) (hn : 0 < n) (hn' : n < 2 ^ 31) {i : Nat} (hi : i < n) :
    rowOutS vv dv ev i = sparseRow R i := by
  have hb : baseRows R n = R.offsets[n]! := by simp [baseRows]; omega
  have hm := h.mono i hi
  have hle : R.offsets[i + 1]! ≤ R.offsets[n]! := offs_monoS h (by omega) (le_refl n)
  have hsz : R.offsets[i + 1]! ≤ R.neighbors.size := by have := h.base_le; omega
  have hdeg : R.degree i = R.offsets[i + 1]! - R.offsets[i]! := rfl
  have hd := h.deg i hi
  simp only [rowOutS, sparseRow, extract_toListS hsz, List.map_map, h.d i hi, h.v i hi,
    Int.toNat_natCast, i32_small (show R.degree i < 2 ^ 31 by omega), List.cons.injEq, true_and]
  rw [← hdeg]
  apply List.map_congr_left
  intro j hj
  have hj' : j < R.degree i := List.mem_range.mp hj
  have hj2 : R.offsets[i]! + j < baseRows R n := by omega
  simp only [Function.comp, h.e _ hj2]
  exact i32_small (by have := h.small _ hj2; omega)

theorem rows_outS {n : Nat} {R : Hex.GraphIso.Nauty.Sparse.Rows n} {vv dv ev : Nat → Int}
    (h : CanonRowsI R n vv dv ev) (hn : 0 < n) (hn' : n < 2 ^ 31) :
    (List.range n).flatMap (rowOutS vv dv ev) = (List.range n).flatMap (sparseRow R) := by
  unfold List.flatMap
  rw [List.map_congr_left fun i hi => rowOutS_eq h hn hn' (List.mem_range.mp hi)]

/-! ## Everything written -/

/-- **Everything the sparse `main` writes is `expectedSparse G`**: the generators the root node
emitted, then `midOutS` read off the root's labelling, orbits and the canonical store's arrays
(the final `updatecan` on all `n` rows), then the statistics. -/
theorem out_allS {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (vv dv ev : Nat → Int) (fr : StatsF → Int)
    (hR : CanonRowsI (Hex.GraphIso.Nauty.Sparse.updatecan (.ofGraph G.graph)
      (rootRes G).2.canong.toRows (rootRes G).2.canonlab (rootRes G).2.samerows) n vv dv ev) :
    [] ++ decimalLines (emWords (ctxOf G) true 1 (rootCells G) (rootSt G)) ++
      decimalLines (midOutS n (arrInt (rootRes G).2.canonlab) (arrInt (rootRes G).2.orbits)
        vv dv ev) ++
      decimalLines (5 :: statOutS (statsOf (rootRes G).2 false fr)) =
    decimalLines (expectedSparse G) := by
  have hS := sameRootS G hn hmax
  have hn' : n < 2 ^ 31 := by have : maxN = 65536 := rfl; omega
  -- the canonical labelling
  have hlab : (List.range n).map (fun i => i32 (arrInt (rootRes G).2.canonlab i)) =
      (Hex.GraphIso.Nauty.Sparse.runColored G).canonlab.toList.map (fun (i : Nat) => (i : Int)) := by
    rw [hS.canonlab]
    refine range_map_i32S (Hex.GraphIso.Nauty.Sparse.canonlab_size G) fun j hj => ?_
    have := Hex.GraphIso.Nauty.cellsReach_lt (Hex.GraphIso.Nauty.Sparse.canonlab_cellsReach G) j hj
    omega
  -- the orbits
  have horb := Hex.GraphIso.Nauty.Sparse.runColored_orbits G
  have hob : (List.range n).map (fun i => i32 (arrInt (rootRes G).2.orbits i)) =
      (Hex.GraphIso.Nauty.Sparse.runColored G).orbits.toList.map (fun (i : Nat) => (i : Int)) := by
    rw [hS.orbits]
    refine range_map_i32S horb.1 fun j hj => ?_
    have := (horb.2 j hj).1
    omega
  -- the rows
  rw [hS.rows] at hR
  have hrows := rows_outS hR hn hn'
  rw [emWords_rootS G hn hmax, gensWords_emittedS, expectedSparse, sparseOutput]
  simp only [midOutS, statOutS, statsOf, hlab, hob, hrows, i32_natS, i64_natS, hS.numorbits,
    hS.numgenerators, hS.numnodes, hS.numbadleaves, hS.maxlevel, hS.tctotal, hS.canupdates,
    decimalLines, List.flatMap_append, List.nil_append, List.append_assoc, Bool.false_eq_true,
    ite_false]
  rfl

end Track4.Sp.Fn.Harness.Main
