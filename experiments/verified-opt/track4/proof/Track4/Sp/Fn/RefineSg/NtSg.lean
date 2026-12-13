import Track4.Sp.Fn.RefineSg.Body

/-!
# `refine_sg`: loads from the graph (`SgAt`, item 17 of `Body`)

`sg_bounds`; `sgv_ld`/`sgd_ld`/`sge_ld`: `v[i]`, `d[i]`, `e[j]`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (Graph)

/-- `SgAt`'s struct cells. -/
def SgS' {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8) (ptr L.v) ⋆ cell 4 (sg + 16) n ⋆
    Owned 4 (sg + 20) ⋆ cell 8 (sg + 24) (ptr L.d) ⋆ cell 8 (sg + 32) (ptr L.e) ⋆
    cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48)

theorem sgAt_cells {n : Nat} {sg : BitVec 64} {L : SgLoc} {G : Hex.SparseGraph n} {m : Mem 64}
    (h : SgAt sg L G m) :
    (CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      (CellsAt 4 L.d (fun i => ((Graph.ofGraph G).degree i : Int)) n ⋆
      (CellsAt 4 L.e (fun j => ((Graph.ofGraph G).neighbor j : Int)) G.neighbors.size ⋆
        SgS' sg L G))) m := by
  have h2 := h.2
  have e : (cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8) (ptr L.v) ⋆ cell 4 (sg + 16) n ⋆
      Owned 4 (sg + 20) ⋆ cell 8 (sg + 24) (ptr L.d) ⋆ cell 8 (sg + 32) (ptr L.e) ⋆
      cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
      CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      CellsAt 4 L.d (fun i => ((Graph.ofGraph G).degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => ((Graph.ofGraph G).neighbor j : Int)) G.neighbors.size) =
      (CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      (CellsAt 4 L.d (fun i => ((Graph.ofGraph G).degree i : Int)) n ⋆
      (CellsAt 4 L.e (fun j => ((Graph.ofGraph G).neighbor j : Int)) G.neighbors.size ⋆
        SgS' sg L G))) := by
    unfold SgS'; ac_rfl
  rw [e] at h2; exact h2

section
variable {P : RP} {V : BV} {m : Mem 64}

theorem sg_bounds (h : m =⋆ Body P V) : SgBounds P.sg P.L P.n P.G.neighbors.size := by
  obtain ⟨a, b, -, -, ha, -⟩ := body_get h 17 (by decide)
  exact ha.1

theorem sg_cells (h : m =⋆ Body P V) :
    m =⋆ CellsAt 8 P.L.v (fun i => (P.G.offsets[i]! : Int)) P.n ⋆
      (CellsAt 4 P.L.d (fun i => ((Graph.ofGraph P.G).degree i : Int)) P.n ⋆
      (CellsAt 4 P.L.e (fun j => ((Graph.ofGraph P.G).neighbor j : Int)) P.G.neighbors.size ⋆
        (SgS' P.sg P.L P.G ⋆ rest P V 17))) := by
  have := sep_mono (fun _ h => sgAt_cells h) (fun _ h => h) (body_get h 17 (by decide))
  simp only [sep_assoc] at this
  exact this

theorem sgv_ld (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (P.G.offsets[i]! : Int)).At (cellAddr 8 P.L.v i)) ⋆ F := by
  have h1 := sg_cells h
  generalize CellsAt 4 P.L.d _ P.n ⋆ _ = R at h1
  exact CellsAt.load (vs := fun i => (P.G.offsets[i]! : Int)) h1 hi

theorem sgd_ld (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Graph.ofGraph P.G).degree i : Int)).At (cellAddr 4 P.L.d i)) ⋆ F := by
  have h1 := sg_cells h
  rw [sep_comm_l (CellsAt 8 _ _ _)] at h1
  generalize CellsAt 8 P.L.v _ P.n ⋆ _ = R at h1
  exact CellsAt.load (vs := fun i => ((Graph.ofGraph P.G).degree i : Int)) h1 hi

theorem sge_ld (h : m =⋆ Body P V) {j : Nat} (hj : j < P.G.neighbors.size) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Graph.ofGraph P.G).neighbor j : Int)).At (cellAddr 4 P.L.e j)) ⋆ F := by
  have h1 := sg_cells h
  generalize SgS' P.sg P.L P.G ⋆ rest P V 17 = R at h1
  exact CellsAt.load₃ (vs := fun j => ((Graph.ofGraph P.G).neighbor j : Int)) h1 hj

end
end Track4.Sp.Fn.RefineSg
