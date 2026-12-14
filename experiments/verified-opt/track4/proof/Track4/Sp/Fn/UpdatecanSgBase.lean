import Track4.Sp.Fn.IsautomSg
import Track4.Sp.Fn.UpdatecanSgModel

/-!
# `updatecan_sg`: the memory

`updatecan_sg(g, canong, lab, samerows, m, n)` (nausparse.c, chunk 48 of the sparse ELF,
`0x409200`) has `isautom_sg`'s frame (six pushes, `sub $0x48`: `IsautomSg.BodyMem`): slots 0..4
hold `g->v`, `g->d`, `g->e`, `canong->e`, `canong->w`; 5..7 the spills around the calls; 9..14
the saved registers. `UX` is the rest of the body's memory: the graph (`VC`, `DC`, `EC`, `SgS`),
the store's struct (`CS`) and arrays (`vv`, `dv`, `ev`), `lab`, `work1` (`W`), nausparse.c's
statics `b`, and `Z`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (BodyMem CallMem Fr SgS VC DC EC rest_load rest_store sep_conv)

/-- The store's struct. -/
def CS (c : BitVec 64) (cl : SgLoc) (nde nv : Int) (lens : Nat → Int) : Mem 64 → Prop :=
  cell 8 c nde ⋆ (cell 8 (c + 8) (ptr cl.v) ⋆ (cell 4 (c + 16) nv ⋆ (Owned 4 (c + 20) ⋆
    (cell 8 (c + 24) (ptr cl.d) ⋆ (cell 8 (c + 32) (ptr cl.e) ⋆ (cell 8 (c + 40) 0 ⋆
    CellsAt 8 (c + 48) lens 4))))))

/-- The rest of the body's memory. -/
def UX {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (c : BitVec 64)
    (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (nde nv : Int) (lens vv dv ev : Nat → Int)
    (W : Mem 64 → Prop) (b : NausparseF → Int) (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (CS c cl nde nv lens ⋆
    (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ (CellsAt 4 cl.e ev G.neighbors.size ⋆
    (CellsAt 4 pl (arrInt lab) n ⋆ (W ⋆ (nausparseR.At b ⋆ Z))))))))))

section Loads
variable {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {n : Nat}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {c : BitVec 64} {cl : SgLoc}
  {pl : BitVec 64} {lab : Array Nat} {nde nv : Int} {lens vv dv ev : Nat → Int}
  {W : Mem 64 → Prop} {b : NausparseF → Int} {Z : Mem 64 → Prop}

theorem gv_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (G.offsets[i]! : Int)).At (cellAddr 8 L.v i)) ⋆ F := by
  unfold UX at h; have h1 := rest_load h
  have := CellsAt.load h1 hi
  exact this

theorem gd_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)).At
      (cellAddr 4 L.d i)) ⋆ F := by
  unfold UX at h; simp only [sep_comm_l _ (DC L G) _] at h
  have h1 := rest_load h
  have := CellsAt.load h1 hi
  exact this

theorem ge_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {j : Nat} (hj : j < G.neighbors.size) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)).At
      (cellAddr 4 L.e j)) ⋆ F := by
  unfold UX at h; simp only [sep_comm_l _ (EC L G) _] at h
  have h1 := rest_load h
  have := CellsAt.load h1 hj
  exact this

theorem lab_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt lab i)).At (cellAddr 4 pl i)) ⋆ F := by
  unfold UX at h; simp only [sep_comm_l _ (CellsAt 4 pl (arrInt lab) n) _] at h
  have h1 := rest_load h
  have := CellsAt.load h1 hi
  exact this

theorem cv_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vv i)).At (cellAddr 8 cl.v i)) ⋆ F := by
  unfold UX at h; simp only [sep_comm_l _ (CellsAt 8 cl.v vv n) _] at h
  have h1 := rest_load h
  have := CellsAt.load h1 hi
  exact this

theorem cd_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (dv i)).At (cellAddr 4 cl.d i)) ⋆ F := by
  unfold UX at h; simp only [sep_comm_l _ (CellsAt 4 cl.d dv n) _] at h
  have h1 := rest_load h
  have := CellsAt.load h1 hi
  exact this

theorem w_load {p : BitVec 64} {w : Nat → Int} {cap : Nat}
    (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p w cap) b Z))
    {i : Nat} (hi : i < cap) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (w i)).At (cellAddr 4 p i)) ⋆ F := by
  unfold UX at h; simp only [sep_comm_l _ (CellsAt 4 p w cap) _] at h
  have h1 := rest_load h
  have := CellsAt.load h1 hi
  exact this

theorem ns_load' (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    (f : NausparseF) : ∃ F, m =⋆ Eq ((Int.toBytes 8 (b f)).At (nausparseR.addr f)) ⋆ F := by
  unfold UX at h; simp only [sep_comm_l _ (nausparseR.At b) _] at h
  exact ⟨_, nausparseR.load (rest_load h) f⟩

theorem sgv_load' (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.v)).At (sg + 8)) ⋆ F := by
  unfold UX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 8) (ptr L.v)) _] at h
  exact ⟨_, rest_load h⟩

theorem sgd_load' (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.d)).At (sg + 24)) ⋆ F := by
  unfold UX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 24) (ptr L.d)) _] at h
  exact ⟨_, rest_load h⟩

theorem sge_load' (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.e)).At (sg + 32)) ⋆ F := by
  unfold UX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 32) (ptr L.e)) _] at h
  exact ⟨_, rest_load h⟩

theorem sgw_load' (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 0).At (sg + 40)) ⋆ F := by
  unfold UX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 40) 0) _] at h
  exact ⟨_, rest_load h⟩

theorem sgn_load' (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (G.neighbors.size : Int)).At sg) ⋆ F := by
  unfold UX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 sg (G.neighbors.size : Int)) _] at h
  exact ⟨_, rest_load h⟩

theorem csv_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr cl.v)).At (c + 8)) ⋆ F := by
  unfold UX CS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (c + 8) (ptr cl.v)) _] at h
  exact ⟨_, rest_load h⟩

theorem csd_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr cl.d)).At (c + 24)) ⋆ F := by
  unfold UX CS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (c + 24) (ptr cl.d)) _] at h
  exact ⟨_, rest_load h⟩

theorem cse_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr cl.e)).At (c + 32)) ⋆ F := by
  unfold UX CS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (c + 32) (ptr cl.e)) _] at h
  exact ⟨_, rest_load h⟩

theorem csw_load (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 0).At (c + 40)) ⋆ F := by
  unfold UX CS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (c + 40) 0) _] at h
  exact ⟨_, rest_load h⟩

theorem cv_store (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < n) (v : Int) :
    m.storeInt (cellAddr 8 cl.v i) 8 v =⋆
      BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens (upd vv i v) dv ev W b Z) := by
  unfold UX at h ⊢
  simp only [sep_comm_l _ (CellsAt 8 cl.v vv n) _] at h
  simp only [sep_comm_l _ (CellsAt 8 cl.v (upd vv i v) n) _]
  exact rest_store h fun _ hF => CellsAt.store hF hi v

theorem cd_store (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < n) (v : Int) :
    m.storeInt (cellAddr 4 cl.d i) 4 v =⋆
      BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv (upd dv i v) ev W b Z) := by
  unfold UX at h ⊢
  simp only [sep_comm_l _ (CellsAt 4 cl.d dv n) _] at h
  simp only [sep_comm_l _ (CellsAt 4 cl.d (upd dv i v) n) _]
  exact rest_store h fun _ hF => CellsAt.store hF hi v

theorem ce_store (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    {i : Nat} (hi : i < G.neighbors.size) (v : Int) :
    m.storeInt (cellAddr 4 cl.e i) 4 v =⋆
      BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv (upd ev i v) W b Z) := by
  unfold UX at h ⊢
  simp only [sep_comm_l _ (CellsAt 4 cl.e ev G.neighbors.size) _] at h
  simp only [sep_comm_l _ (CellsAt 4 cl.e (upd ev i v) G.neighbors.size) _]
  exact rest_store h fun _ hF => CellsAt.store hF hi v

theorem w_store {p : BitVec 64} {w : Nat → Int} {cap : Nat}
    (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p w cap) b Z))
    {i : Nat} (hi : i < cap) (v : Int) :
    m.storeInt (cellAddr 4 p i) 4 v =⋆
      BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p (upd w i v) cap) b Z) := by
  unfold UX at h ⊢
  simp only [sep_comm_l _ (CellsAt 4 p w cap) _] at h
  simp only [sep_comm_l _ (CellsAt 4 p (upd w i v) cap) _]
  exact rest_store h fun _ hF => CellsAt.store hF hi v

theorem ns_store' (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    (f : NausparseF) (v : Int) :
    m.storeInt (nausparseR.addr f) 8 v =⋆
      BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W (setF b f v) Z) := by
  unfold UX at h ⊢
  simp only [sep_comm_l _ (nausparseR.At b) _] at h
  simp only [sep_comm_l _ (nausparseR.At (setF b f v)) _]
  exact rest_store h fun _ hF => nausparseR.store hF f v

theorem nde_store (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    (v : Int) :
    m.storeInt c 8 v =⋆ BodyMem r vs ra (UX G sg L c cl pl lab v nv lens vv dv ev W b Z) := by
  unfold UX CS at h ⊢
  simp only [sep_assoc, sep_comm_l _ (cell 8 c nde) _] at h
  simp only [sep_assoc, sep_comm_l _ (cell 8 c v) _]
  exact rest_store h fun _ hF => Mem.storeInt_sep _ 8 _ _ m ⟨hF, Int.toBytes_length _ _⟩ v

theorem nv_store (h : m =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    (v : Int) :
    m.storeInt (c + 16) 4 v =⋆ BodyMem r vs ra (UX G sg L c cl pl lab nde v lens vv dv ev W b Z) := by
  unfold UX CS at h ⊢
  simp only [sep_assoc, sep_comm_l _ (cell 4 (c + 16) nv) _] at h
  simp only [sep_assoc, sep_comm_l _ (cell 4 (c + 16) v) _]
  exact rest_store h fun _ hF => Mem.storeInt_sep _ 4 _ _ m ⟨hF, Int.toBytes_length _ _⟩ v

end Loads

end Track4.Sp.Fn.UpdatecanSg
