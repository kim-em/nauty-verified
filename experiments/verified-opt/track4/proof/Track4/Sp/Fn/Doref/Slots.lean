import Track4.Sp.Fn.Doref.Calls

/-!
# `doref`: the callees' stack slots and nautil.c's `workperm` pair

* `cells9`: the nine slots from `r - 176` as the return-address slot `vs 0`, three slots, the slot
  `vs 4` and the four locals: for `call nauty_zalloc` (`vs 4` the return address, `vs 1 … vs 3`
  its 24-byte reservation) and `call free` (`vs 4`).
* `XW cap p Y`: `workperm_sz` and `workperm` in front of `Y`; loads and stores of them in the body.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState

theorem cells9 (a : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 a vs 9 = cell 8 (cellAddr 8 a 0) (vs 0) ⋆
      (CellsAt 8 (cellAddr 8 a 1) (fun x => vs (1 + x)) 3 ⋆
      (cell 8 (cellAddr 8 a 4) (vs 4) ⋆ CellsAt 8 (cellAddr 8 a 5) (fun x => vs (5 + x)) 4)) := by
  have e0 : CellsAt 8 a vs 1 = cell 8 (cellAddr 8 a 0) (vs 0) := by
    rw [CellsAt, CellsAt, emp_sep]
  have e1 : CellsAt 8 a vs 9 =
      CellsAt 8 a vs 1 ⋆ CellsAt 8 (cellAddr 8 a 1) (fun x => vs (1 + x)) 8 :=
    CellsAt.append 8 a vs 1 8
  have e2 : CellsAt 8 (cellAddr 8 a 1) (fun x => vs (1 + x)) 8 = _ :=
    CellsAt.append 8 (cellAddr 8 a 1) (fun x => vs (1 + x)) 3 5
  rw [cellAddr_add, CellsAt.congr (n := 5) (ws := fun x => vs (4 + x))
    (fun i _ => by show vs (1 + (3 + i)) = vs (4 + i); rw [← Nat.add_assoc])] at e2
  have e3 : CellsAt 8 (cellAddr 8 a (1 + 3)) (fun x => vs (4 + x)) 5 = _ :=
    CellsAt.append 8 (cellAddr 8 a (1 + 3)) (fun x => vs (4 + x)) 1 4
  rw [cellAddr_add, CellsAt.congr (n := 4) (ws := fun x => vs (5 + x))
    (fun i _ => by show vs (4 + (1 + i)) = vs (5 + i); rw [← Nat.add_assoc])] at e3
  have e4 : CellsAt 8 (cellAddr 8 a (1 + 3)) (fun x => vs (4 + x)) 1 =
      cell 8 (cellAddr 8 a 4) (vs 4) := by
    rw [CellsAt, CellsAt, emp_sep, cellAddr_add]
  rw [e1, e0, e2, e3, e4, show 1 + 3 + 1 = 5 from rfl]

/-- nautil.c's statics, field by field. -/
theorem nautil_cells (b : NautilF → Int) :
    nautilR.At b = cell 4 0x43439c#64 (b .labelorg) ⋆ (cell 8 0x4343a0#64 (b .workpermSz) ⋆
      cell 8 0x4343a8#64 (b .workperm)) := by
  simp only [Region.At, Region.cells, nautilR, NautilF.all, List.map, sepList, sep_emp]
  rfl

/-- `workperm_sz` and `workperm` in front of `Y`. -/
abbrev XW (cap p : Int) (Y : Mem 64 → Prop) : Mem 64 → Prop :=
  cell 8 0x4343a0#64 cap ⋆ (cell 8 0x4343a8#64 p ⋆ Y)

section XW
variable {P : DP} {vs ws : Nat → Int} {Y : Mem 64 → Prop} {m : Mem 64} {cap p : Int}

theorem xw_cap_load (h : m =⋆ Body P vs ws (XW cap p Y)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 cap).At 0x4343a0#64) ⋆ F := by
  have h1 : m =⋆ XW cap p Y ⋆ rest P vs ws (XW cap p Y) 16 := body_get h 16 (by decide)
  rw [sep_assoc] at h1
  exact ⟨_, h1⟩

theorem xw_p_load (h : m =⋆ Body P vs ws (XW cap p Y)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 p).At 0x4343a8#64) ⋆ F := by
  have h1 : m =⋆ XW cap p Y ⋆ rest P vs ws (XW cap p Y) 16 := body_get h 16 (by decide)
  rw [sep_assoc, sep_comm_l, sep_assoc] at h1
  exact ⟨_, h1⟩

theorem xw_cap_store (h : m =⋆ Body P vs ws (XW cap p Y)) (v : Int) :
    m.storeInt 0x4343a0#64 8 v =⋆ Body P vs ws (XW v p Y) := by
  have h1 : m =⋆ XW cap p Y ⋆ rest P vs ws (XW cap p Y) 16 := body_get h 16 (by decide)
  rw [sep_assoc] at h1
  rw [body_split _ _ _ _ 16 (by decide), rest_X P vs ws (XW cap p Y)]
  show _ =⋆ XW v p Y ⋆ _
  rw [sep_assoc]
  exact Mem.storeInt_sep _ 8 _ _ m ⟨h1, Int.toBytes_length _ _⟩ v

theorem xw_p_store (h : m =⋆ Body P vs ws (XW cap p Y)) (v : Int) :
    m.storeInt 0x4343a8#64 8 v =⋆ Body P vs ws (XW cap v Y) := by
  have h1 : m =⋆ XW cap p Y ⋆ rest P vs ws (XW cap p Y) 16 := body_get h 16 (by decide)
  rw [sep_assoc, sep_comm_l, sep_assoc] at h1
  rw [body_split _ _ _ _ 16 (by decide), rest_X P vs ws (XW cap p Y)]
  show _ =⋆ XW cap v Y ⋆ _
  rw [sep_assoc, sep_comm_l, sep_assoc]
  exact Mem.storeInt_sep _ 8 _ _ m ⟨h1, Int.toBytes_length _ _⟩ v

end XW

end Track4.Sp.Fn.Doref
