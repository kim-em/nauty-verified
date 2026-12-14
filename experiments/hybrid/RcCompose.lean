import CellsAsm
import TrivAsm
import RcStep

/-!
# `refine_core` with its callees in one executable

`rcProgram` (generated, `RcPrograms`) is `refine_core` followed by the bytes up to
`refine_cells` (`gapCells`, never executed), `refine_cells`, the padding `gapTriv` and
`refine_trivial`, contiguous as linked. Every theorem holds for every well-formed layout of
it. The layouts of the callees are the ones it induces (`cellsLayout`, `trivLayout`), so the
callees' native contracts `CellsAsm.cells_native` and `TrivAsm.triv_native`, which hold for
every layout, apply to them. Kraken's `Eventually.append_left` and `append_right` carry each
callee's runs over to `rcProgram` (`cells_lift`, `triv_lift`), and the labels `refine_cells`
and `refine_trivial` that `refine_core`'s `call`s name resolve to the callees' entries
(`label_cells`, `label_triv`).
-/

namespace NautyVerified.Hybrid.RcAsm

open Kraken (WellFormedLayout Layout)

set_option linter.deprecated false
set_option maxRecDepth 100000

/-- The program after `refine_core`. -/
abbrev restCore : Program := gapCells ++ (cellsProgram ++ (gapTriv ++ trivProgram))
/-- The program after `refine_cells`. -/
abbrev restCells : Program := gapTriv ++ trivProgram

theorem rest_core_bound : Program.usedLabels restCore ⊆ Kraken.Program.labels restCore := by
  decide +kernel
theorem rest_gap_bound :
    Program.usedLabels (cellsProgram ++ restCells) ⊆ Kraken.Program.labels (cellsProgram ++ restCells) := by
  decide +kernel
theorem rest_cells_bound : Program.usedLabels restCells ⊆ Kraken.Program.labels restCells := by
  decide +kernel
theorem cells_bound : Program.usedLabels cellsProgram ⊆ Kraken.Program.labels cellsProgram := by
  decide +kernel
theorem triv_bound : Program.usedLabels trivProgram ⊆ Kraken.Program.labels trivProgram := by
  decide +kernel

variable [l : WellFormedLayout rc]

/-- The layout `rcProgram`'s layout induces on what follows `refine_core`. -/
@[reducible] def restLayout : WellFormedLayout restCore :=
  @WellFormedLayout.drop _ _ coreProgram restCore l
/-- ... on `refine_cells` and what follows it. -/
@[reducible] def cellsRestLayout : WellFormedLayout (cellsProgram ++ restCells) :=
  @WellFormedLayout.drop _ _ gapCells (cellsProgram ++ restCells) restLayout
/-- The layout of `refine_cells` inside `rcProgram`. -/
@[reducible] def cellsLayout : WellFormedLayout cellsProgram :=
  @WellFormedLayout.take _ _ cellsProgram restCells cellsRestLayout
/-- ... on the padding and `refine_trivial`. -/
@[reducible] def trivRestLayout : WellFormedLayout restCells :=
  @WellFormedLayout.drop _ _ cellsProgram restCells cellsRestLayout
/-- The layout of `refine_trivial` inside `rcProgram`. -/
@[reducible] def trivLayout : WellFormedLayout trivProgram :=
  @WellFormedLayout.drop _ _ gapTriv trivProgram trivRestLayout

/-- `refine_cells`, as placed by `rcProgram`'s layout. -/
abbrev cellsExe : Executable := @Kraken.Program.toExecutable _ _ cellsProgram cellsLayout.toLayout
/-- `refine_trivial`, as placed by `rcProgram`'s layout. -/
abbrev trivExe : Executable := @Kraken.Program.toExecutable _ _ trivProgram trivLayout.toLayout

/-- A run of `refine_cells` is a run of `rcProgram`. -/
theorem cells_lift {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 cellsExe) post s) : Eventually (step1 rc.toExecutable) post s :=
  @Eventually.append_right coreProgram restCore l rest_core_bound post s <|
    @Eventually.append_right gapCells (cellsProgram ++ restCells) restLayout rest_gap_bound post s <|
      @Eventually.append_left cellsProgram restCells cellsRestLayout cells_bound post s h

/-- A run of `refine_trivial` is a run of `rcProgram`. -/
theorem triv_lift {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 trivExe) post s) : Eventually (step1 rc.toExecutable) post s :=
  @Eventually.append_right coreProgram restCore l rest_core_bound post s <|
    @Eventually.append_right gapCells (cellsProgram ++ restCells) restLayout rest_gap_bound post s <|
      @Eventually.append_right cellsProgram restCells cellsRestLayout rest_cells_bound post s <|
        @Eventually.append_right gapTriv trivProgram trivRestLayout triv_bound post s h

/-- The native contract of `refine_cells` at its place in `rcProgram`. -/
theorem cells_native_rc : CellsAsm.CellsNative cellsExe := @CellsAsm.cells_native cellsLayout

/-- The native contract of `refine_trivial` at its place in `rcProgram`. -/
theorem triv_native_rc : TrivAsm.TrivNative trivExe := @TrivAsm.triv_native trivLayout

/-! ## Entry addresses -/

omit l in
/-- In `p₁ ++ p₂`, the address of `p₂`'s directive `i` is its address under the layout
    induced on `p₂`. -/
theorem addrOf_append' {p₁ p₂ : Program} [lp : Layout (p₁ ++ p₂)] {i : Nat} (hi : i < p₂.length) :
    (p₁ ++ p₂).toExecutable.addrOf (p₁.length + i) =
      (@Kraken.Program.toExecutable _ _ p₂ (lp.drop p₁)).addrOf i := by
  have hw := @Kraken.Program.toExecutable_append_withAddresses _ _ p₁ p₂ lp
  have hl : (@Kraken.Program.toExecutable _ _ p₁ (lp.take p₁)).withAddresses.length = p₁.length := by
    have := congrArg List.length (Kraken.Executable.withAddresses_map_snd
      (@Kraken.Program.toExecutable _ _ p₁ (lp.take p₁)).program (lp.take p₁).start)
    simp only [List.length_map] at this
    simpa [Layout.apply] using this
  have h1 := Kraken.Executable.getElem?_withAddresses_eq (p₁ ++ p₂).toExecutable (p₁.length + i)
  have h2 := Kraken.Executable.getElem?_withAddresses_eq
    (@Kraken.Program.toExecutable _ _ p₂ (lp.drop p₁)) i
  rw [hw, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left] at h1
  rw [h1] at h2
  simp only [Kraken.Layout.apply_getElem?, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at h2
  exact congrArg Kraken.Addressable.addr h2

omit l in
/-- `addrOf_append` for well-formed layouts, with the induced `WellFormedLayout.drop`. -/
theorem addrOf_append {p₁ p₂ : Program} [lp : WellFormedLayout (p₁ ++ p₂)] {i : Nat} (hi : i < p₂.length) :
    (p₁ ++ p₂).toExecutable.addrOf (p₁.length + i) =
      (@Kraken.Program.toExecutable _ _ p₂ (WellFormedLayout.drop p₁).toLayout).addrOf i :=
  addrOf_append' hi

omit l in
/-- The layout `WellFormedLayout.take` induces starts where the whole program does. -/
theorem addrOf_take {p₁ p₂ : Program} [lp : WellFormedLayout (p₁ ++ p₂)] :
    (@Kraken.Program.toExecutable _ _ p₁ (WellFormedLayout.take p₁ (p₂ := p₂)).toLayout).addrOf 0 =
      (p₁ ++ p₂).toExecutable.addrOf 0 := by
  rw [Kraken.Executable.addrOf_zero, Kraken.Executable.addrOf_zero]
  rfl

omit l in
theorem find_cells : rc.findIdx? (·.isLabel "refine_cells") =
    some (coreProgram.length + (gapCells.length + 0)) := by
  decide +kernel

omit l in
theorem find_triv : rc.findIdx? (·.isLabel "refine_trivial") =
    some (coreProgram.length + (gapCells.length + (cellsProgram.length + (gapTriv.length + 0)))) := by
  decide +kernel

/-- `refine_core`'s `call refine_cells` reaches the entry of `refine_cells`. -/
theorem label_cells : @Kraken.Labels.label? rc.toExecutable.labels "refine_cells" = some (cellsExe.addrOf 0) := by
  have e1 := @addrOf_append coreProgram restCore l (gapCells.length + 0) (by decide +kernel)
  have e2 := @addrOf_append gapCells (cellsProgram ++ restCells) restLayout 0 (by decide +kernel)
  have e3 := @addrOf_take cellsProgram restCells cellsRestLayout
  exact (Kraken.label?_eq_some_addrOf find_cells).trans (congrArg some ((e1.trans e2).trans e3.symm))

/-- `refine_core`'s `call refine_trivial` reaches the entry of `refine_trivial`. -/
theorem label_triv : @Kraken.Labels.label? rc.toExecutable.labels "refine_trivial" = some (trivExe.addrOf 0) := by
  have e1 := @addrOf_append coreProgram restCore l
    (gapCells.length + (cellsProgram.length + (gapTriv.length + 0))) (by decide +kernel)
  have e2 := @addrOf_append gapCells (cellsProgram ++ restCells) restLayout
    (cellsProgram.length + (gapTriv.length + 0)) (by decide +kernel)
  have e3 := @addrOf_append cellsProgram restCells cellsRestLayout (gapTriv.length + 0) (by decide +kernel)
  have e4 := @addrOf_append gapTriv trivProgram trivRestLayout 0 (by decide +kernel)
  exact (Kraken.label?_eq_some_addrOf find_triv).trans (congrArg some (((e1.trans e2).trans e3).trans e4))

end NautyVerified.Hybrid.RcAsm
