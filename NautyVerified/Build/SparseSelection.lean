import NautyVerified.Build.SparseCompile

namespace NautyVerified.Build

open Lean CompCert4Lean Backend Common.AST Common.Switch Foundation.Numbers.Rocq.Coq

namespace sparseCminorSel

deriving instance ToExpr for X86.Op.condition
deriving instance ToExpr for X86.Op.addressing
deriving instance ToExpr for X86.Op.operation
deriving instance ToExpr for CminorSel.expr, CminorSel.exprlist, CminorSel.condexpr
deriving instance ToExpr for CminorSel.exitexpr
deriving instance ToExpr for builtin_arg
deriving instance ToExpr for builtin_res
deriving instance ToExpr for Sum
deriving instance ToExpr for CminorSel.stmt
deriving instance ToExpr for CminorSel.function
instance : ToExpr CminorSel.fundef := inferInstanceAs (ToExpr (Common.AST.fundef CminorSel.function))

set_option maxRecDepth 100000 in
run_cmd
  let .OK p := Selection.sel_program config (Prototype.selectionFor config) sparseCminor
    | throwError "instruction selection failed for the sparse harness"
  Source.emitDefs (← getCurrNamespace) `global `defs (Source.nameLookup Source.sparse.names) p.prog_defs

-- processnode switches on cases 0 through 4. Compute the hash-table-based
-- switch heuristic once with a proof, so the kernel can reduce the whole pass.
private def cases : List (Z × Nat) :=
  (List.range 5).map fun i => (ZArith.BinInt.Z.of_nat i, i)

private def tree : comptree :=
  let z := ZArith.BinInt.Z.of_nat
  .CTiflt (z 2) (.CTifeq (z 0) 0 (.CTaction 1))
    (.CTifeq (z 2) 2 (.CTifeq (z 3) 3 (.CTifeq (z 4) 4 (.CTaction 5))))

private theorem tree_eq : Prototype.compileSwitch Lib.Integers.Int.modulus 5 cases = tree := by cbv

private def checkedSwitch (m : Z) (d : Nat) (cs : table) : comptree :=
  if m = Lib.Integers.Int.modulus ∧ d = 5 ∧ (show List (Z × Nat) from cs) = cases
  then tree else Prototype.compileSwitch m d cs

private def selector : Selection.SelectionOracle :=
  { Prototype.selectionFor config with compileSwitch := checkedSwitch }

private theorem selector_eq : selector = Prototype.selectionFor config := by
  have h : checkedSwitch = Prototype.compileSwitch := by
    funext m d cs
    unfold checkedSwitch
    split
    · next h => obtain ⟨rfl, rfl, rfl⟩ := h; exact tree_eq.symm
    · rfl
  unfold selector
  rw [h]
  rfl

end sparseCminorSel

/-- The selected instructions for the linked sparse harness. -/
def sparseCminorSel : CminorSel.program :=
  ⟨sparseCminorSel.defs, sparseCminor.prog_public, sparseCminor.prog_main⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
kernel_rfl sparseCminorSel_checked :
  Selection.sel_program config sparseCminorSel.selector sparseCminor = .OK sparseCminorSel

/-- Instruction selection by the production compiler returns this exact program. -/
theorem sparseCminorSel_eq :
    Selection.sel_program config (Prototype.selectionFor config) sparseCminor = .OK sparseCminorSel := by
  rw [← sparseCminorSel.selector_eq]
  exact sparseCminorSel_checked

end NautyVerified.Build
