import NautyVerified.Build.DenseCompile
import NautyVerified.Build.SparseSelection

namespace NautyVerified.Build

open Lean CompCert4Lean Backend Common.AST Common.Switch Foundation.Numbers.Rocq.Coq

namespace denseCminorSel

set_option maxRecDepth 100000 in
run_cmd
  let .OK p := Selection.sel_program config (Prototype.selectionFor config) denseCminor
    | throwError "instruction selection failed for the dense harness"
  Source.emitDefs (← getCurrNamespace) `global `defs (Source.nameLookup Source.dense.names) p.prog_defs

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

end denseCminorSel

/-- The selected instructions for the linked dense harness. -/
def denseCminorSel : CminorSel.program :=
  ⟨denseCminorSel.defs, denseCminor.prog_public, denseCminor.prog_main⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
kernel_rfl denseCminorSel_checked :
  Selection.sel_program config denseCminorSel.selector denseCminor = .OK denseCminorSel

/-- Instruction selection by the production compiler returns this exact program. -/
theorem denseCminorSel_eq :
    Selection.sel_program config (Prototype.selectionFor config) denseCminor = .OK denseCminorSel := by
  rw [← denseCminorSel.selector_eq]
  exact denseCminorSel_checked

end NautyVerified.Build
