import ExternalTarget
import SameXi

/-!
# The hybrid external calls respect memories with the same contents

`hybrid_respects`: every external function of `hybridCalls` (the stock I/O
models, the Kraken leaf, the `refine_cells`, `refine_trivial`, `bestcell_core`, `isautom_core`, `refine_core`, `permset_core`, `nv_put_core` and `cheapautom` footprint calls and CompCert's
builtins) gives the same trace and result, and memories with the same contents,
from two memories with the same contents. With `SameState.step`, a Clight run of
the externalized program then transfers between such memories.
-/

namespace NautyVerified.Hybrid

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.ExternalCalls
open NautyVerified.Proofs.Nextelement NautyVerified.Hybrid.SameContents

omit [SentinelFree] in
theorem leaf_same {oracle ge args m m' t v m₁} (h : Same m m')
    (e : LeafExternal oracle ge args m t v m₁) :
    ∃ m₁', LeafExternal oracle ge args m' t v m₁' ∧ Same m₁ m₁' := by
  cases e with
  | exec ge b ofs count pos m ws last row run domain =>
    exact ⟨m', .exec ge b ofs count pos m' ws last (fun i hi => (h.load _ _ _) ▸ row i hi) run domain, h⟩

omit [SentinelFree] in
theorem hybridExt_same (oracle : MachineState → UInt64) {name sg ge args m m' t v m₁} (h : Same m m')
    (e : external_functions_sem (hybridCalls oracle) name sg ge args m t v m₁) :
    ∃ m₁', external_functions_sem (hybridCalls oracle) name sg ge args m' t v m₁' ∧ Same m₁ m₁' := by
  change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
    else if name = cellsName ∧ sg = cellsSignature then Footprint.Sem RefineCells.spec
    else if name = trivName ∧ sg = trivSignature then Footprint.Sem RefineTrivial.spec
    else if name = bcName ∧ sg = bcSignature then Footprint.Sem BestcellCore.spec
    else if name = iaName ∧ sg = iaSignature then Footprint.Sem IsautomCore.spec
    else if name = rcName ∧ sg = rcSignature then Footprint.Sem RefineCore.spec
    else if name = psName ∧ sg = psSignature then Footprint.Sem PermsetCore.spec
    else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
    else if name = caName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem name sg) _ _ _ _ _ _ at e
  show ∃ m₁', (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
    else if name = cellsName ∧ sg = cellsSignature then Footprint.Sem RefineCells.spec
    else if name = trivName ∧ sg = trivSignature then Footprint.Sem RefineTrivial.spec
    else if name = bcName ∧ sg = bcSignature then Footprint.Sem BestcellCore.spec
    else if name = iaName ∧ sg = iaSignature then Footprint.Sem IsautomCore.spec
    else if name = rcName ∧ sg = rcSignature then Footprint.Sem RefineCore.spec
    else if name = psName ∧ sg = psSignature then Footprint.Sem PermsetCore.spec
    else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
    else if name = caName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem name sg) ge args m' t v m₁' ∧ Same m₁ m₁'
  split at e
  · rename_i c; simp only [if_pos c]; exact leaf_same h e
  · rename_i c; simp only [if_neg c]
    split at e
    · rename_i c'; simp only [if_pos c']; exact Footprint.Sem.same h e
    · rename_i c'; simp only [if_neg c']
      split at e
      · rename_i c''; simp only [if_pos c'']; exact Footprint.Sem.same h e
      · rename_i c''; simp only [if_neg c'']
        split at e
        · rename_i c3; simp only [if_pos c3]; exact Footprint.Sem.same h e
        · rename_i c3; simp only [if_neg c3]
          split at e
          · rename_i c4; simp only [if_pos c4]; exact Footprint.Sem.same h e
          · rename_i c4; simp only [if_neg c4]
            split at e
            · rename_i c5; simp only [if_pos c5]; exact Footprint.Sem.same h e
            · rename_i c5; simp only [if_neg c5]
              split at e
              · rename_i c6; simp only [if_pos c6]; exact Footprint.Sem.same h e
              · rename_i c6; simp only [if_neg c6]
                split at e
                · rename_i c7; simp only [if_pos c7]; exact Footprint.Sem.same h e
                · rename_i c7; simp only [if_neg c7]
                  split at e
                  · rename_i c8; simp only [if_pos c8]; exact Footprint.Sem.same h e
                  · rename_i c8; simp only [if_neg c8]; exact extSem_same h e

omit [SentinelFree] in
/-- Every external function of `hybridCalls` respects `Same`. -/
theorem hybrid_respects (oracle : MachineState → UInt64) : ∀ ef, Respects (hybridCalls oracle) ef :=
  respects_of _ (fun h e => hybridExt_same oracle h e) rfl

end NautyVerified.Hybrid
