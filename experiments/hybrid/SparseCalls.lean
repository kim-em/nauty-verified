import ExternalFrame
import SameCalls
import SparseExternalProgram
import NautyVerified.Proofs.Sparse.RefineSg.Spec
import NautyVerified.Proofs.Sparse.BestcellSgCore.Spec
import NautyVerified.Proofs.PutCore.Spec
import NautyVerified.Proofs.Sparse.IsautomSgCore.Spec
import NautyVerified.Proofs.CheapautomLeaf.Spec

/-!
# The external calls of the sparse hybrid

The sparse harness replaces `nextelement` (the Kraken leaf, as in dense),
`refine_sg_pure`, whose semantics is its footprint call `Footprint.Sem RefineSg.spec`,
`bestcell_sg_core`, whose semantics is `Footprint.Sem BestcellSgCore.spec`, the sparse
`nv_put_core`, whose semantics is `Footprint.Sem PutCore.spec`, as in dense, `isautom_sg_core`,
whose semantics is `Footprint.Sem IsautomSgCore.spec`, and `cheapautom_sg`, whose semantics is
dense `cheapautom`'s `Footprint.Sem CheapautomLeaf.spec`.
It does not link `naugraph.c`, so it has no `refine_cells`.

* `hybridCalls oracle`: the leaf by a concrete Kraken run (`LeafExternal`);
* `frameCalls`: the leaf by its arbitrary-frame Kraken contract (`FrameExternal`),
  the provider of the track-2 theorem; `frameCalls_eq` identifies the two;
* `hybrid_respects`: every external function of `hybridCalls` respects memories with
  the same contents, as `Hybrid.hybrid_respects` for dense.
-/

namespace NautyVerified.Hybrid.Sparse

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.ExternalCalls
open NautyVerified.Hybrid.SameContents

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
theorem sgSignature_eq : sgSignature = Sparse.RefineSg.spec.sg := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
theorem bcsgSignature_eq : bcsgSignature = Sparse.BestcellSgCore.spec.sg := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
theorem puSignature_eq : puSignature = PutCore.spec.sg := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
theorem igSignature_eq : igSignature = Sparse.IsautomSgCore.spec.sg := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
theorem caSignature_eq : caSignature = CheapautomLeaf.spec.sg := rfl

/-- The sparse external-call provider with the leaf run by `oracle`. -/
def hybridCalls (oracle : MachineState → UInt64) : ExternalCalls where
  inlineAssembly := Statement.xi.inlineAssembly
  external := {
    sem := fun name sg => if name = leafName ∧ sg = leafSignature then LeafExternal oracle
                          else if name = sgName ∧ sg = sgSignature then
                            Footprint.Sem Sparse.RefineSg.spec
                          else if name = bcsgName ∧ sg = bcsgSignature then
                            Footprint.Sem Sparse.BestcellSgCore.spec
                          else if name = puName ∧ sg = puSignature then
                            Footprint.Sem PutCore.spec
                          else if name = igName ∧ sg = igSignature then
                            Footprint.Sem Sparse.IsautomSgCore.spec
                          else if name = caSgName ∧ sg = caSignature then
                            Footprint.Sem CheapautomLeaf.spec
                          else Statement.extSem name sg
    properties := by
      intro name sg
      split
      · rename_i eq
        rw [eq.2]
        exact leaf_external_properties oracle
      · split
        · rename_i eq
          rw [eq.2]
          exact Footprint.properties Sparse.RefineSg.spec
        · split
          · rename_i eq
            rw [eq.2]
            exact Footprint.properties Sparse.BestcellSgCore.spec
          · split
            · rename_i eq
              rw [eq.2]
              exact Footprint.properties PutCore.spec
            · split
              · rename_i eq
                rw [eq.2]
                exact Footprint.properties Sparse.IsautomSgCore.spec
              · split
                · rename_i eq
                  rw [eq.2]
                  exact Footprint.properties CheapautomLeaf.spec
                · exact Statement.extSem_properties _ _ }

/-- The sparse provider of the track-2 theorem: the leaf by its arbitrary-frame
    Kraken contract, `refine_sg_pure` by its footprint semantics. -/
def frameCalls : ExternalCalls where
  inlineAssembly := Statement.xi.inlineAssembly
  external := {
    sem := fun name sg => if name = leafName ∧ sg = leafSignature then FrameExternal
                          else if name = sgName ∧ sg = sgSignature then
                            Footprint.Sem Sparse.RefineSg.spec
                          else if name = bcsgName ∧ sg = bcsgSignature then
                            Footprint.Sem Sparse.BestcellSgCore.spec
                          else if name = puName ∧ sg = puSignature then
                            Footprint.Sem PutCore.spec
                          else if name = igName ∧ sg = igSignature then
                            Footprint.Sem Sparse.IsautomSgCore.spec
                          else if name = caSgName ∧ sg = caSignature then
                            Footprint.Sem CheapautomLeaf.spec
                          else Statement.extSem name sg
    properties := by
      intro name sg
      split
      · rename_i eq
        rw [eq.2, frameExternal_eq (fun _ => 0)]
        exact leaf_external_properties _
      · split
        · rename_i eq
          rw [eq.2]
          exact Footprint.properties Sparse.RefineSg.spec
        · split
          · rename_i eq
            rw [eq.2]
            exact Footprint.properties Sparse.BestcellSgCore.spec
          · split
            · rename_i eq
              rw [eq.2]
              exact Footprint.properties PutCore.spec
            · split
              · rename_i eq
                rw [eq.2]
                exact Footprint.properties Sparse.IsautomSgCore.spec
              · split
                · rename_i eq
                  rw [eq.2]
                  exact Footprint.properties CheapautomLeaf.spec
                · exact Statement.extSem_properties _ _ }

theorem frameCalls_eq (oracle : MachineState → UInt64) : frameCalls = hybridCalls oracle := by
  apply congrArg (fun provider => ExternalCalls.mk provider Statement.xi.inlineAssembly)
  apply (ExternalFunctionsProvider.mk.injEq ..).mpr
  funext name sg
  rw [frameExternal_eq oracle]

omit [SentinelFree] in
theorem hybridExt_same (oracle : MachineState → UInt64) {name sg ge args m m' t v m₁} (h : Same m m')
    (e : external_functions_sem (hybridCalls oracle) name sg ge args m t v m₁) :
    ∃ m₁', external_functions_sem (hybridCalls oracle) name sg ge args m' t v m₁' ∧ Same m₁ m₁' := by
  change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
    else if name = sgName ∧ sg = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if name = bcsgName ∧ sg = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
    else if name = igName ∧ sg = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if name = caSgName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem name sg) _ _ _ _ _ _ at e
  show ∃ m₁', (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
    else if name = sgName ∧ sg = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if name = bcsgName ∧ sg = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
    else if name = igName ∧ sg = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if name = caSgName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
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
            · rename_i c5; simp only [if_neg c5]; exact extSem_same h e

omit [SentinelFree] in
/-- Every external function of the sparse `hybridCalls` respects `Same`. -/
theorem hybrid_respects (oracle : MachineState → UInt64) : ∀ ef, Respects (hybridCalls oracle) ef :=
  respects_of _ (fun h e => hybridExt_same oracle h e) rfl

end NautyVerified.Hybrid.Sparse
