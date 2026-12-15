import SgBridge
import PuBridge

/-!
# The bridge for the sparse `nv_put_core`

`pu_bridge`: every CompCert Asm step from the entry of the external `nv_put_core` of the
sparse `externalTarget` is realized by every Kraken execution of the linked bytes
(`puProgram`, at the layout the instance gives; `SparseTrack2` uses `sparsePuLayout`, the
addresses in the sparse hybrid ELF) from every native state related to the CompCert state by
`Abi.AtCall`, and the execution ends in `Abi.AtReturn`, as `Abi.pu_bridge` for dense. The
realization is the same `Abi.pu_realizes'` (PuBridge.lean): the Kraken proof is generic in the
layout.
-/

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq

/-- The block of the external `nv_put_core` in the compiled sparse program. -/
def puBlock := (Genv.find_symbol targetEnv Source.sparse.id.nv_put_core).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem puAddress : Genv.symbol_address targetEnv Source.sparse.id.nv_put_core Ptrofs.zero =
    .Vptr puBlock Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem puDefinition : Genv.find_funct_ptr targetEnv puBlock = some (.External puFunction) := by
  rfl

variable [Kraken.WellFormedLayout puProgram] [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for the sparse `nv_put_core`.** Every CompCert Asm step from the entry of the
    external `nv_put_core` of the sparse program is realized by the bytes linked at that
    symbol: from any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked instructions
    returns to the caller in a state that realizes CompCert's successor state in the sense of
    `AtReturn`. The step is silent. -/
theorem pu_bridge (p : Abi.Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.sparse.id.nv_put_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = Abi.puExe.addrOf 0) (call : Abi.AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 Abi.puExe) (fun t => Abi.AtReturn p rs' m' t) s := by
  rw [puAddress] at pc
  have h := Abi.external_bridge puDefinition ?_ rfl rfl Abi.pu_realizes' p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if puName = leafName ∧ puSignature = leafSignature then FrameExternal
    else if puName = sgName ∧ puSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if puName = bcsgName ∧ puSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if puName = puName ∧ puSignature = puSignature then Footprint.Sem PutCore.spec
    else if puName = igName ∧ puSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if puName = caSgName ∧ puSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem puName puSignature) se vs m t v m' at h
  have ne : ¬ (puName = leafName ∧ puSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (puName = sgName ∧ puSignature = sgSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne'' : ¬ (puName = bcsgName ∧ puSignature = bcsgSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Sparse
