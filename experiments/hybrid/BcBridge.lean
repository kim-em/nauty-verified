import Abi
import BcRealize
import BcAsm

/-!
# The bridge for `bestcell_core`

`bc_realizes'`: the linked bytes of `bestcell_core` realize its footprint semantics
`Footprint.Sem BestcellCore.spec` in the sense of `Abi.Realizes`: `Abi.bc_realizes`
(BcRealize.lean) applied to the Kraken contract `BcAsm.bc_native` of the decoded bytes.

`bc_bridge`: every CompCert Asm step from the entry of the external `bestcell_core` of
`externalTarget` is realized by every Kraken execution of the linked bytes from every
native state related to the CompCert state by `Abi.AtCall`, and the execution ends in
`Abi.AtReturn`, as `triv_bridge`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The linked `bestcell_core`. -/
abbrev bcExe [Kraken.WellFormedLayout bcProgram] : Executable := bcProgram.toExecutable

variable [Kraken.WellFormedLayout bcProgram]

/-- The linked bytes of `bestcell_core` realize its footprint semantics. -/
theorem bc_realizes' : Realizes bcExe (Footprint.Sem BestcellCore.spec) [.DI] (fun _ _ => True) :=
  bc_realizes BcAsm.bc_native

/-- The block of the external `bestcell_core` in the compiled program. -/
def bcBlock := (Genv.find_symbol targetEnv Source.dense.id.bestcell_core).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout bcProgram] in
set_option maxRecDepth 100000 in
theorem bcAddress : Genv.symbol_address targetEnv Source.dense.id.bestcell_core Ptrofs.zero =
    .Vptr bcBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout bcProgram] in
set_option maxRecDepth 100000 in
theorem bcDefinition : Genv.find_funct_ptr targetEnv bcBlock = some (.External bcFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `bestcell_core`.** Every CompCert Asm step from the entry of the
    external `bestcell_core` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked
    instructions returns to the caller in a state that realizes CompCert's
    successor state in the sense of `AtReturn`. The step is silent. -/
theorem bc_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.bestcell_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = bcExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 bcExe) (fun t => AtReturn p rs' m' t) s := by
  rw [bcAddress] at pc
  have h := external_bridge bcDefinition ?_ rfl rfl bc_realizes' p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if bcName = leafName ∧ bcSignature = leafSignature then FrameExternal
    else if bcName = cellsName ∧ bcSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if bcName = trivName ∧ bcSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if bcName = bcName ∧ bcSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if bcName = iaName ∧ bcSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if bcName = rcName ∧ bcSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if bcName = psName ∧ bcSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if bcName = puName ∧ bcSignature = puSignature then Footprint.Sem PutCore.spec
    else if bcName = caName ∧ bcSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem bcName bcSignature) se vs m t v m' at h
  have ne : ¬ (bcName = leafName ∧ bcSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (bcName = cellsName ∧ bcSignature = cellsSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne'' : ¬ (bcName = trivName ∧ bcSignature = trivSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
