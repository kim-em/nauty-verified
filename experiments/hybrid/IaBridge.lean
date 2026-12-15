import Abi
import IaRealize
import IaAsm

/-!
# The bridge for `isautom_core`

`ia_realizes'`: the linked bytes of `isautom_core` realize its footprint semantics
`Footprint.Sem IsautomCore.spec` in the sense of `Abi.Realizes`: `Abi.ia_realizes`
(IaRealize.lean) applied to the Kraken contract `IaAsm.ia_native` of the decoded bytes. The
routine takes its five arguments in RDI, RSI, RDX, RCX and R8 (`loc_arguments` of
`iaSignature`, checked by `rfl` in `ia_bridge`).

`ia_bridge`: every CompCert Asm step from the entry of the external `isautom_core` of
`externalTarget` is realized by every Kraken execution of the linked bytes from every
native state related to the CompCert state by `Abi.AtCall`, and the execution ends in
`Abi.AtReturn`, as `bc_bridge`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The linked `isautom_core`. -/
abbrev iaExe [Kraken.WellFormedLayout iaProgram] : Executable := iaProgram.toExecutable

variable [Kraken.WellFormedLayout iaProgram]

/-- The linked bytes of `isautom_core` realize its footprint semantics. -/
theorem ia_realizes' :
    Realizes iaExe (Footprint.Sem IsautomCore.spec) [.DI, .SI, .DX, .CX, .R8] (fun _ _ => True) :=
  ia_realizes IaAsm.ia_native

/-- The block of the external `isautom_core` in the compiled program. -/
def iaBlock := (Genv.find_symbol targetEnv Source.dense.id.isautom_core).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout iaProgram] in
set_option maxRecDepth 100000 in
theorem iaAddress : Genv.symbol_address targetEnv Source.dense.id.isautom_core Ptrofs.zero =
    .Vptr iaBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout iaProgram] in
set_option maxRecDepth 100000 in
theorem iaDefinition : Genv.find_funct_ptr targetEnv iaBlock = some (.External iaFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `isautom_core`.** Every CompCert Asm step from the entry of the
    external `isautom_core` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked
    instructions returns to the caller in a state that realizes CompCert's
    successor state in the sense of `AtReturn`. The step is silent. -/
theorem ia_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.isautom_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = iaExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 iaExe) (fun t => AtReturn p rs' m' t) s := by
  rw [iaAddress] at pc
  have h := external_bridge iaDefinition ?_ rfl rfl ia_realizes' p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if iaName = leafName ∧ iaSignature = leafSignature then FrameExternal
    else if iaName = cellsName ∧ iaSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if iaName = trivName ∧ iaSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if iaName = bcName ∧ iaSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if iaName = iaName ∧ iaSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if iaName = rcName ∧ iaSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if iaName = psName ∧ iaSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if iaName = puName ∧ iaSignature = puSignature then Footprint.Sem PutCore.spec
    else if iaName = caName ∧ iaSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem iaName iaSignature) se vs m t v m' at h
  have ne : ¬ (iaName = leafName ∧ iaSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (iaName = cellsName ∧ iaSignature = cellsSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne'' : ¬ (iaName = trivName ∧ iaSignature = trivSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne3 : ¬ (iaName = bcName ∧ iaSignature = bcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3,
    ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
