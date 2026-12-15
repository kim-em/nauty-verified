import Abi
import CaLinked

/-!
# The bridge for `cheapautom` (dense)

`ca_bridge`: every CompCert Asm step from the entry of the external `cheapautom` of the dense
`externalTarget` is realized by every Kraken execution of the linked bytes (`caProgram`) from
every native state related to the CompCert state by `Abi.AtCall`, and the execution ends in
`Abi.AtReturn`. The routine takes its four arguments in RDI, RSI, RDX and RCX (`loc_arguments` of
`caSignature` = `[Xptr, Xint, Xint, Xint] -> Xint`, checked by `rfl`). `cheapautom` is reached
only through nauty's dispatch table `dispatch_graph` (an indirect `call *reg`); the bridge, like
`Abi.external_bridge`, starts from CompCert's state at the external's entry and does not depend
on how the call reached it.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The block of the external `cheapautom` in the compiled program. -/
def caBlock := (Genv.find_symbol targetEnv Source.dense.id.cheapautom).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem caAddress : Genv.symbol_address targetEnv Source.dense.id.cheapautom Ptrofs.zero =
    .Vptr caBlock Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem caDefinition : Genv.find_funct_ptr targetEnv caBlock = some (.External caFunction) := by
  rfl

variable [Kraken.WellFormedLayout caProgram] [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `cheapautom`.** Every CompCert Asm step from the entry of the external
    `cheapautom` is realized by the bytes linked at that symbol, and the step is silent. -/
theorem ca_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.cheapautom Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = caExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 caExe) (fun t => AtReturn p rs' m' t) s := by
  rw [caAddress] at pc
  have h := external_bridge caDefinition ?_ rfl rfl ca_realizes_dense p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if caName = leafName ∧ caSignature = leafSignature then FrameExternal
    else if caName = cellsName ∧ caSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if caName = trivName ∧ caSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if caName = bcName ∧ caSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if caName = iaName ∧ caSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if caName = rcName ∧ caSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if caName = psName ∧ caSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if caName = puName ∧ caSignature = puSignature then Footprint.Sem PutCore.spec
    else if caName = caName ∧ caSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem caName caSignature) se vs m t v m' at h
  have n1 : ¬ (caName = leafName ∧ caSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n2 : ¬ (caName = cellsName ∧ caSignature = cellsSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n3 : ¬ (caName = trivName ∧ caSignature = trivSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n4 : ¬ (caName = bcName ∧ caSignature = bcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n5 : ¬ (caName = iaName ∧ caSignature = iaSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n6 : ¬ (caName = rcName ∧ caSignature = rcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n7 : ¬ (caName = psName ∧ caSignature = psSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n8 : ¬ (caName = puName ∧ caSignature = puSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5,
    ite_eq_right n6, ite_eq_right n7, ite_eq_right n8, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
