import Abi
import PsRealize
import PsAsm

/-!
# The bridge for `permset_core`

`ps_realizes'`: the linked bytes of `permset_core` realize its footprint semantics
`Footprint.Sem PermsetCore.spec` in the sense of `Abi.Realizes`: `Abi.ps_realizes`
(PsRealize.lean) applied to the Kraken contract `PsAsm.ps_native` of the decoded bytes. The
routine takes its five arguments in RDI, RSI, RDX, RCX and R8 (`loc_arguments` of
`psSignature`, checked by `rfl` in `ps_bridge`).

`ps_bridge`: every CompCert Asm step from the entry of the external `permset_core` of
`externalTarget` is realized by every Kraken execution of the linked bytes from every
native state related to the CompCert state by `Abi.AtCall`, and the execution ends in
`Abi.AtReturn`, as `ia_bridge`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The linked `permset_core`. -/
abbrev psExe [Kraken.WellFormedLayout psProgram] : Executable := psProgram.toExecutable

variable [Kraken.WellFormedLayout psProgram]

/-- The linked bytes of `permset_core` realize its footprint semantics. -/
theorem ps_realizes' :
    Realizes psExe (Footprint.Sem PermsetCore.spec) [.DI, .SI, .DX, .CX, .R8] (fun _ _ => True) :=
  ps_realizes PsAsm.ps_native

/-- The block of the external `permset_core` in the compiled program. -/
def psBlock := (Genv.find_symbol targetEnv Source.dense.id.permset_core).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout psProgram] in
set_option maxRecDepth 100000 in
theorem psAddress : Genv.symbol_address targetEnv Source.dense.id.permset_core Ptrofs.zero =
    .Vptr psBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout psProgram] in
set_option maxRecDepth 100000 in
theorem psDefinition : Genv.find_funct_ptr targetEnv psBlock = some (.External psFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `permset_core`.** Every CompCert Asm step from the entry of the
    external `permset_core` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked
    instructions returns to the caller in a state that realizes CompCert's
    successor state in the sense of `AtReturn`. The step is silent. -/
theorem ps_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.permset_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = psExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 psExe) (fun t => AtReturn p rs' m' t) s := by
  rw [psAddress] at pc
  have h := external_bridge psDefinition ?_ rfl rfl ps_realizes' p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if psName = leafName ∧ psSignature = leafSignature then FrameExternal
    else if psName = cellsName ∧ psSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if psName = trivName ∧ psSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if psName = bcName ∧ psSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if psName = iaName ∧ psSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if psName = rcName ∧ psSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if psName = psName ∧ psSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if psName = puName ∧ psSignature = puSignature then Footprint.Sem PutCore.spec
    else if psName = caName ∧ psSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem psName psSignature) se vs m t v m' at h
  have ne : ¬ (psName = leafName ∧ psSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (psName = cellsName ∧ psSignature = cellsSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne'' : ¬ (psName = trivName ∧ psSignature = trivSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne3 : ¬ (psName = bcName ∧ psSignature = bcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne4 : ¬ (psName = iaName ∧ psSignature = iaSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne5 : ¬ (psName = rcName ∧ psSignature = rcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3, ite_eq_right ne4,
    ite_eq_right ne5, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
