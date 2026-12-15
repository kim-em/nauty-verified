import Abi
import PuRealize
import PuAsm

/-!
# The bridge for `nv_put_core`

`pu_realizes'`: the linked bytes of `nv_put_core` realize `Footprint.Sem PutCore.spec` in the
sense of `Abi.Realizes`: `Abi.pu_realizes` (PuRealize.lean) applied to `PuAsm.pu_native`. The
routine takes its five arguments in RDI, RSI, RDX, RCX and R8 (`loc_arguments` of
`puSignature` = `[Xptr, Xlong, Xlong, Xlong, Xptr] -> Xlong`, checked by `rfl`).

`pu_bridge`: every CompCert Asm step from the entry of the external `nv_put_core` of the dense
`externalTarget` is realized by every Kraken execution of the linked bytes from every native
state related to the CompCert state by `Abi.AtCall`, and the execution ends in `Abi.AtReturn`.
`Sparse.pu_bridge` (SparsePuBridge.lean) is the same for the sparse program. Both are generic in
the layout of `puProgram`; the end-to-end theorems instantiate it with each ELF's.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The linked `nv_put_core`. -/
abbrev puExe [Kraken.WellFormedLayout puProgram] : Executable := puProgram.toExecutable

variable [Kraken.WellFormedLayout puProgram]

/-- The linked bytes of `nv_put_core` realize its footprint semantics. -/
theorem pu_realizes' :
    Realizes puExe (Footprint.Sem PutCore.spec) [.DI, .SI, .DX, .CX, .R8] (fun _ _ => True) :=
  pu_realizes PuAsm.pu_native

/-- The block of the external `nv_put_core` in the compiled program. -/
def puBlock := (Genv.find_symbol targetEnv Source.dense.id.nv_put_core).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout puProgram] in
set_option maxRecDepth 100000 in
theorem puAddress : Genv.symbol_address targetEnv Source.dense.id.nv_put_core Ptrofs.zero =
    .Vptr puBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout puProgram] in
set_option maxRecDepth 100000 in
theorem puDefinition : Genv.find_funct_ptr targetEnv puBlock = some (.External puFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `nv_put_core`.** Every CompCert Asm step from the entry of the
    external `nv_put_core` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked
    instructions returns to the caller in a state that realizes CompCert's
    successor state in the sense of `AtReturn`. The step is silent. -/
theorem pu_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.nv_put_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = puExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 puExe) (fun t => AtReturn p rs' m' t) s := by
  rw [puAddress] at pc
  have h := external_bridge puDefinition ?_ rfl rfl pu_realizes' p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if puName = leafName ∧ puSignature = leafSignature then FrameExternal
    else if puName = cellsName ∧ puSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if puName = trivName ∧ puSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if puName = bcName ∧ puSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if puName = iaName ∧ puSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if puName = rcName ∧ puSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if puName = psName ∧ puSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if puName = puName ∧ puSignature = puSignature then Footprint.Sem PutCore.spec
    else if puName = caName ∧ puSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem puName puSignature) se vs m t v m' at h
  have ne : ¬ (puName = leafName ∧ puSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (puName = cellsName ∧ puSignature = cellsSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne'' : ¬ (puName = trivName ∧ puSignature = trivSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne3 : ¬ (puName = bcName ∧ puSignature = bcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne4 : ¬ (puName = iaName ∧ puSignature = iaSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne5 : ¬ (puName = rcName ∧ puSignature = rcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne6 : ¬ (puName = psName ∧ puSignature = psSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3, ite_eq_right ne4,
    ite_eq_right ne5, ite_eq_right ne6, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
