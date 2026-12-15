import SgBridge
import IgRealize
import IgAsm

/-!
# The bridge for `isautom_sg_core`

`ig_realizes'`: the linked bytes of `isautom_sg_core` (`igProgram`, decoded from the sparse
hybrid ELF in `IgPrograms.lean`) realize its footprint semantics
`Footprint.Sem IsautomSgCore.spec` in the sense of `Abi.Realizes`: `Abi.ig_realizes`
(IgRealize.lean) applied to the Kraken contract `IgAsm.ig_native` of the decoded bytes. The routine
takes its one argument in RDI (`loc_arguments` of `igSignature` = `[Xptr] -> Xlong`, checked by
`rfl`).

`ig_bridge`: every CompCert Asm step from the entry of the external `isautom_sg_core` of the
sparse `externalTarget` is realized by every Kraken execution of the linked bytes from every
native state related to the CompCert state by `Abi.AtCall`, and the execution ends in
`Abi.AtReturn`, as `Sparse.sg_bridge`. It is generic in the layout of `igProgram`;
`SparseTrack2` instantiates it with `linkedIgLayout`.
-/

namespace NautyVerified.Hybrid.Abi

/-- The linked `isautom_sg_core`. -/
abbrev igExe [Kraken.WellFormedLayout igProgram] : Executable := igProgram.toExecutable

/-- The linked bytes of `isautom_sg_core` realize its footprint semantics. -/
theorem ig_realizes' [Kraken.WellFormedLayout igProgram] :
    Realizes igExe (Footprint.Sem Sparse.IsautomSgCore.spec) [.DI] (fun _ _ => True) :=
  ig_realizes IgAsm.ig_native

end NautyVerified.Hybrid.Abi

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq

/-- The block of the external `isautom_sg_core` in the compiled sparse program. -/
def igBlock := (Genv.find_symbol targetEnv Source.sparse.id.isautom_sg_core).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem igAddress : Genv.symbol_address targetEnv Source.sparse.id.isautom_sg_core Ptrofs.zero =
    .Vptr igBlock Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem igDefinition : Genv.find_funct_ptr targetEnv igBlock = some (.External igFunction) := by
  rfl

variable [Kraken.WellFormedLayout igProgram] [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `isautom_sg_core`.** Every CompCert Asm step from the entry of the external
    `isautom_sg_core` of the sparse program is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the CompCert state in
    the sense of `AtCall`, every Kraken execution of the linked instructions returns to the caller
    in a state that realizes CompCert's successor state in the sense of `AtReturn`. The step is
    silent. -/
theorem ig_bridge (p : Abi.Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.sparse.id.isautom_sg_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = Abi.igExe.addrOf 0) (call : Abi.AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 Abi.igExe) (fun t => Abi.AtReturn p rs' m' t) s := by
  rw [igAddress] at pc
  have h := Abi.external_bridge igDefinition ?_ rfl rfl Abi.ig_realizes' p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if igName = leafName ∧ igSignature = leafSignature then FrameExternal
    else if igName = sgName ∧ igSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if igName = bcsgName ∧ igSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if igName = puName ∧ igSignature = puSignature then Footprint.Sem PutCore.spec
    else if igName = igName ∧ igSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if igName = caSgName ∧ igSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem igName igSignature) se vs m t v m' at h
  have n0 : ¬ (igName = leafName ∧ igSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n1 : ¬ (igName = sgName ∧ igSignature = sgSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n2 : ¬ (igName = bcsgName ∧ igSignature = bcsgSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n3 : ¬ (igName = puName ∧ igSignature = puSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Sparse
