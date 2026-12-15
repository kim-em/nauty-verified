import SgBridge
import BsRealize
import BsAsm

/-!
# The bridge for `bestcell_sg_core`

`bs_realizes'`: the linked bytes of `bestcell_sg_core` (`bsProgram`, decoded from the sparse
hybrid ELF in `BsPrograms.lean`) realize its footprint semantics
`Footprint.Sem BestcellSgCore.spec` in the sense of `Abi.Realizes`: `Abi.bs_realizes`
(BsRealize.lean) applied to the Kraken contract `BsAsm.bs_native` of the decoded bytes.

`bs_bridge`: every CompCert Asm step from the entry of the external `bestcell_sg_core` of the
sparse `externalTarget` is realized by every Kraken execution of the linked bytes from every
native state related to the CompCert state by `Abi.AtCall`, and the execution ends in
`Abi.AtReturn`, as `Sparse.sg_bridge`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq

/-- The linked `bestcell_sg_core`. -/
abbrev bsExe [Kraken.WellFormedLayout bsProgram] : Executable := bsProgram.toExecutable

variable [Kraken.WellFormedLayout bsProgram]

/-- The linked bytes of `bestcell_sg_core` realize its footprint semantics. -/
theorem bs_realizes' :
    Realizes bsExe (Footprint.Sem Sparse.BestcellSgCore.spec) [.DI] (fun _ _ => True) :=
  bs_realizes BsAsm.bs_native

/-- The block of the external `bestcell_sg_core` in the compiled sparse program. -/
def bsBlock := (Genv.find_symbol Sparse.targetEnv Source.sparse.id.bestcell_sg_core).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout bsProgram] in
set_option maxRecDepth 100000 in
theorem bsAddress : Genv.symbol_address Sparse.targetEnv Source.sparse.id.bestcell_sg_core Ptrofs.zero =
    .Vptr bsBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout bsProgram] in
set_option maxRecDepth 100000 in
theorem bsDefinition : Genv.find_funct_ptr Sparse.targetEnv bsBlock = some (.External Sparse.bcsgFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `bestcell_sg_core`.** Every CompCert Asm step from the entry of the
    external `bestcell_sg_core` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked
    instructions returns to the caller in a state that realizes CompCert's
    successor state in the sense of `AtReturn`. The step is silent. -/
theorem bs_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address Sparse.targetEnv Source.sparse.id.bestcell_sg_core Ptrofs.zero)
    (step : X86.Asm.step Build.config Sparse.frameCalls Sparse.targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = bsExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 bsExe) (fun t => AtReturn p rs' m' t) s := by
  rw [bsAddress] at pc
  have h := external_bridge bsDefinition ?_ rfl rfl bs_realizes' p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if Sparse.bcsgName = leafName ∧ Sparse.bcsgSignature = leafSignature then FrameExternal
    else if Sparse.bcsgName = Sparse.sgName ∧ Sparse.bcsgSignature = Sparse.sgSignature then
      Footprint.Sem Sparse.RefineSg.spec
    else if Sparse.bcsgName = Sparse.bcsgName ∧ Sparse.bcsgSignature = Sparse.bcsgSignature then
      Footprint.Sem Sparse.BestcellSgCore.spec
    else if Sparse.bcsgName = puName ∧ Sparse.bcsgSignature = puSignature then Footprint.Sem PutCore.spec
    else if Sparse.bcsgName = Sparse.igName ∧ Sparse.bcsgSignature = Sparse.igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if Sparse.bcsgName = Sparse.caSgName ∧ Sparse.bcsgSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem Sparse.bcsgName Sparse.bcsgSignature) se vs m t v m' at h
  have ne : ¬ (Sparse.bcsgName = leafName ∧ Sparse.bcsgSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (Sparse.bcsgName = Sparse.sgName ∧ Sparse.bcsgSignature = Sparse.sgSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
