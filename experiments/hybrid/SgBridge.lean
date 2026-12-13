import Abi
import SparseExternalCompile
import SgPrograms

/-!
# The bridge for `refine_sg_pure`

`sg_bridge`: every CompCert Asm step from the entry of the external `refine_sg_pure`
of the sparse `externalTarget` is realized by every Kraken execution of the linked
bytes (`sgProgram`, decoded from the sparse hybrid ELF in `SgPrograms.lean`) from
every native state related to the CompCert state by `Abi.AtCall`, and the execution
ends in `Abi.AtReturn`. This is `Abi.cells_bridge` for the sparse routine.

It is proved from `SgRealizes`, that the linked bytes realize the footprint semantics
`Footprint.Sem RefineSg.spec` in the sense of `Abi.Realizes`. That is the Kraken proof
of `asm/refine_sg.S` (the `Sg*.lean` modules), as `Abi.cells_realizes` is for
`refine_cells`; until it lands it is a hypothesis of `sg_bridge`.
-/

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq

/-- The linked `refine_sg_pure`. -/
abbrev sgExe [Kraken.WellFormedLayout sgProgram] : Executable := sgProgram.toExecutable

/-- The linked bytes of `refine_sg_pure` realize its footprint semantics. -/
abbrev SgRealizes [Kraken.WellFormedLayout sgProgram] : Prop :=
  Abi.Realizes sgExe (Footprint.Sem Sparse.RefineSg.spec) [.DI] (fun _ _ => True)

abbrev targetEnv := Genv.globalenv externalTarget

/-- The block of the external `refine_sg_pure` in the compiled sparse program. -/
def sgBlock := (Genv.find_symbol targetEnv Source.sparse.id.refine_sg_pure).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem sgAddress : Genv.symbol_address targetEnv Source.sparse.id.refine_sg_pure Ptrofs.zero =
    .Vptr sgBlock Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem sgDefinition : Genv.find_funct_ptr targetEnv sgBlock = some (.External sgFunction) := by
  rfl

variable [Kraken.WellFormedLayout sgProgram] [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `refine_sg_pure`.** Every CompCert Asm step from the entry of the
    external `refine_sg_pure` is realized by the bytes linked at that symbol: from any
    placement and any native state at its linked address that realizes the CompCert
    state in the sense of `AtCall`, every Kraken execution of the linked instructions
    returns to the caller in a state that realizes CompCert's successor state in the
    sense of `AtReturn`. The step is silent. -/
theorem sg_bridge (real : SgRealizes) (p : Abi.Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.sparse.id.refine_sg_pure Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = sgExe.addrOf 0) (call : Abi.AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 sgExe) (fun t => Abi.AtReturn p rs' m' t) s := by
  rw [sgAddress] at pc
  have h := Abi.external_bridge sgDefinition ?_ rfl rfl real p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if sgName = leafName ∧ sgSignature = leafSignature then FrameExternal
    else if sgName = sgName ∧ sgSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else Statement.extSem sgName sgSignature) se vs m t v m' at h
  have ne : ¬ (sgName = leafName ∧ sgSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Sparse
