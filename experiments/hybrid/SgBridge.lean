import Abi
import SparseExternalCompile
import SgAsm
import SgRealize

/-!
# The bridge for `refine_sg_pure`

`sg_bridge`: every CompCert Asm step from the entry of the external `refine_sg_pure`
of the sparse `externalTarget` is realized by every Kraken execution of the linked
bytes (`sgProgram`, decoded from the sparse hybrid ELF in `SgPrograms.lean`) from
every native state related to the CompCert state by `Abi.AtCall`, and the execution
ends in `Abi.AtReturn`. This is `Abi.cells_bridge` for the sparse routine.

It is proved from `SgRealizes`, that the linked bytes realize the footprint semantics
`Footprint.Sem RefineSg.spec` in the sense of `Abi.Realizes`. `sg_realizes` proves it,
as `Abi.cells_realizes` does for `refine_cells`, from the Kraken contract
`SgAsm.sg_native` and `SgRealize.sg_realize` (the `Sg*.lean` modules). Until those are
free of `sorry`, `sg_bridge` and `sparsenauty_track2` take `SgRealizes` as a hypothesis.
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

variable [Kraken.WellFormedLayout sgProgram]

/-- The linked bytes of `refine_sg_pure` realize its footprint semantics: the Kraken
    contract `SgAsm.sg_native` gives the native run, and `SgRealize.sg_realize` supplies
    its hypotheses from the ABI facts and turns its exit into the post-call images. -/
theorem sg_realizes : SgRealizes := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  have rdi := regs .RDI (by decide)
  obtain ⟨rfl, run⟩ := SgRealize.sg_realize SgAsm.sg_native p.data sem s ra (rs (.IR .RDI)) rfl
    (fun b o h => by rw [h] at rdi; exact rdi) entry (fun b ofs w h => memory b ofs w h) bytes pointers
    separated slot ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, words', bytes', ptrs'⟩
  exact ⟨⟨pc, rax, sp, saved, fun b ofs w h => words' b ofs w h, bytes', ptrs', df⟩, trivial⟩

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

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
    else if sgName = bcsgName ∧ sgSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if sgName = puName ∧ sgSignature = puSignature then Footprint.Sem PutCore.spec
    else if sgName = igName ∧ sgSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if sgName = caSgName ∧ sgSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem sgName sgSignature) se vs m t v m' at h
  have ne : ¬ (sgName = leafName ∧ sgSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Sparse
