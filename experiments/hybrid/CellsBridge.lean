import Abi
import CellsRealize
import CellsAsm

/-!
# The bridge for `refine_cells`

`cells_realizes`: the linked bytes of `refine_cells` realize its footprint
semantics `Footprint.Sem RefineCells.spec` in the sense of `Abi.Realizes`. The
Kraken contract `CellsAsm.cells_native` gives the native run from the native
hypotheses, and `CellsRealize.cells_realize` supplies those hypotheses from the
ABI facts and turns the native exit into CompCert's post-call memory images.

`cells_bridge`: every CompCert Asm step from the entry of the external
`refine_cells` of `externalTarget` is realized by every Kraken execution of the
linked bytes from every native state related to the CompCert state by
`Abi.AtCall`, and the execution ends in `Abi.AtReturn`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The linked `refine_cells`. -/
abbrev cellsExe [Kraken.WellFormedLayout cellsProgram] : Executable := cellsProgram.toExecutable

variable [Kraken.WellFormedLayout cellsProgram]

/-- The linked bytes of `refine_cells` realize its footprint semantics. -/
theorem cells_realizes : Realizes cellsExe (Footprint.Sem RefineCells.spec) [.DI] (fun _ _ => True) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  have rdi := regs .RDI (by decide)
  obtain ⟨rfl, run⟩ := CellsRealize.cells_realize CellsAsm.cells_native p.data sem s ra (rs (.IR .RDI)) rfl
    (fun b o h => by rw [h] at rdi; exact rdi) entry (fun b ofs w h => memory b ofs w h) bytes pointers
    separated slot ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, words', bytes', ptrs'⟩
  exact ⟨⟨pc, rax, sp, saved, fun b ofs w h => words' b ofs w h, bytes', ptrs', df⟩, trivial⟩

/-- The block of the external `refine_cells` in the compiled program. -/
def cellsBlock := (Genv.find_symbol targetEnv Source.dense.id.refine_cells).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout cellsProgram] in
set_option maxRecDepth 100000 in
theorem cellsAddress : Genv.symbol_address targetEnv Source.dense.id.refine_cells Ptrofs.zero =
    .Vptr cellsBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout cellsProgram] in
set_option maxRecDepth 100000 in
theorem cellsDefinition : Genv.find_funct_ptr targetEnv cellsBlock = some (.External cellsFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `refine_cells`.** Every CompCert Asm step from the entry of the
    external `refine_cells` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked
    instructions returns to the caller in a state that realizes CompCert's
    successor state in the sense of `AtReturn`. The step is silent. -/
theorem cells_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_cells Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = cellsExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 cellsExe) (fun t => AtReturn p rs' m' t) s := by
  rw [cellsAddress] at pc
  have h := external_bridge cellsDefinition ?_ rfl rfl cells_realizes p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if cellsName = leafName ∧ cellsSignature = leafSignature then FrameExternal
    else if cellsName = cellsName ∧ cellsSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if cellsName = trivName ∧ cellsSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if cellsName = bcName ∧ cellsSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if cellsName = iaName ∧ cellsSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if cellsName = rcName ∧ cellsSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if cellsName = psName ∧ cellsSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if cellsName = puName ∧ cellsSignature = puSignature then Footprint.Sem PutCore.spec
    else if cellsName = caName ∧ cellsSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem cellsName cellsSignature) se vs m t v m' at h
  have ne : ¬ (cellsName = leafName ∧ cellsSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
