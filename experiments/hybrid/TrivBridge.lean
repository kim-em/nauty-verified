import Abi
import TrivRealize
import TrivAsm

/-!
# The bridge for `refine_trivial`

`triv_realizes`: the linked bytes of `refine_trivial` realize its footprint
semantics `Footprint.Sem RefineTrivial.spec` in the sense of `Abi.Realizes`. The
Kraken contract `TrivAsm.triv_native` gives the native run from the native
hypotheses, and `TrivRealize.triv_realize` supplies those hypotheses from the
ABI facts and turns the native exit into CompCert's post-call memory images.
It is `CellsBridge.cells_realizes` for `refine_trivial`.

`triv_bridge`: every CompCert Asm step from the entry of the external
`refine_trivial` of `externalTarget` is realized by every Kraken execution of the
linked bytes from every native state related to the CompCert state by
`Abi.AtCall`, and the execution ends in `Abi.AtReturn`, as `cells_bridge`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The linked `refine_trivial`. -/
abbrev trivExe [Kraken.WellFormedLayout trivProgram] : Executable := trivProgram.toExecutable

variable [Kraken.WellFormedLayout trivProgram]

/-- The linked bytes of `refine_trivial` realize its footprint semantics. -/
theorem triv_realizes : Realizes trivExe (Footprint.Sem RefineTrivial.spec) [.DI] (fun _ _ => True) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  have rdi := regs .RDI (by decide)
  obtain ⟨rfl, run⟩ := TrivRealize.triv_realize TrivAsm.triv_native p.data sem s ra (rs (.IR .RDI)) rfl
    (fun b o h => by rw [h] at rdi; exact rdi) entry (fun b ofs w h => memory b ofs w h) bytes pointers
    separated slot ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, words', bytes', ptrs'⟩
  exact ⟨⟨pc, rax, sp, saved, fun b ofs w h => words' b ofs w h, bytes', ptrs', df⟩, trivial⟩

/-- The block of the external `refine_trivial` in the compiled program. -/
def trivBlock := (Genv.find_symbol targetEnv Source.dense.id.refine_trivial).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout trivProgram] in
set_option maxRecDepth 100000 in
theorem trivAddress : Genv.symbol_address targetEnv Source.dense.id.refine_trivial Ptrofs.zero =
    .Vptr trivBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout trivProgram] in
set_option maxRecDepth 100000 in
theorem trivDefinition : Genv.find_funct_ptr targetEnv trivBlock = some (.External trivFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `refine_trivial`.** Every CompCert Asm step from the entry of the
    external `refine_trivial` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the
    CompCert state in the sense of `AtCall`, every Kraken execution of the linked
    instructions returns to the caller in a state that realizes CompCert's
    successor state in the sense of `AtReturn`. The step is silent. -/
theorem triv_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_trivial Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = trivExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 trivExe) (fun t => AtReturn p rs' m' t) s := by
  rw [trivAddress] at pc
  have h := external_bridge trivDefinition ?_ rfl rfl triv_realizes p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if trivName = leafName ∧ trivSignature = leafSignature then FrameExternal
    else if trivName = cellsName ∧ trivSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if trivName = trivName ∧ trivSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if trivName = bcName ∧ trivSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if trivName = iaName ∧ trivSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if trivName = rcName ∧ trivSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if trivName = psName ∧ trivSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if trivName = puName ∧ trivSignature = puSignature then Footprint.Sem PutCore.spec
    else if trivName = caName ∧ trivSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem trivName trivSignature) se vs m t v m' at h
  have ne : ¬ (trivName = leafName ∧ trivSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (trivName = cellsName ∧ trivSignature = cellsSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Abi
