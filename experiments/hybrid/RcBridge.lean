import Abi
import RcRealize
import RcStart

/-!
# The bridge for `refine_core`

`refine_core` is linked with its callees `refine_cells` and `refine_trivial` as one contiguous
program `rcProgram` = `coreProgram ++ gapCells ++ cellsProgram ++ gapTriv ++ trivProgram`
(`RcPrograms.lean`, decoded from the ELF; the gaps are the literal bytes between the routines,
checked against the ELF by rc_programs.py and Lean). Its executable `rcExe` starts at the
symbol `refine_core`.

`rc_realizes_of`: an executable meeting the native contract `RcAsm.RcNative` realizes the
footprint semantics `Footprint.Sem RefineCore.spec` in the sense of `Abi.Realizes`
(`Abi.rc_realizes`, RcRealize.lean). The routine takes its one argument in RDI
(`loc_arguments` of `rcSignature`, checked by `rfl` in `rc_bridge_of`).

`rc_bridge_of`: given the Kraken contract of the linked bytes, every CompCert Asm step from the
entry of the external `refine_core` of `externalTarget` is realized by every Kraken execution of
the linked bytes from every native state related to the CompCert state by `Abi.AtCall`, and the
execution ends in `Abi.AtReturn`, as `ia_bridge`. `rc_realizes'` and `rc_bridge` discharge the
contract with the Kraken proof `RcAsm.rc_native` (RcStart.lean).
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- The linked `refine_core`, with `refine_cells` and `refine_trivial` after it. -/
abbrev rcExe [Kraken.WellFormedLayout rcProgram] : Executable := rcProgram.toExecutable

variable [Kraken.WellFormedLayout rcProgram]

/-- An executable meeting the native contract realizes `refine_core`'s footprint semantics. -/
theorem rc_realizes_of (native : RcAsm.RcNative rcExe) :
    Realizes rcExe (Footprint.Sem RefineCore.spec) [.DI] (fun _ _ => True) :=
  rc_realizes native

/-- The linked bytes of `refine_core` (with its callees) realize its footprint semantics. -/
theorem rc_realizes' :
    Realizes rcExe (Footprint.Sem RefineCore.spec) [.DI] (fun _ _ => True) :=
  rc_realizes RcAsm.rc_native

/-- The block of the external `refine_core` in the compiled program. -/
def rcBlock := (Genv.find_symbol targetEnv Source.dense.id.refine_core).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout rcProgram] in
set_option maxRecDepth 100000 in
theorem rcAddress : Genv.symbol_address targetEnv Source.dense.id.refine_core Ptrofs.zero =
    .Vptr rcBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout rcProgram] in
set_option maxRecDepth 100000 in
theorem rcDefinition : Genv.find_funct_ptr targetEnv rcBlock = some (.External rcFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `refine_core`, from the native contract.** Every CompCert Asm step from the
    entry of the external `refine_core` is realized by the bytes linked at that symbol: from
    any placement and any native state at its linked address that realizes the CompCert state
    in the sense of `AtCall`, every Kraken execution of the linked instructions (which call the
    linked `refine_cells` and `refine_trivial`) returns to the caller in a state that realizes
    CompCert's successor state in the sense of `AtReturn`. The step is silent. -/
theorem rc_bridge_of (native : RcAsm.RcNative rcExe) (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = rcExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 rcExe) (fun t => AtReturn p rs' m' t) s := by
  rw [rcAddress] at pc
  have h := external_bridge rcDefinition ?_ rfl rfl (rc_realizes_of native) p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if rcName = leafName ∧ rcSignature = leafSignature then FrameExternal
    else if rcName = cellsName ∧ rcSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if rcName = trivName ∧ rcSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if rcName = bcName ∧ rcSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if rcName = iaName ∧ rcSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if rcName = rcName ∧ rcSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if rcName = psName ∧ rcSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if rcName = puName ∧ rcSignature = puSignature then Footprint.Sem PutCore.spec
    else if rcName = caName ∧ rcSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem rcName rcSignature) se vs m t v m' at h
  have ne : ¬ (rcName = leafName ∧ rcSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne' : ¬ (rcName = cellsName ∧ rcSignature = cellsSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne'' : ¬ (rcName = trivName ∧ rcSignature = trivSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne3 : ¬ (rcName = bcName ∧ rcSignature = bcSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have ne4 : ¬ (rcName = iaName ∧ rcSignature = iaSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3, ite_eq_right ne4,
    ite_eq_left ⟨rfl, rfl⟩] at h

set_option maxRecDepth 100000 in
/-- **Bridge for `refine_core`.** `rc_bridge_of` with the Kraken contract `RcAsm.rc_native` of
    the linked bytes. -/
theorem rc_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.refine_core Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = rcExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 rcExe) (fun t => AtReturn p rs' m' t) s :=
  rc_bridge_of RcAsm.rc_native p pc step s entry call

end NautyVerified.Hybrid.Abi
