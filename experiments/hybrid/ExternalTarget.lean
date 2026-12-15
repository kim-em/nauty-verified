import External
import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Proofs.RefineTrivial.Spec
import NautyVerified.Proofs.BestcellCore.Spec
import NautyVerified.Proofs.IsautomCore.Spec
import NautyVerified.Proofs.RefineCore.Spec
import NautyVerified.Proofs.PermsetCore.Spec
import NautyVerified.Proofs.PutCore.Spec
import NautyVerified.Proofs.CheapautomLeaf.Spec

namespace NautyVerified.Hybrid

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Proofs.Nextelement

def hybridCalls (oracle : MachineState → UInt64) : ExternalCalls where
  inlineAssembly := Statement.xi.inlineAssembly
  external := {
    sem := fun name sg => if name = leafName ∧ sg = leafSignature then LeafExternal oracle
                          else if name = cellsName ∧ sg = cellsSignature then
                            Footprint.Sem RefineCells.spec
                          else if name = trivName ∧ sg = trivSignature then
                            Footprint.Sem RefineTrivial.spec
                          else if name = bcName ∧ sg = bcSignature then
                            Footprint.Sem BestcellCore.spec
                          else if name = iaName ∧ sg = iaSignature then
                            Footprint.Sem IsautomCore.spec
                          else if name = rcName ∧ sg = rcSignature then
                            Footprint.Sem RefineCore.spec
                          else if name = psName ∧ sg = psSignature then
                            Footprint.Sem PermsetCore.spec
                          else if name = puName ∧ sg = puSignature then
                            Footprint.Sem PutCore.spec
                          else if name = caName ∧ sg = caSignature then
                            Footprint.Sem CheapautomLeaf.spec
                          else Statement.extSem name sg
    properties := by
      intro name sg
      split
      · rename_i eq
        rw [eq.2]
        exact leaf_external_properties oracle
      · split
        · rename_i eq
          rw [eq.2]
          exact Footprint.properties RefineCells.spec
        · split
          · rename_i eq
            rw [eq.2]
            exact Footprint.properties RefineTrivial.spec
          · split
            · rename_i eq
              rw [eq.2]
              exact Footprint.properties BestcellCore.spec
            · split
              · rename_i eq
                rw [eq.2]
                exact Footprint.properties IsautomCore.spec
              · split
                · rename_i eq
                  rw [eq.2]
                  exact Footprint.properties RefineCore.spec
                · split
                  · rename_i eq
                    rw [eq.2]
                    exact Footprint.properties PermsetCore.spec
                  · split
                    · rename_i eq
                      rw [eq.2]
                      exact Footprint.properties PutCore.spec
                    · split
                      · rename_i eq
                        rw [eq.2]
                        exact Footprint.properties CheapautomLeaf.spec
                      · exact Statement.extSem_properties _ _ }

abbrev targetEnv := Genv.globalenv externalTarget

private def leafBlock := (Genv.find_symbol targetEnv Source.dense.id.nextelement).getD (posOfNatDirect 1)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
set_option maxRecDepth 100000 in
private theorem leafAddress : Genv.symbol_address targetEnv Source.dense.id.nextelement Ptrofs.zero =
    .Vptr leafBlock Ptrofs.zero := by decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
set_option maxRecDepth 100000 in
private theorem leafDefinition : Genv.find_funct_ptr targetEnv leafBlock = some (.External leafFunction) := by
  rfl

omit [SentinelFree] in
set_option maxRecDepth 100000 in
/-- The real CompCert Asm CALL and external return, including its register
    clobbers and continuation. The external result is taken from the linked
    Kraken machine execution. -/
theorem external_call_returns (oracle : MachineState → UInt64) {caller index}
    (checked : checkedCall targetEnv caller index = true) (rs : X86.Asm.regset)
    (m : Common.Memory.mem) (r : _root_.Int) (pc : rs .PC =
      Genv.symbol_address targetEnv (posOfNatDirect caller) (siteOffset index))
    (leaf : LeafExternal oracle (Genv.to_senv targetEnv)
      [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)] m E0 (.Vint (ir r)) m) :
    ∃ final, Common.Smallstep.star (X86.Asm.step Build.config (hybridCalls oracle)) targetEnv
      (.State rs m) E0 (.State final m) ∧ final .PC = Val.offset_ptr (rs .PC) Ptrofs.one ∧
      final (.IR .RAX) = .Vint (ir r) := by
  let mid := X86.Asm.Pregmap.set .RA (Val.offset_ptr (rs .PC) Ptrofs.one)
    (X86.Asm.Pregmap.set .PC (Genv.symbol_address targetEnv Source.dense.id.nextelement Ptrofs.zero) rs)
  let final := X86.Asm.Pregmap.set .PC (mid .RA) (X86.Asm.set_pair (X86.Asm.loc_external_result leafSignature)
    (.Vint (ir r)) (X86.Asm.undef_caller_save_regs Build.config mid))
  have ret : X86.Asm.step Build.config (hybridCalls oracle) targetEnv (.State mid m) E0 (.State final m) := by
    apply X86.Asm.exec_step_external leafBlock leafFunction [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)]
      (.Vint (ir r)) mid m E0 final m _ leafDefinition _ _ rfl
    · change Genv.symbol_address targetEnv Source.dense.id.nextelement Ptrofs.zero = _
      exact leafAddress
    · exact arguments_at_call mid m
    · change (if leafName = leafName ∧ leafSignature = leafSignature then LeafExternal oracle else
        if leafName = cellsName ∧ leafSignature = cellsSignature then Footprint.Sem RefineCells.spec
        else if leafName = trivName ∧ leafSignature = trivSignature then Footprint.Sem RefineTrivial.spec
        else if leafName = bcName ∧ leafSignature = bcSignature then Footprint.Sem BestcellCore.spec
        else if leafName = iaName ∧ leafSignature = iaSignature then Footprint.Sem IsautomCore.spec
        else if leafName = rcName ∧ leafSignature = rcSignature then Footprint.Sem RefineCore.spec
        else if leafName = psName ∧ leafSignature = psSignature then Footprint.Sem PermsetCore.spec
        else if leafName = puName ∧ leafSignature = puSignature then Footprint.Sem PutCore.spec
        else if leafName = caName ∧ leafSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
        else Statement.extSem leafName leafSignature) _ _ _ _ _ _
      simpa using leaf
  exact ⟨final, .star_step _ _ _ _ _ _ (checked_call_steps _ checked rs m pc (hybridCalls oracle))
    (.star_step _ _ _ _ _ _ ret (.star_refl _) rfl) rfl, rfl, rfl⟩

/-- Apply the compiled CALL/return rule at a reached site with its source
    certificate and the argument injection provided by a caller simulation. -/
theorem target_returns_source_result (oracle : MachineState → UInt64) {caller index}
    (checked : checkedCall targetEnv caller index = true) (rs : X86.Asm.regset)
    {ge args source r f m} (cert : LeafResult ge args source r)
    (inj : Common.Memory.Mem.inject f source m)
    (arguments : Val.inject_list f args [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)])
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect caller) (siteOffset index)) :
    ∃ final, Common.Smallstep.star (X86.Asm.step Build.config (hybridCalls oracle)) targetEnv
      (.State rs m) E0 (.State final m) ∧ final .PC = Val.offset_ptr (rs .PC) Ptrofs.one ∧
      final (.IR .RAX) = .Vint (ir r) :=
  external_call_returns oracle checked rs m r pc
    (leaf_external_inject _ (external_of_leaf oracle cert (Genv.to_senv targetEnv)) inj arguments)

end NautyVerified.Hybrid
