import SgBridge
import CaBridge

/-!
# The bridge for `cheapautom_sg`

`ca_bridge`: every CompCert Asm step from the entry of the external `cheapautom_sg` of the
sparse `externalTarget` is realized by every Kraken execution of the linked bytes
(`sparseCaProgram`, decoded from the sparse hybrid ELF in `SparseCaPrograms.lean`; `SparseTrack2`
uses `sparseCaLayout`) from every native state related to the CompCert state by `Abi.AtCall`, and
the execution ends in `Abi.AtReturn`, as `Abi.ca_bridge` for dense. `sparseCaProgram` is dense
`cheapautom`'s `caBody` behind the label `cheapautom_sg` (`sparseCaProgram_eq`), so the
realization is `Abi.ca_realizes_sparse` (CaLinked.lean). `cheapautom_sg` is reached only through
nauty's `dispatch_sparse` table; the bridge starts from CompCert's state at the external's entry.
-/

namespace NautyVerified.Hybrid.Sparse

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq

/-- The block of the external `cheapautom_sg` in the compiled sparse program. -/
def caBlock := (Genv.find_symbol targetEnv Source.sparse.id.cheapautom_sg).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem caAddress : Genv.symbol_address targetEnv Source.sparse.id.cheapautom_sg Ptrofs.zero =
    .Vptr caBlock Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem caDefinition : Genv.find_funct_ptr targetEnv caBlock = some (.External caSgFunction) := by
  rfl

variable [Kraken.WellFormedLayout sparseCaProgram] [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000 in
/-- **Bridge for `cheapautom_sg`.** Every CompCert Asm step from the entry of the external
    `cheapautom_sg` of the sparse program is realized by the bytes linked at that symbol (reached through `dispatch_sparse`): from
    any placement and any native state at its linked address that realizes the CompCert state in
    the sense of `AtCall`, every Kraken execution of the linked instructions returns to the caller
    in a state that realizes CompCert's successor state in the sense of `AtReturn`. The step is
    silent. -/
theorem ca_bridge (p : Abi.Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.sparse.id.cheapautom_sg Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = Abi.sparseCaExe.addrOf 0) (call : Abi.AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 Abi.sparseCaExe) (fun t => Abi.AtReturn p rs' m' t) s := by
  rw [caAddress] at pc
  have h := Abi.external_bridge caDefinition ?_ rfl rfl Abi.ca_realizes_sparse p pc step s entry call
  · exact ⟨h.1, eventually_weaken _ _ _ _ (fun _ h => h.1) h.2⟩
  intro se vs m t v m' h
  change (if caSgName = leafName ∧ caSignature = leafSignature then FrameExternal
    else if caSgName = sgName ∧ caSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if caSgName = bcsgName ∧ caSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if caSgName = puName ∧ caSignature = puSignature then Footprint.Sem PutCore.spec
    else if caSgName = igName ∧ caSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if caSgName = caSgName ∧ caSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem caSgName caSignature) se vs m t v m' at h
  have n0 : ¬ (caSgName = leafName ∧ caSignature = leafSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n1 : ¬ (caSgName = sgName ∧ caSignature = sgSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n2 : ¬ (caSgName = bcsgName ∧ caSignature = bcsgSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n3 : ¬ (caSgName = puName ∧ caSignature = puSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  have n4 : ¬ (caSgName = igName ∧ caSignature = igSignature) := fun e => by
    have := e.1; revert this; decide +kernel
  rwa [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_left ⟨rfl, rfl⟩] at h

end NautyVerified.Hybrid.Sparse
