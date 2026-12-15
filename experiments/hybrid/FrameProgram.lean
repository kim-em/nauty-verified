import ExternalFrame
import ExternalCompile

namespace NautyVerified.Hybrid

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean Common.Events Common.Behaviors Common.ExternalCalls
open NautyVerified.Statement Hex.GraphIso

/-- The compiled caller delegates to the linked leaf's arbitrary-frame Kraken
    contract. The I/O providers are exactly the ones in the stock theorem. -/
def frameCalls : ExternalCalls where
  inlineAssembly := xi.inlineAssembly
  external := {
    sem := fun name sg => if name = leafName ∧ sg = leafSignature then FrameExternal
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
                          else extSem name sg
    properties := by
      intro name sg
      split
      · rename_i eq
        rw [eq.2, frameExternal_eq (fun _ => 0)]
        exact leaf_external_properties _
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
                      · exact extSem_properties _ _ }

theorem frameCalls_eq (oracle : MachineState → UInt64) : frameCalls = hybridCalls oracle := by
  apply congrArg (fun provider => ExternalCalls.mk provider xi.inlineAssembly)
  apply (ExternalFunctionsProvider.mk.injEq ..).mpr
  funext name sg
  rw [frameExternal_eq oracle]

/-- The whole-program result with an external contract that quantifies over all
    flat SysV entries representing the row. Successful compilation and this
    behavior theorem concern the same fixed CompCert Asm caller program. -/
theorem densenauty_frame_asm_correct
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins) {beh : program_behavior}
    (runs : program_behaves (X86.Asm.semantics Build.config frameCalls externalTarget) beh)
    (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) ∧
      SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t := by
  rw [frameCalls_eq (fun _ => 0)] at runs
  exact densenauty_external_asm_correct _ G hn hmax hk hins runs input

/-- Non-vacuity with the arbitrary-frame contract: for every input text and chunking,
    the compiled program has a terminating behaviour consistent with the input that
    writes the expected output and calls the shim only as it accepts. -/
theorem densenauty_frame_asm_reference
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config frameCalls externalTarget)
        (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧ Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t ∧ writes t = render (expected G) := by
  rw [frameCalls_eq (fun _ => 0)]
  exact densenauty_external_asm_reference _ G hn hmax hk hins

end NautyVerified.Hybrid
