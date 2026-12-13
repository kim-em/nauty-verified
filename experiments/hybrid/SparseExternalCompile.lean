import SparseExternalClight
import SparseExternalPipeline

namespace NautyVerified.Hybrid.Sparse

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean Cfrontend Common.AST Common.Behaviors
open NautyVerified.Statement Hex.GraphIso

/-- When compiling the externalized Clight callers yields the fixed target,
    the CompCert simulation applies with the proved Kraken provider. -/
theorem external_backward_of_compile (oracle : MachineState → UInt64)
    (compiled : compileExternal = .OK externalTarget) :
    Common.Smallstep.backward_simulation (Clight.semantics2 (hybridCalls oracle) externalSource)
      (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget) :=
  Driver.Compiler.transf_clight2_program_correct _ _ _ _ _ _ _ _ compiled

/-- The externalized Clight and the fixed abstract assembly program have
    CompCert's backward simulation with the Kraken leaf provider. -/
theorem external_backward (oracle : MachineState → UInt64) :
    Common.Smallstep.backward_simulation (Clight.semantics2 (hybridCalls oracle) externalSource)
      (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget) :=
  external_backward_of_compile oracle compileExternal_eq

/-- Every input-consistent behavior of the compiled CompCert assembly with
    the linked instructions as its external-call provider produces the
    full output of sparse nauty's reference search. -/
theorem sparsenauty_external_asm_correct (oracle : MachineState → UInt64) (reg : SgRegistered)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins)
    {beh : program_behavior}
    (runs : program_behaves (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget) beh)
    (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) := by
  obtain ⟨source, sourceRuns, improves⟩ :=
    backward_simulation_behavior_improves _ _ (external_backward oracle) beh runs
  rcases improves with rfl | ⟨trace, rfl, rest, rfl⟩
  · exact sparsenauty_external_clight_correct oracle reg G hn hmax hk hins sourceRuns input
  · obtain ⟨_, impossible, _⟩ :=
      sparsenauty_external_clight_correct oracle reg G hn hmax hk hins sourceRuns (consistent_prefix input)
    cases impossible

/-- The sparse whole-program result with the arbitrary-frame Kraken contract and the
    footprint semantics of `refine_sg_pure`. -/
theorem sparsenauty_frame_asm_correct (reg : SgRegistered)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins) {beh : program_behavior}
    (runs : program_behaves (X86.Asm.semantics Build.config frameCalls externalTarget) beh)
    (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) := by
  rw [frameCalls_eq (fun _ => 0)] at runs
  exact sparsenauty_external_asm_correct _ reg G hn hmax hk hins runs input

end NautyVerified.Hybrid.Sparse
