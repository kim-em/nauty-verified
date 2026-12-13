import SparseExternalClight
import SparseExternalPipeline

namespace NautyVerified.Hybrid.Sparse

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean Cfrontend Common.AST Common.Behaviors
open NautyVerified.Statement Hex.GraphIso

/-- `Statement.reference_behaves` for any semantics: through a forward
    simulation, each reference execution is a behaviour of the target that is
    consistent with the input for the chunking it was run on. -/
theorem reference_behaves_of {L L₂ : Common.Smallstep.semantics} {ib ob : ident} {ins : List _root_.Int}
    {out : List Nat} (hsim : Common.Smallstep.forward_simulation L L₂)
    (hex : RefRuns L ib ob ins (Lib.Integers.Int.repr .Z0) out) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves L₂ (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧ Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      SysOK ib ob t ∧ writes t = out := by
  intro s cs hs hc
  obtain ⟨s₀, sF, t₀, hinit, hstar, hfin, hr₀, hok, hw⟩ := hex s cs hs hc
  have hbeh : program_behaves L (.Terminates t₀ (Lib.Integers.Int.repr .Z0)) :=
    .program_runs s₀ _ hinit (.state_terminates t₀ sF _ hstar hfin)
  obtain ⟨beh₂, hbeh₂, himp⟩ := forward_simulation_behavior_improves _ _ hsim _ hbeh
  rcases himp with rfl | ⟨t, h, _⟩
  · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hr₀
    have hr : (inRun ⟨Cells.none, cs⟩ t₀).isSome := by rw [inRunS_inRun hσ]; rfl
    exact ⟨t₀, hbeh₂, hr, ⟨s, cs, hs, hc, hr⟩, hok, hw⟩
  · cases h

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

/-- The forward simulation from the externalized Clight to the fixed abstract
    assembly program, with the Kraken leaf provider. -/
theorem external_forward (oracle : MachineState → UInt64) :
    Common.Smallstep.forward_simulation (Clight.semantics2 (hybridCalls oracle) externalSource)
      (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget) :=
  Driver.Compiler.transf_clight2_program_forward _ _ _ _ _ _ _ _ compileExternal_eq

/-- Non-vacuity at CompCert Asm with the hybrid externals: for every input text
    and chunking, the compiled program has a terminating behaviour consistent
    with the input that writes the expected output. -/
theorem sparsenauty_external_asm_reference (oracle : MachineState → UInt64) (reg : SgRegistered)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget)
        (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧ Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      SysOK Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf t ∧ writes t = render (expectedSparse G) :=
  reference_behaves_of (external_forward oracle) (sparsenauty_external_refRuns oracle reg G hn hmax hk hins)

/-- Every input-consistent behavior of the compiled CompCert assembly with
    the linked instructions as its external-call provider produces the
    full output of sparse nauty's reference search. -/
theorem sparsenauty_external_asm_correct (oracle : MachineState → UInt64) (reg : SgRegistered)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins)
    {beh : program_behavior}
    (runs : program_behaves (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget) beh)
    (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) ∧
      SysOK Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf t := by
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
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) ∧
      SysOK Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf t := by
  rw [frameCalls_eq (fun _ => 0)] at runs
  exact sparsenauty_external_asm_correct _ reg G hn hmax hk hins runs input

/-- Non-vacuity with the arbitrary-frame contract: for every input text and chunking,
    the compiled program has a terminating behaviour consistent with the input that
    writes the expected output and calls the shim only as it accepts. -/
theorem sparsenauty_frame_asm_reference (reg : SgRegistered)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config frameCalls externalTarget)
        (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧ Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      SysOK Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf t ∧ writes t = render (expectedSparse G) := by
  rw [frameCalls_eq (fun _ => 0)]
  exact sparsenauty_external_asm_reference _ reg G hn hmax hk hins

end NautyVerified.Hybrid.Sparse
