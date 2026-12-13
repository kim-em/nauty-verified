import ExternalClight
import ExternalPipeline

namespace NautyVerified.Hybrid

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
theorem densenauty_external_asm_reference (oracle : MachineState → UInt64)
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget)
        (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧ Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t ∧ writes t = render (expected G) :=
  reference_behaves_of (external_forward oracle) (densenauty_external_refRuns oracle G hn hmax hk hins)

/-- Every input-consistent behavior of the compiled CompCert assembly with
    the linked instructions as its external-call provider produces the
    full output of dense nauty's reference search. -/
theorem densenauty_external_asm_correct (oracle : MachineState → UInt64)
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins)
    {beh : program_behavior}
    (runs : program_behaves (X86.Asm.semantics Build.config (hybridCalls oracle) externalTarget) beh)
    (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) ∧
      SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t := by
  obtain ⟨source, sourceRuns, improves⟩ :=
    backward_simulation_behavior_improves _ _ (external_backward oracle) beh runs
  rcases improves with rfl | ⟨trace, rfl, rest, rfl⟩
  · exact densenauty_external_clight_correct oracle G hn hmax hk hins sourceRuns input
  · obtain ⟨_, impossible, _⟩ :=
      densenauty_external_clight_correct oracle G hn hmax hk hins sourceRuns (consistent_prefix input)
    cases impossible

end NautyVerified.Hybrid
