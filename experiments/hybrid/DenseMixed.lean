import Mixed
import NautyVerified.Statement.DenseOf

namespace NautyVerified.Hybrid

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Behaviors
open CompCert4Lean.Common.Events CompCert4Lean.Common.Smallstep CompCert4Lean.Common.Values
open NautyVerified.Statement Hex.GraphIso

/-- Clight for the surrounding dense program and a concrete Kraken execution at each leaf call. -/
def mixed (choose : MachineState → UInt64) : semantics :=
  {L with step := mixedStep choose xi}

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notCells {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.refine_cells) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := cells_recorded
  exact ok.2 R mem e

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notTriv {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.refine_trivial) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := triv_recorded
  exact ok.2 R mem e

omit [SentinelFree] in
private theorem determinate_mixed (choose : MachineState → UInt64) : determinate (mixed choose) := by
  let det := L_determinate Source.dense.locals
  refine ⟨?_, ?_, det.sd_initial_determ, ?_, det.sd_final_determ⟩
  · intro s t a u b h₁ h₂
    cases h₁ with
    | ordinary ok h =>
      cases h₂ with
      | ordinary _ h' => exact det.sd_determ _ _ _ _ _ h h'
      | foreign => exact False.elim (ok.1 rfl)
      | cells => exact False.elim (notCells ok)
      | triv => exact False.elim (notTriv ok)
    | foreign _ _ _ _ _ _ _ _ run =>
      cases h₂ with
      | ordinary ok => exact False.elim (ok.1 rfl)
      | foreign _ _ _ _ _ _ _ _ run' =>
        cases run.unique run'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
    | cells _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notCells ok)
      | cells _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
    | triv _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notTriv ok)
      | triv _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
  · intro s t s' h
    cases h with
    | ordinary _ step => exact det.sd_traces _ _ _ step
    | foreign => exact Nat.zero_le _
    | cells => exact Nat.zero_le _
    | triv => exact Nat.zero_le _
  · intro s r final t s' h
    cases h with
    | ordinary _ step => exact det.sd_final_nostep _ _ final _ _ step
    | foreign => cases final
    | cells => cases final
    | triv => cases final

omit [SentinelFree] in
private theorem mixed_first_match (choose : MachineState → UInt64) : FirstStepsAgree (mixed choose) := by
  intro s a b t u ts us l r pre integer vt vu
  cases l with
  | ordinary ok step =>
    cases r with
    | ordinary _ next => exact first_match (P := Source.dense.locals) step next pre integer vt vu
    | foreign => exact False.elim (ok.1 rfl)
    | cells => exact False.elim (notCells ok)
    | triv => exact False.elim (notTriv ok)
  | foreign _ _ _ _ _ _ _ _ run =>
    cases r with
    | ordinary ok => exact False.elim (ok.1 rfl)
    | foreign _ _ _ _ _ _ _ _ run' =>
      cases run.unique run'
      exact ⟨rfl, rfl⟩
  | cells _ _ _ _ _ sem =>
    cases r with
    | ordinary ok => exact False.elim (notCells ok)
    | cells _ _ _ _ _ sem' =>
      obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
      exact ⟨rfl, rfl⟩
  | triv _ _ _ _ _ sem =>
    cases r with
    | ordinary ok => exact False.elim (notTriv ok)
    | triv _ _ _ _ _ sem' =>
      obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
      exact ⟨rfl, rfl⟩

/-- For every graph in the dense harness domain, the search with the machine-code leaf
    terminates with exactly the reference output. This semantics marshals each row
    into a fresh machine frame and uses Clight for the surrounding search. -/
theorem densenauty_mixed_correct (choose : MachineState → UInt64)
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins)
    {beh : program_behavior} (runs : program_behaves (mixed choose) beh) (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) := by
  refine behavior_of_reference_run (determinate_mixed choose) (mixed_first_match choose) ?_ runs input
  intro s hs
  obtain ⟨W, hW, hpre⟩ := Proofs.IO.segs_of_input hs
  obtain ⟨m, init⟩ := init_mem_some
  obtain ⟨t, v, last, steps, rfl, reads, output, loads⟩ :=
    Proofs.Top.main_ok G ins W hW hins hn hmax hk [] m ⟨rfl, init⟩ .Kstop trivial
  obtain ⟨sF, run, final⟩ := mixedStar choose xi_respects steps (Found.initial (initial_main init))
    (SameContents.SameState.refl _)
  cases final with
  | ret _ _ same₀ =>
  rename_i last'
  have endState : (mixed choose).final_state (.Returnstate (.Vint (Word.ir 0)) .Kstop last') (Word.ir 0) :=
    .intro _ last'
  exact ⟨_, _, t, initial_main init, run, endState, by rw [reads]; exact hpre, loads, output⟩

end NautyVerified.Hybrid
