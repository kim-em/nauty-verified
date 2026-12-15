import Mixed
import NautyVerified.Statement.DenseOf
import NautyVerified.Proofs.Top.Nauty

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

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notBc {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.bestcell_core) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := bestcell_recorded
  exact ok.2 R mem e

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notIa {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.isautom_core) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := isautom_recorded
  exact ok.2 R mem e

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notRc {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.refine_core) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := refine_core_recorded
  exact ok.2 R mem e

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notPs {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.permset_core) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := ps_recorded
  exact ok.2 R mem e

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notPu {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.nv_put_core) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := pu_recorded
  exact ok.2 R mem e

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem notCa {args k m} (ok : Proofs.Nextelement.Ordinary (.Callstate (.Internal Source.dense.fn.cheapautom) args k m)) :
    False := by
  obtain ⟨R, mem, e⟩ := ca_recorded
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
      | bc => exact False.elim (notBc ok)
      | ia => exact False.elim (notIa ok)
      | rc => exact False.elim (notRc ok)
      | ps => exact False.elim (notPs ok)
      | pu => exact False.elim (notPu ok)
      | ca => exact False.elim (notCa ok)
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
    | bc _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notBc ok)
      | bc _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
    | ia _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notIa ok)
      | ia _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
    | rc _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notRc ok)
      | rc _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
    | ps _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notPs ok)
      | ps _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
    | pu _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notPu ok)
      | pu _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
    | ca _ _ _ _ _ sem =>
      cases h₂ with
      | ordinary ok => exact False.elim (notCa ok)
      | ca _ _ _ _ _ sem' =>
        obtain ⟨-, rfl, rfl⟩ := sem_det sem sem'
        exact ⟨.match_traces_E0, fun _ => rfl⟩
  · intro s t s' h
    cases h with
    | ordinary _ step => exact det.sd_traces _ _ _ step
    | foreign => exact Nat.zero_le _
    | cells => exact Nat.zero_le _
    | triv => exact Nat.zero_le _
    | bc => exact Nat.zero_le _
    | ia => exact Nat.zero_le _
    | rc => exact Nat.zero_le _
    | ps => exact Nat.zero_le _
    | pu => exact Nat.zero_le _
    | ca => exact Nat.zero_le _
  · intro s r final t s' h
    cases h with
    | ordinary _ step => exact det.sd_final_nostep _ _ final _ _ step
    | foreign => cases final
    | cells => cases final
    | triv => cases final
    | bc => cases final
    | ia => cases final
    | rc => cases final
    | ps => cases final
    | pu => cases final
    | ca => cases final

omit [SentinelFree] in
private theorem mixed_norm (choose : MachineState → UInt64) : NormSteps (mixed choose) := by
  intro s s' t h
  change mixedStep choose xi _ s t s' at h
  change mixedStep choose xi _ s (norm t) s'
  cases h with
  | ordinary ok step => exact .ordinary ok (step_norm step)
  | foreign _ _ _ _ _ _ _ readable run => exact .foreign _ _ _ _ _ _ _ readable run
  | cells _ _ _ _ _ sem => exact .cells _ _ _ _ _ sem
  | triv _ _ _ _ _ sem => exact .triv _ _ _ _ _ sem
  | bc _ _ _ _ _ sem => exact .bc _ _ _ _ _ sem
  | ia _ _ _ _ _ sem => exact .ia _ _ _ _ _ sem
  | rc _ _ _ _ _ sem => exact .rc _ _ _ _ _ sem
  | ps _ _ _ _ _ sem => exact .ps _ _ _ _ _ sem
  | pu _ _ _ _ _ sem => exact .pu _ _ _ _ _ sem
  | ca _ _ _ _ _ sem => exact .ca _ _ _ _ _ sem

/-- For every graph in the dense harness domain, the search with the machine-code leaf
    terminates with exactly the reference output. This semantics marshals each row
    into a fresh machine frame and uses Clight for the surrounding search. -/
theorem densenauty_mixed_correct (choose : MachineState → UInt64)
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins)
    {beh : program_behavior} (runs : program_behaves (mixed choose) beh) (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) := by
  obtain ⟨t, h1, h2, -⟩ := behavior_of_reference_run (ib := Source.dense.id.nv_inbuf)
    (ob := Source.dense.id.nv_outbuf) (determinate_mixed choose) (mixed_norm choose) (by
      intro s cs hs hc
      obtain ⟨m, init⟩ := init_mem_some
      obtain ⟨t, v, last, steps, rfl, ⟨σ, hσ⟩, hok, hw⟩ :=
        Proofs.Top.main_ok G ins s cs hins hn hmax hk hs hc [] m ⟨rfl, init⟩ .Kstop trivial
      obtain ⟨sF, run, final⟩ := mixedStar choose xi_respects steps (Found.initial (initial_main init))
        (SameContents.SameState.refl _)
      cases final with
      | ret _ _ same₀ =>
      rename_i last'
      have endState : (mixed choose).final_state (.Returnstate (.Vint (Word.ir 0)) .Kstop last')
          (Word.ir 0) := .intro _ last'
      exact ⟨_, _, t, initial_main init, run, endState, by rw [hσ]; rfl, hok, hw⟩) runs input
  exact ⟨t, h1, h2⟩

end NautyVerified.Hybrid
