import RcMid

/-!
# The main loop

`rc_iter`: one iteration from 142, for the model's `pick = some c` and `step P c s = some s'`:
`rc_front`, then `rc_triv` (a trivial cell) or `rc_mid` and `rc_cells`, back to `.Lloop` (162)
with the invariant for `s'`.

`rc_loop`: by induction on the fuel, when the model's `loop P k s = some sf`, from `.Lloop`
(162) with the invariant for `s` the routine reaches `.Lend` (294) with the invariant for `sf`.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (cellEnd mash)
open NautyVerified.RefineCore (pick step LabOk)
set_option linter.deprecated false

variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 1000000 in
/-- One main-loop iteration from 142 (`*numcells < n`, `0 ≤ hint < n`) for the model's step. -/
theorem rc_iter {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    {s : NautyVerified.RefineCore.St} {d : MachineData} (hI : Inv L m1 lv mm DF P s d) (Q : MachineState → Prop)
    (h0 : 0 ≤ s.hint) (hh : s.hint < P.n) (c : Nat) (hp : pick P.m s.active s.hint.toNat = some c)
    (s' : NautyVerified.RefineCore.St) (hs : step P c s = some s')
    (hK : ∀ d', Inv L m1 lv mm DF P s' d' → At 162 d' Q) : At 166 d Q := by
  have ok := hI.ok
  have hm := ok.m_lt
  have hn := ok.n_lt
  obtain ⟨hc, hlab, hsp, hst⟩ := step_some P c s s' hs
  have hce : c ≤ cellEnd s.ptn P.level (P.n - c) c :=
    (cellEnd_lt s.ptn P.level (P.n - c) c (by omega)).1
  refine rc_front hI Q h0 hh (fun hp' => by rw [hp] at hp'; cases hp')
    (fun c' hp' => by rw [hp] at hp'; cases hp'; exact ⟨hc, hsp⟩) ?_
  intro c' hp' d' hI' hrcx hrdx
  rw [hp] at hp'; cases hp'
  generalize he : cellEnd s.ptn P.level (P.n - c) c = e at hce hsp hst hrdx
  by_cases hec : e = c
  · subst hec
    rw [if_pos rfl]
    rw [if_pos rfl] at hst
    exact rc_triv hI' Q e hrcx hc h0 hh (by show mash _ _ < 2 ^ 63; exact Nat.lt_trans (mash_lt _ _) (by decide))
      s' hst hK
  · rw [if_neg hec]
    rw [if_neg (Ne.symm hec)] at hst
    have hPn : P.n = L.n := hI.pn
    have hPm : P.m = L.m := hI.pm
    refine rc_mid hI' Q c e hrcx hrdx hce hsp hlab ?_
    intro d'' hI'' hak hKm hrax hrdx' hr10 hr11
    unfold NautyVerified.RefineCore.nontrivial at hst
    dsimp only at hst
    split at hst
    · cases hst
    rename_i cc hrun
    simp only [Option.some.injEq] at hst
    subst hst
    exact rc_cells hI'' Q _ _ c e hrax hrdx' hr10 hr11 (by omega) (by omega) hce (by omega)
      (by show mash _ _ < 2 ^ 63; exact Nat.lt_trans (mash_lt _ _) (by decide)) cc hrun hK

/-- The main loop from `.Lloop` (162) for the model's `loop` with fuel `k`. -/
theorem rc_loop {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    (Q : MachineState → Prop) :
    ∀ (k : Nat) (s sf : NautyVerified.RefineCore.St) (d : MachineData),
      NautyVerified.RefineCore.loop P k s = some sf → Inv L m1 lv mm DF P s d →
      (∀ d', Inv L m1 lv mm DF P sf d' → At 294 d' Q) → At 162 d Q := by
  intro k
  induction k with
  | zero =>
    intro s sf d hl hI hK
    unfold NautyVerified.RefineCore.loop at hl
    by_cases hnc : s.numcells < P.n
    · rw [if_pos hnc] at hl; cases hl
    · rw [if_neg hnc] at hl
      cases hl
      exact rc_head hI Q (fun _ d' h => hK d' h) (fun h => absurd h hnc)
  | succ k ih =>
    intro s sf d hl hI hK
    unfold NautyVerified.RefineCore.loop at hl
    refine rc_head hI Q ?_ ?_
    · intro hge d' hI'
      rw [if_neg (by omega)] at hl
      cases hl
      exact hK d' hI'
    · intro hlt d' hI'
      rw [if_pos hlt] at hl
      by_cases hh : 0 ≤ s.hint ∧ s.hint < P.n
      · rw [if_neg (by simpa using hh)] at hl
        cases hp : pick P.m s.active s.hint.toNat with
        | none =>
          rw [hp] at hl
          refine rc_front hI' Q hh.1 hh.2 (fun _ d'' h => ?_) (fun c hc => by rw [hp] at hc; cases hc)
            (fun c hc => by rw [hp] at hc; cases hc)
          cases hl
          exact hK d'' h
        | some c =>
          rw [hp] at hl
          dsimp only at hl
          cases hs : step P c s with
          | none => rw [hs] at hl; cases hl
          | some s' =>
            rw [hs] at hl
            dsimp only at hl
            exact rc_iter hI' Q hh.1 hh.2 c hp s' hs (fun d'' h => ih s' sf d'' hl h hK)
      · rw [if_pos (by simpa using hh)] at hl
        cases hl

end NautyVerified.Hybrid.RcAsm
