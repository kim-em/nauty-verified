import Track4.Fn.T3Targetcell.SegHLib

/-!
# `t3_targetcell`: S's inner loop (`.Ltc_Sscan`, `SegSscan`) (agent KA)
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)
open Track3.Targetcell.KA

set_option maxRecDepth 100000
set_option linter.deprecated false

section
variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- One step of `.Ltc_Sscan` at `j < n`. -/
private theorem ss_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hP : Fx P) (hA : At t P s fr d) (j nnt : Nat) (hj : j < P.n)
    (hM : MapS P j nnt d)
    (hX : THide (P.ptn j ≤ P.level → ∀ d' : MachineData, At t P s fr d' → MapS P j nnt d' →
      Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kSnext⟩))
    (hK : THide ((P.level : Int) < P.ptn j → ∀ d' : MachineData, At t P s fr d' →
      MapS P (j + 1) nnt d' → Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kSscan⟩)) :
    Eventually (step1 t3tcProg.toExecutable) Q ⟨d, tA kSscan⟩ := by
  have hn := hP.nlt
  obtain ⟨F, hF⟩ := ptn_load hA.mem hj
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp j := by
    rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr]
  have e3 : (BitVec.ofInt 32 (P.ptn j)).toInt = P.ptn j := by
    have := hP.ptn _ hj
    exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hM.r13, hM.rax, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  have hcnd : (st2.sf != st2.of || st2.zf) = decide (P.ptn j ≤ (P.level : Int)) := by
    rw [← hst2]
    simp only
    rw [Track3.Refine.cond_le32]
    simp only [Track3.Refine.ofNat32_toNat, hM.rcx, ofInt_ofBytes_toBytes 32 4 rfl, e3,
      Track3.Refine.toInt_ofNat32 hP.levlt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : P.ptn j ≤ (P.level : Int)
  · simp only [decide_eq_true hg, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out hg _ (hA.ka_congr rfl rfl rfl rfl) (hM.ka_rax rfl rfl rfl rfl rfl rfl rfl hM.rax)
  · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine hK.out (by omega) _ (hA.ka_congr rfl rfl rfl rfl)
      (hM.ka_rax rfl rfl rfl rfl rfl rfl rfl ?_)
    tsimp
    rw [hM.rax]; exact Track3.Refine.ofNat64_add_one j

/-- `.Ltc_Sscan` by induction on `cellEnd`'s fuel. -/
private theorem ss_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P)
    (nnt : Nat) : ∀ (k j j' : Nat) (d : MachineData), At t P s fr d → MapS P j nnt d →
      j < P.n → cellEnd P.par k j = some j' →
      Eventually (step1 t3tcProg.toExecutable)
        (fun st => st.pc = tA kSnext ∧ At t P s fr st.data ∧ MapS P j' nnt st.data)
        ⟨d, tA kSscan⟩ := by
  have hlast := hP.ptnLast
  intro k
  induction k with
  | zero =>
    intro j j' d hA hM hj hc
    rw [cellEnd] at hc
    refine ss_step t P s fr d hP hA j nnt hj hM (THide.mk fun hle d' hA' hM' => ?_)
      (THide.mk fun hlt _ _ _ => by
        rw [if_pos (show P.par.ptn j > P.par.level from hlt)] at hc; exact absurd hc (by simp))
    rw [if_neg (show ¬ P.par.ptn j > P.par.level from fun h => by
      simp only [TP.par_ptn, TP.par_level] at h; omega)] at hc
    cases hc
    exact .done _ ⟨rfl, hA', hM'⟩
  | succ k ih =>
    intro j j' d hA hM hj hc
    rw [cellEnd] at hc
    refine ss_step t P s fr d hP hA j nnt hj hM (THide.mk fun hle d' hA' hM' => ?_)
      (THide.mk fun hlt d' hA' hM' => ?_)
    · rw [if_neg (show ¬ P.par.ptn j > P.par.level from fun h => by
        simp only [TP.par_ptn, TP.par_level] at h; omega)] at hc
      cases hc
      exact .done _ ⟨rfl, hA', hM'⟩
    · rw [if_pos (show P.par.ptn j > P.par.level from hlt)] at hc
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hlt; omega
      exact ih (j + 1) j' d' hA' hM' hj1 hc

/-- **S's inner loop**: `SegSscan`. -/
theorem segSscan_ok : SegSscan := by
  intro t P s fr d k j j' nnt hP hA hM hj hc
  exact ss_loop t P s fr hP nnt k j j' d hA hM hj hc

end

end Track3.Targetcell
