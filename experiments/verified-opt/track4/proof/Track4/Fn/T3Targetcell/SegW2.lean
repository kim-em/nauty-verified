import Track4.Fn.T3Targetcell.SegWLib

/-!
# `SegW2`: `.Ltc_W2` (`workset[w .. whi] = 0`) to `.Ltc_W3`
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq cond_g64 toInt_ofNat64 idx_addrK ofNat64_add_one)

variable [WellFormedLayout t3tcProg]

private theorem wClear_stop (hi k w : Nat) (ws : Nat → BitVec 64) (hw : ¬ w ≤ hi) :
    wClear hi k w ws = ws := by
  cases k <;> simp [wClear, hw]

set_option maxHeartbeats 1000000 in
private theorem w2_exit (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (st v2 w lo hi : Nat) (ha : At t P s fr d) (hm : MapW2 P st v2 w lo hi d) (hw : hi < w)
    (hw2 : w ≤ hi + 1) (hM : hi < P.M) (hMlt : P.M < 33554432) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW3 ∧ At t P s fr st'.data ∧ MapW3 P st v2 st lo hi st'.data)
      ⟨d, tA kW2⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (!sf.zf && (sf.sf == sf.of)) = true := by
    simp (config := {zetaDelta := true}) only [hm.r9, hm.r8, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_true_eq]; omega
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  simp only [hc, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ha.kcCongr rfl rfl rfl ha.mem,
    ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, hm.c.rax, hm.rdi, hm.r8, hm.r10⟩⟩

set_option maxHeartbeats 1000000 in
private theorem w2_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (st v2 w lo hi : Nat) (ha : At t P s fr d) (hm : MapW2 P st v2 w lo hi d) (hw : w ≤ hi)
    (hM : hi < P.M) (hMlt : P.M < 33554432) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW2 ∧ At t P { s with ws := upd s.ws w 0 } fr st'.data ∧
        MapW2 P st v2 (w + 1) lo hi st'.data)
      ⟨d, tA kW2⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (!sf.zf && (sf.sf == sf.of)) = false := by
    simp (config := {zetaDelta := true}) only [hm.r9, hm.r8, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F, hF⟩ := ws_load ha.mem (i := w) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.r10, hm.r9, idx_addrK 8 w (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hm.r10, hm.r9, idx_addrK 8 w (by omega), ← cellAddr]
  have hmem := ws_store ha.mem (i := w) (by omega) 0#64
  generalize Mem.storeInt d.dmem (cellAddr 8 P.pS w) 8 (0#64).toInt = dm at hmem ⊢
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ha.kcCongr rfl rfl rfl hmem,
    ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, ?_, hm.rdi, hm.r8, hm.r10⟩⟩
  simp (config := {zetaDelta := true}) only [hm.r9, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  exact ofNat64_add_one w

private theorem w2_loop (t : MachineData) (P : TP) (fr : SF → Int) (st v2 lo hi : Nat)
    (hM : hi < P.M) (hMlt : P.M < 33554432) :
    ∀ (k w : Nat) (s : St) (d : MachineData), At t P s fr d → MapW2 P st v2 w lo hi d →
      w ≤ hi + 1 → hi + 1 - w ≤ k →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW3 ∧ At t P { s with ws := wClear hi k w s.ws } fr st'.data ∧
        MapW3 P st v2 st lo hi st'.data)
      ⟨d, tA kW2⟩ := by
  intro k
  induction k with
  | zero =>
    intro w s d ha hm hw hk
    rw [wClear_stop hi 0 w s.ws (by omega)]
    exact w2_exit t P s fr d st v2 w lo hi ha hm (by omega) hw hM hMlt
  | succ k ih =>
    intro w s d ha hm hw hk
    by_cases hwh : w ≤ hi
    · rw [show wClear hi (k + 1) w s.ws = wClear hi k (w + 1) (upd s.ws w 0) by
        simp [wClear, hwh]]
      refine eventually_trans _ _ _ _ (w2_step t P s fr d st v2 w lo hi ha hm hwh hM hMlt) ?_
      rintro st' ⟨hpc, ha', hm'⟩
      have := ih (w + 1) { s with ws := upd s.ws w 0 } st'.data ha' hm' (by omega) (by omega)
      rw [← hpc] at this
      exact this
    · rw [wClear_stop hi (k + 1) w s.ws hwh]
      exact w2_exit t P s fr d st v2 w lo hi ha hm (by omega) hw hM hMlt

/-- **`SegW2`** proved. -/
theorem segW2_ok : SegW2 := by
  intro t P s fr d k st v2 w lo hi hfx ha hm _ hw hM hk
  exact w2_loop t P fr st v2 lo hi hM hfx.Mlt k w s d ha hm hw hk

end Track3.Targetcell
