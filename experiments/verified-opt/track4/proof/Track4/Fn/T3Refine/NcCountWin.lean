import Track4.Fn.T3Refine.NcCountLib

/-!
# The window popcount loop `.Ln_word` (K4)

`cnt += POPCOUNT(workset[wlo+wn+k] & row[wlo+wn+k])` for `k = -wn .. -1` (`rcx`), bottom-tested.
Kraken's `popcnt` is `BitVec.cpop`; the sum is P1's `winCount` (`ncPS_win`, `rfl`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The partial window sum over the first `j` words. -/
def ncPS (P : TP) (ws : Nat → BitVec 64) (wlo v j : Nat) : Nat :=
  ((List.range j).map fun k => (ws (wlo + k) &&& P.gw (P.M * v + wlo + k)).cpop.toNat).sum

theorem ncPS_zero (P : TP) (ws : Nat → BitVec 64) (wlo v : Nat) : ncPS P ws wlo v 0 = 0 := rfl

theorem ncPS_succ (P : TP) (ws : Nat → BitVec 64) (wlo v j : Nat) :
    ncPS P ws wlo v (j + 1) = ncPS P ws wlo v j + (ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop.toNat := by
  simp [ncPS, List.range_succ]

theorem ncPS_le (P : TP) (ws : Nat → BitVec 64) (wlo v : Nat) : ∀ j, ncPS P ws wlo v j ≤ 64 * j
  | 0 => by simp [ncPS_zero]
  | j + 1 => by
    rw [ncPS_succ]
    have := ncPS_le P ws wlo v j
    have := BitVec.toNat_cpop_le (ws (wlo + j) &&& P.gw (P.M * v + wlo + j))
    omega

theorem ncPS_win (P : TP) (ws : Nat → BitVec 64) (wlo wn v : Nat) :
    ncPS P ws wlo v wn = winCount P.par ws wlo wn v := rfl

variable [WellFormedLayout t3Prog]
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_word_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn sum : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j < wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 sum)
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) (hsum : sum ≤ 64 * j) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((j + 1 < wn ∧ st.pc = tA kNWord) ∨ (j + 1 = wn ∧ st.pc = tA kNCounted)) ∧
      st.data.regs.rax.toBitVec =
        BitVec.ofNat 64 (sum + (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop.toNat) ∧
      st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - (j + 1)) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeep d st.data)
      ⟨d, tA kNWord⟩ := by
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp
    rw [h13, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp
    rw [hrdx, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 3
  tactic =>
  rename_i _ w2 _ w1 _ w _
  have hw2 : w2 = (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop := by
    simp (config := {zetaDelta := true}) only [w2, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  clear_value w2; subst hw2
  have hw1 : w1 = BitVec.ofNat 64 (sum + (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop.toNat) := by
    simp (config := {zetaDelta := true}) only [w1, hrax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    exact nc_addpop _ _ (by omega)
  clear_value w1; subst hw1
  have hw : w = -BitVec.ofNat 64 (wn - (j + 1)) := by
    simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [nc_negsucc _ (by omega) (by omega), Nat.sub_sub]
  clear_value w; subst hw
  rename_i st
  have hz : st.zf = decide (wn - (j + 1) = 0) := by
    simp (config := {zetaDelta := true}) only [st]; exact nc_neg_zero (by omega)
  clear_value st
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : wn - (j + 1) = 0
  · simp only [hz, decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨Or.inr ⟨by omega, rfl⟩, rfl, rfl, rfl, NcKeep.refl d⟩
  · simp only [hz, decide_eq_false h0, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, rfl, rfl, rfl, NcKeep.refl d⟩

theorem nc_window (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hF : Fx P) (v wlo wn : Nat)
    (hv : v < P.n) (hwin : wlo + wn ≤ P.M) :
    ∀ (k j : Nat) (d : MachineData), wn - j = k → j < wn → At t P s fr d →
      d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS P s.ws wlo v j) →
      d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)) →
      d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn)) →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNCounted ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS P s.ws wlo v wn) ∧
        st.data.regs.rdx = d.regs.rdx ∧ NcKeep d st.data)
      ⟨d, tA kNWord⟩ := by
  intro k
  induction k with
  | zero => intro j d hk hj; omega
  | succ k ih =>
    intro j d hk hj ha hrcx hrax hrdx h13
    refine eventually_trans _ _ _ _ (nc_word_step t P s fr d v j wlo wn _ ha hF hv hj hwin hrcx
      hrax hrdx h13 (ncPS_le P s.ws wlo v j)) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk1⟩
    simp only at hax hcx hdx
    rw [← ncPS_succ] at hax
    rcases hpc with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
    · obtain rfl : pc1 = tA kNWord := hpc
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) d1 (by omega) hlt (hk1.at ha) hcx hax
        (by rw [hdx]; exact hrdx) (by rw [hk1.2.2.2.2.2.2.2.1]; exact h13))
      rintro st ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3.trans hdx, hk1.trans h4⟩
    · obtain rfl : pc1 = tA kNCounted := hpc
      subst heq
      exact .done _ ⟨rfl, hax, hdx, hk1⟩

end Track3.Refine
