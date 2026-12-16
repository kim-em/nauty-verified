import Track4.Fn.T3Refine.WeDiff

/-!
# `t3_we` (D16-WE2): the entry check (0..21)

`wn = 1` goes to `t3_rsel`'s `.Lrs_w` (13..14), `wn = 2` to `.Lnt_go` (15..16), state unchanged.
For `wn ≥ 3` the loop `.Lwe_ck` (5..12, `rcx` from `-wn + 1` to `-1`, by induction) tests the interior
words: a nonzero one goes to `.Lnt_go`; all zero (`WeZero`) goes on to 17..21: `S_MODE := 3`,
`r8 = r11 = 0`, `rdi = S_LC`, the walk head (22).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine.Nc (RegK)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem we_negInt {wn : Nat} (h : wn < 2 ^ 62) : (-BitVec.ofNat 64 wn).toInt = -(wn : Int) := by
  rw [BitVec.toInt_neg, toInt_ofNat64 (by omega), Int.bmod_def]
  split <;> omega

theorem we_zf_neg (a : Nat) (k : Nat) (x : BitVec 64) (hx : x.toInt = -(k : Int)) (ha : a < 2 ^ 62)
    (hk : k < 2 ^ 62) :
    (-BitVec.ofNat 64 a - x == BitVec.zero 64) = decide (a = k) := by
  rw [cond_z64]; simp only [decide_eq_decide]
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [we_negInt ha, hx] at this; omega
  · intro h; subst h
    apply BitVec.eq_of_toInt_eq; rw [we_negInt ha, hx]

theorem we_zf_pos (a : Nat) (k : Nat) (x : BitVec 64) (hx : x.toInt = (k : Int)) (ha : a < 2 ^ 62)
    (hk : k < 2 ^ 62) :
    (BitVec.ofNat 64 a - x == BitVec.zero 64) = decide (a = k) := by
  rw [cond_z64]; simp only [decide_eq_decide]
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [toInt_ofNat64 (by omega), hx] at this; omega
  · intro h; subst h
    apply BitVec.eq_of_toInt_eq; rw [toInt_ofNat64 (by omega), hx]

variable [WellFormedLayout weProg]

/-- The exits of `.Lwe_ck`. -/
def WeCkPost (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo wn : Nat) (d : MachineData)
    (st : MachineState) : Prop :=
  At t P s fr st.data ∧ RegK [.rax, .rcx] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
    ((WeZero s.ws wlo wn ∧ st.pc = wA 17) ∨ (¬ WeZero s.ws wlo wn ∧ st.pc = wA 15))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lwe_ck`** (5..12), by induction on `wn - 1 - j`: `rcx = -(wn - j)`, words `1 .. j - 1` zero. -/
theorem we_ck (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo wn : Nat) (hF : Fx P)
    (hwin : wlo + wn ≤ P.M) :
    ∀ (m j : Nat) (d : MachineData), wn - 1 - j = m → 1 ≤ j → j + 1 ≤ wn →
      (∀ k, 0 < k → k < j → s.ws (wlo + k) = 0) → At t P s fr d →
      d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn)) →
      d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) →
      Eventually (step1 weProg.toExecutable) (WeCkPost t P s fr wlo wn d) ⟨d, wA 5⟩ := by
  have hMl := hF.Mlt
  intro m
  induction m with
  | zero =>
    intro j d hm hj hjw hz ha h13 hcx
    have hj1 : wn - j = 1 := by omega
    rw [we_label 5 "L40bd50" (by decide)]
    sym =>
    kstep 1
    tactic =>
    rename_i w st
    have hz1 : st.zf = true := by
      simp (config := {zetaDelta := true}) only [st, w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hcx]
      rw [we_zf_neg (wn - j) 1 _ (by decide) (by omega) (by decide)]
      simp [hj1]
    clear_value w st
    sym =>
    kstep 1
    tactic =>
    simp only [hz1, ↓reduceIte]
    exact .done _ ⟨⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, by regk, rfl, rfl,
      Or.inl ⟨weZero_of _ _ _ fun k h1 h2 => hz k h1 (by omega), rfl⟩⟩
  | succ m ih =>
    intro j d hm hj hjw hz ha h13 hcx
    have hj1 : wn - j ≠ 1 := by omega
    rw [we_label 5 "L40bd50" (by decide)]
    sym =>
    kstep 1
    tactic =>
    rename_i w st
    have hz1 : st.zf = false := by
      simp (config := {zetaDelta := true}) only [st, w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hcx]
      rw [we_zf_neg (wn - j) 1 _ (by decide) (by omega) (by decide)]
      simp [hj1]
    clear_value w st
    sym =>
    kstep 1
    tactic =>
    simp only [hz1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + j) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp
      rw [h13, hcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_ofInt8, wd,
      BitVec.ofInt_toInt]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hzw : (x == BitVec.zero 64) = decide (s.ws (wlo + j) = 0) := by
      simp (config := {zetaDelta := true}) only [x, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        BitVec.and_self]
      by_cases e : s.ws (wlo + j) = 0#64 <;> simp [e]
    clear_value x
    sym =>
    kstep 1
    tactic =>
    by_cases hw0 : s.ws (wlo + j) = 0
    · simp only [hzw, decide_eq_true hw0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      rename_i w _
      have hw : w = -BitVec.ofNat 64 (wn - (j + 1)) := by
        simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hcx]
        rw [nc_negsucc _ (by omega) (by omega), show wn - j - 1 = wn - (j + 1) by omega]
      clear_value w; subst hw
      sym =>
      kstep 1
      tactic =>
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) _ (by omega) (by omega) (by omega)
        (we_ck_step _ _ _ hz hw0) ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩ h13 rfl)
      rintro st ⟨ha', hk', hro', hdf', rest⟩
      refine ⟨ha', RegK.trans ?_ hk', by rw [hro'], by rw [hdf'], rest⟩
      regk
    · simp only [hzw, decide_eq_false hw0, Bool.not_false, ↓reduceIte]
      exact .done _ ⟨⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, by regk, rfl, rfl,
        Or.inr ⟨fun h => hw0 (h j (by omega) (by omega)), rfl⟩⟩

end Track3.Refine
