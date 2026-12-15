import Track4.Fn.T3Targetcell.SegWLib
import Track4.Fn.T3Targetcell.TcRState

/-!
# `TSegW1`: `t3_tcR`'s `.Ltr_W1` (the word range of the cell, the old W1) to `rW1x`

Ported from the it10 `SegW1` (`.Ltc_W1` to `.Ltc_W2`): the loop is the same; it now stops after
the `jg` (at `rW1x`, `rsi` = the cell's last position `e`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq cond_g64 cond_l64 cond_g32 toInt_ofNat64 toInt_ofNat32 idx_addrK
  ofNat64_add_one ofInt_ofBytes_toBytes setWidth32_ofNat)

/-- `e` ends the cell after `j`: the positions `j+1 .. e-1` continue it, `e` closes it. -/
def WEnd (P : TP) (j e : Nat) : Prop :=
  j < e ∧ e < P.n ∧ ¬ P.ptn e > P.level ∧ ∀ i, j < i → i < e → P.ptn i > P.level

/-- **W1** in `t3_tcR` (head `.Ltr_W1`, do-while, `rsi` j): the word range of the cell, to
`rW1x` with `rsi` = the cell's end. -/
def TSegW1 [WellFormedLayout t3tcRProg] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k st v2 j lo hi lo' hi' : Nat),
    Fx P → At t P s fr d → MapW1 P st v2 j lo hi d → j + 1 < P.n → lo ≤ hi → hi < P.M →
    wRange P.par k j lo hi = some (lo', hi') →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun st' => ∃ e, WEnd P j e ∧ st'.pc = rA rW1x ∧ At t P s fr st'.data ∧
        MapW1 P st v2 e lo' hi' st'.data)
      ⟨d, rA rW1⟩

/-- The new `wlo` after position `j + 1`. -/
private def w1lo (P : TP) (j lo : Nat) : Nat :=
  if (P.lab (j + 1)).toNat / 64 < lo then (P.lab (j + 1)).toNat / 64 else lo

/-- The new `whi` after position `j + 1`. -/
private def w1hi (P : TP) (j hi : Nat) : Nat :=
  if (P.lab (j + 1)).toNat / 64 > hi then (P.lab (j + 1)).toNat / 64 else hi

variable [WellFormedLayout t3tcRProg]

set_option maxHeartbeats 1000000 in
private theorem w1_body (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (st v2 j lo hi : Nat) (ha : At t P s fr d) (hm : MapW1 P st v2 j lo hi d)
    (hj : j + 1 < P.n) (hlo : lo ≤ hi) (hM : hi < P.M) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun st' => (P.ptn (j + 1) > P.level ∧ st'.pc = rA rW1 ∧ At t P s fr st'.data ∧
          MapW1 P st v2 (j + 1) (w1lo P j lo) (w1hi P j hi) st'.data) ∨
        (¬ P.ptn (j + 1) > P.level ∧ st'.pc = rA rW1x ∧ At t P s fr st'.data ∧
          MapW1 P st v2 (j + 1) (w1lo P j lo) (w1hi P j hi) st'.data))
      ⟨d, rA rW1⟩ := by
  have hl := hfx.lab (j + 1) hj
  have hn := hfx.nlt
  have hMl := hfx.Mlt
  have hl1 : P.lab (j + 1) < 2 ^ 31 := by omega
  obtain ⟨F, hF⟩ := lab_load ha.mem (i := j + 1) hj
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv : v1 = BitVec.ofNat 64 (j + 1) := by
    simp (config := {zetaDelta := true}) only [v1, hm.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    exact ofNat64_add_one j
  clear_value v1; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.c.r12, idx_addrK 4 (j + 1) (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [kcw_sx_nat hl.1 hl1]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Track4.Fn.ofNat_toNat_bv,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Kraken.Effects.All]
  intro af
  rw [kcw_ushr6 _ (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (sf.sf != sf.of) = decide ((P.lab (j + 1)).toNat / 64 < lo) := by
    simp (config := {zetaDelta := true}) only [hm.rdi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_l64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  rename_i rdi'
  have hrdi : rdi' = BitVec.ofNat 64 (if (P.lab (j + 1)).toNat / 64 < lo then
      (P.lab (j + 1)).toNat / 64 else lo) := by
    simp (config := {zetaDelta := true}) only [rdi', hc, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.rdi, decide_eq_true_eq]
    split <;> rfl
  clear_value rdi'; subst hrdi
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (!sf.zf && (sf.sf == sf.of)) = decide (hi < (P.lab (j + 1)).toNat / 64) := by
    simp (config := {zetaDelta := true}) only [hm.r8, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  rename_i r8'
  have hr8 : r8' = BitVec.ofNat 64 (if (P.lab (j + 1)).toNat / 64 > hi then
      (P.lab (j + 1)).toNat / 64 else hi) := by
    simp (config := {zetaDelta := true}) only [r8', hc, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.r8, decide_eq_true_eq]
    split <;> rfl
  clear_value r8'; subst hr8
  have hp := hfx.ptn (j + 1) hj
  obtain ⟨F, hF⟩ := ptn_load ha.mem (i := j + 1) hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.c.r13, idx_addrK 4 (j + 1) (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v sf
  have hc : (!sf.zf && (sf.sf == sf.of)) = decide ((P.level : Int) < P.ptn (j + 1)) := by
    simp (config := {zetaDelta := true}) only [Track3.Refine.ofNat32_toNat, hm.c.r11,
      setWidth32_ofNat, ofInt_ofBytes_toBytes 32 4 rfl]
    rw [cond_g32, Track3.Refine.toInt_ofInt32 (by omega) (by omega),
      toInt_ofNat32 (by have := hfx.levlt; omega)]
  clear_value sf v
  by_cases hpt : (P.level : Int) < P.ptn (j + 1)
  · sym =>
    kstep 1
    tactic =>
    have hd : decide ((P.level : Int) < P.ptn (j + 1)) = true := decide_eq_true hpt
    simp only [hc, hd, ↓reduceIte]
    exact .done _ (Or.inl ⟨hpt, rfl, ha.kcCongr rfl rfl rfl ha.mem,
      ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩⟩)
  · sym =>
    kstep 1
    tactic =>
    have hd : decide ((P.level : Int) < P.ptn (j + 1)) = false := decide_eq_false hpt
    simp only [hc, hd, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨hpt, rfl, ha.kcCongr rfl rfl rfl ha.mem,
      ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩⟩)

private theorem wRange_succ (P : TP) (k j lo hi : Nat) :
    wRange P.par (k + 1) j lo hi = if P.ptn (j + 1) > P.level then
      wRange P.par k (j + 1) (w1lo P j lo) (w1hi P j hi) else some (w1lo P j lo, w1hi P j hi) :=
  rfl

private theorem w1_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hfx : Fx P)
    (st v2 : Nat) :
    ∀ (k j lo hi lo' hi' : Nat) (d : MachineData), At t P s fr d → MapW1 P st v2 j lo hi d →
      j + 1 < P.n → lo ≤ hi → hi < P.M → wRange P.par k j lo hi = some (lo', hi') →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun st' => ∃ e, WEnd P j e ∧ st'.pc = rA rW1x ∧ At t P s fr st'.data ∧
        MapW1 P st v2 e lo' hi' st'.data)
      ⟨d, rA rW1⟩ := by
  intro k
  induction k with
  | zero => intro j lo hi lo' hi' d _ _ _ _ _ hw; simp [wRange] at hw
  | succ k ih =>
    intro j lo hi lo' hi' d ha hm hj hlo hM hw
    rw [wRange_succ] at hw
    have hl := hfx.lab (j + 1) hj
    have hnM := hfx.nM
    have hw64 : (P.lab (j + 1)).toNat / 64 < P.M := by omega
    have hlo1 : w1lo P j lo ≤ w1hi P j hi := by unfold w1lo w1hi; split <;> split <;> omega
    have hhi1 : w1hi P j hi < P.M := by unfold w1hi; split <;> omega
    refine eventually_trans _ _ _ _ (w1_body t P s fr d hfx st v2 j lo hi ha hm hj hlo hM) ?_
    rintro st' (⟨hpt, hpc, ha', hm'⟩ | ⟨hpt, hpc, ha', hm'⟩)
    · rw [if_pos hpt] at hw
      have hj2 : j + 1 + 1 < P.n := by
        have hlast := hfx.ptnLast
        rcases Nat.lt_or_ge (j + 1 + 1) P.n with h | h
        · exact h
        · rw [show P.n - 1 = j + 1 by omega] at hlast; omega
      have := ih (j + 1) _ _ lo' hi' st'.data ha' hm' hj2 hlo1 hhi1 hw
      rw [← hpc] at this
      refine eventually_weaken _ _ _ _ ?_ this
      rintro q ⟨e, he, h⟩
      refine ⟨e, ⟨by have := he.1; omega, he.2.1, he.2.2.1, fun i h1 h2 => ?_⟩, h⟩
      rcases Nat.lt_or_ge (j + 1) i with h3 | h3
      · exact he.2.2.2 i h3 h2
      · rw [show i = j + 1 by omega]; exact hpt
    · rw [if_neg hpt] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw).symm
      exact .done _ ⟨j + 1, ⟨by omega, hj, hpt, fun i h1 h2 => by omega⟩, hpc, ha', hm'⟩

/-- **`TSegW1`** proved. -/
theorem tsegW1_ok : TSegW1 := by
  intro t P s fr d k st v2 j lo hi lo' hi' hfx ha hm hj hlo hM hw
  exact w1_loop t P s fr hfx st v2 k j lo hi lo' hi' d ha hm hj hlo hM hw

end Track3.Targetcell
