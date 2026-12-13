import Track4.Fn.T3Targetcell.SegWLib

/-!
# `SegW5`: `.Ltc_W5` (the word loop of one `(v1, v2)` pair) to W4's tail
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq cond_le64 toInt_ofNat64 idx_addrK ofNat64_add_one ofInt_ofBytes_toBytes)

private theorem w5_xor (t g : BitVec 64) : t ^^^ (g &&& t) = t &&& ~~~g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases t.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem w_row_lt {M n r w : Nat} (hr : r < n) (hw : w < M) : M * r + w < M * n := by
  have : M * (r + 1) ≤ M * n := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_succ] at this; omega

private theorem w_row_addr (g : BitVec 64) (M r w : Nat) (hw : w < 2 ^ 60) :
    g + BitVec.ofNat 64 (8 * (M * r)) + BitVec.ofInt 64 ((BitVec.ofNat 64 w).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 g (M * r + w) := by
  rw [idx_addrK 8 w (by omega), cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
private theorem w5_body (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (nnt lo hi v2 v1 : Nat) (c2 : Int) (r w : Nat) (s1 s2 : BitVec 64)
    (ha : At t P s fr d) (hm : MapW5 P nnt lo hi v2 v1 c2 r w s1 s2 d) (hr : r < P.n)
    (hw : w ≤ hi) (hM : hi < P.M) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => (w + 1 ≤ hi ∧ st'.pc = tA kW5 ∧ At t P s fr st'.data ∧
          MapW5 P nnt lo hi v2 v1 c2 r (w + 1) (s1 ||| (s.ws w &&& P.gw (P.M * r + w)))
            (s2 ||| (s.ws w &&& ~~~P.gw (P.M * r + w))) st'.data) ∨
        (¬ w + 1 ≤ hi ∧ st'.pc = tA kW5x ∧ At t P s fr st'.data ∧
          MapW5 P nnt lo hi v2 v1 c2 r (w + 1) (s1 ||| (s.ws w &&& P.gw (P.M * r + w)))
            (s2 ||| (s.ws w &&& ~~~P.gw (P.M * r + w))) st'.data))
      ⟨d, tA kW5⟩ := by
  have hMl := hfx.Mlt
  have hn := hfx.nlt
  have hrw := w_row_lt hr (show w < P.M by omega)
  obtain ⟨F, hF⟩ := ws_load ha.mem (i := w) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.w4.r12, hm.rsi, idx_addrK 8 w (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [kcw_ws_val]
  obtain ⟨F, hF⟩ := g_load ha.mem (i := P.M * r + w) hrw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.rax, hm.rsi, w_row_addr _ _ _ _ (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [kcw_ws_val]
  sym =>
  kstep 4
  tactic =>
  rename_i x14 _ x9 _ x13 _ x10 _
  have h9 : x9 = s1 ||| (s.ws w &&& P.gw (P.M * r + w)) := by
    simp (config := {zetaDelta := true}) only [x9, x14, hm.r9, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [BitVec.and_comm]
  have h10 : x10 = s2 ||| (s.ws w &&& ~~~P.gw (P.M * r + w)) := by
    simp (config := {zetaDelta := true}) only [x10, x13, x14, hm.r10, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [w5_xor]
  clear_value x14 x9 x13 x10
  subst h9 h10
  sym =>
  kstep 1
  tactic =>
  rename_i v1' _
  have hv : v1' = BitVec.ofNat 64 (w + 1) := by
    simp (config := {zetaDelta := true}) only [v1', hm.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    exact ofNat64_add_one w
  clear_value v1'; subst hv
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : ((sf.sf != sf.of) || sf.zf) = decide (w + 1 ≤ hi) := by
    simp (config := {zetaDelta := true}) only [hm.w4.r8, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_le64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value sf v
  by_cases hwh : w + 1 ≤ hi
  · have hd : decide (w + 1 ≤ hi) = true := decide_eq_true hwh
    sym =>
    kstep 1
    tactic =>
    simp only [hc, hd, ↓reduceIte]
    exact .done _ (Or.inl ⟨hwh, rfl, ha.kcCongr rfl rfl rfl ha.mem,
      ⟨hm.w4.kcCongr rfl rfl rfl rfl rfl rfl rfl rfl rfl, hm.rax, rfl, rfl, rfl⟩⟩)
  · have hd : decide (w + 1 ≤ hi) = false := decide_eq_false hwh
    sym =>
    kstep 1
    tactic =>
    simp only [hc, hd, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨hwh, rfl, ha.kcCongr rfl rfl rfl ha.mem,
      ⟨hm.w4.kcCongr rfl rfl rfl rfl rfl rfl rfl rfl rfl, hm.rax, rfl, rfl, rfl⟩⟩)

private theorem winWords_succ (P : TP) (ws : Nat → BitVec 64) (r hi k w : Nat)
    (s1 s2 : BitVec 64) (hw : w ≤ hi) :
    winWords P.par ws r hi (k + 1) w s1 s2 = winWords P.par ws r hi k (w + 1)
      (s1 ||| (ws w &&& P.gw (P.M * r + w))) (s2 ||| (ws w &&& ~~~P.gw (P.M * r + w))) := by
  simp only [winWords, if_pos hw]; rfl

private theorem winWords_stop (P : TP) (ws : Nat → BitVec 64) (r hi k w : Nat)
    (s1 s2 : BitVec 64) (hw : ¬ w ≤ hi) : winWords P.par ws r hi k w s1 s2 = (s1, s2) := by
  cases k <;> simp [winWords, hw]

private theorem w5_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hfx : Fx P)
    (nnt lo hi v2 v1 : Nat) (c2 : Int) (r : Nat) (hr : r < P.n) (hM : hi < P.M) :
    ∀ (k w : Nat) (s1 s2 : BitVec 64) (d : MachineData), At t P s fr d →
      MapW5 P nnt lo hi v2 v1 c2 r w s1 s2 d → w ≤ hi → hi + 1 - w ≤ k →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kW5x ∧ At t P s fr st.data ∧
        ∃ w', MapW5 P nnt lo hi v2 v1 c2 r w' (winWords P.par s.ws r hi k w s1 s2).1
          (winWords P.par s.ws r hi k w s1 s2).2 st.data)
      ⟨d, tA kW5⟩ := by
  intro k
  induction k with
  | zero => intro w s1 s2 d _ _ hw hk; omega
  | succ k ih =>
    intro w s1 s2 d ha hm hw hk
    rw [winWords_succ P s.ws r hi k w s1 s2 hw]
    refine eventually_trans _ _ _ _
      (w5_body t P s fr d hfx nnt lo hi v2 v1 c2 r w s1 s2 ha hm hr hw hM) ?_
    rintro st' (⟨hwh, hpc, ha', hm'⟩ | ⟨hwh, hpc, ha', hm'⟩)
    · have := ih (w + 1) _ _ st'.data ha' hm' hwh (by omega)
      rw [← hpc] at this
      exact this
    · rw [winWords_stop P s.ws r hi k (w + 1) _ _ hwh]
      exact .done _ ⟨hpc, ha', _, hm'⟩

/-- **`SegW5`** proved. -/
theorem segW5_ok : SegW5 := by
  intro t P s fr d k nnt lo hi v2 v1 c2 r w s1 s2 hfx ha hm hr hw hM hk
  exact w5_loop t P s fr hfx nnt lo hi v2 v1 c2 r hr hM k w s1 s2 d ha hm hw hk

end Track3.Targetcell
