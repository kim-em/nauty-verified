import Track4.Sp.Fn.T3Targetcell.SegFill

/-!
# `t3s_targetcell`: the scan (`SegShead`, `SegScanned`, `SegS`) (agent ST2)
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)

set_option maxRecDepth 100000
set_option linter.deprecated false

/-- `fill` ends after its start and at most at `n` (`ptn[n-1] ≤ level`); a cell whose first
position continues has size at least 2. -/
theorem ST2.fill_bound (P : TP) (hlast : P.ptn (P.n - 1) ≤ P.level) (nnt : Nat) :
    ∀ (k j j' : Nat) (w2 w2' : Nat → Int), j < P.n → fill P.par nnt k j w2 = some (j', w2') →
      j < j' ∧ j' ≤ P.n ∧ ((P.level : Int) < P.ptn j → j + 2 ≤ j') := by
  intro k
  induction k with
  | zero => intro j j' w2 w2' _ hf; rw [fill] at hf; cases hf
  | succ k ih =>
    intro j j' w2 w2' hj hf
    rw [fill] at hf
    by_cases h : P.par.ptn j > P.par.level
    · rw [if_pos h] at hf
      simp only [TP.par_ptn, TP.par_level] at h
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h' | h'
        · exact h'
        · exfalso; rw [show j = P.n - 1 by omega] at h; omega
      have := ih (j + 1) j' _ w2' hj1 hf
      omega
    · rw [if_neg h] at hf
      simp only [TP.par_ptn, TP.par_level] at h
      cases hf
      omega

/-- The scan at `i ≥ n` is done. -/
theorem ST2.scan_done (P : TP) : ∀ (k i nnt : Nat) (s : St), P.n ≤ i →
    scan P.par k i nnt s = some (nnt, s) := by
  intro k i nnt s hi
  cases k with
  | zero => rw [scan, if_neg (show ¬ i < P.par.n by simp; omega)]
  | succ k => rw [scan, if_neg (show ¬ i < P.par.n by simp; omega)]

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 1000000 in
/-- **`.Lsc_S`, one test**: `SegShead`. -/
theorem segShead_ok : SegShead := by
  intro t P s fr d i nnt hP hA hM hi
  have hn := hP.nlt
  have hl := hP.lab i hi
  have hlc : (P.lab i).toNat < P.c2 := by have := hP.c2; omega
  have ex := ST2.sx_val hl.1 (by omega)
  have ew := ST2.addr4 P.w2 (P.lab i).toNat (by omega)
  have ea := ST2.addr4 P.pp i (by omega)
  have eb := ST2.addr4 P.pl i (by omega)
  have e3 : (BitVec.ofInt 32 (P.ptn i)).toInt = P.ptn i := by
    have := hP.ptn _ hi
    exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  have en : (BitVec.setWidth 32 (BitVec.ofNat 64 P.n)).toInt = (P.n : Int) :=
    ST2.st32 (by omega)
  have e1 : (BitVec.ofNat 64 (i + 1)).toInt = ((i + 1 : Nat) : Int) :=
    Track3.Refine.toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 P.n).toInt = (P.n : Int) := Track3.Refine.toInt_ofNat64 (by omega)
  have g1 : ((i + 1 : Nat) : Int) < P.n → i + 1 < P.n := fun h => by omega
  have g2 : ¬ ((i + 1 : Nat) : Int) < P.n → P.n ≤ i + 1 := fun h => by omega
  have g3 : ¬ (P.level : Int) < P.ptn i → P.ptn i ≤ (P.level : Int) := fun h => by omega
  obtain ⟨F, hF⟩ := ptn_load hA.mem hi
  obtain ⟨Fl, hFl⟩ := lab_load hA.mem hi
  obtain ⟨Fw, hFw⟩ := w2_load hA.mem hlc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hM.r9, hM.rax, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  have hcnd : (!st2.zf && st2.sf == st2.of) = decide ((P.level : Int) < P.ptn i) := by
    rw [← hst2]
    simp only
    rw [Track3.Refine.cond_g32]
    simp only [Track3.Refine.ofNat32_toNat, hM.rsi, ofInt_ofBytes_toBytes 32 4 rfl, e3,
      Track3.Refine.toInt_ofNat32 hP.levlt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : (P.level : Int) < P.ptn i
  · simp only [decide_eq_true hg, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨hg, rfl, ST2.at_mk hA rfl rfl rfl hA.mem,
      ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.rax hM.r12⟩)
  simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hM.rbp, hM.rax, eb]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hM.r8, ex, ew]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r8, ex, ew, hM.rcx, en]
  refine ST2.gen_body _ _ (w2_store hA.mem hlc (P.n : Int)) fun m1 hm1 => ?_
  sym => kstep 2; tactic =>
  rename_i a sa b st
  have hrax : a = BitVec.ofNat 64 (i + 1) := by
    simp only [a]; tsimp; rw [hM.rax]; exact Track3.Refine.ofNat64_add_one i
  have hcnd : (st.sf != st.of) = decide (((i + 1 : Nat) : Int) < P.n) := by
    simp only [st, b]
    rw [hrax, Track3.Refine.cond_l64]
    tsimp
    rw [hM.rcx, e1, e2]
  clear_value a sa b st
  subst hrax
  sym => kstep 1; tactic =>
  simp only [hcnd]
  have hle : P.ptn i ≤ (P.level : Int) := g3 hg
  by_cases hlt : ((i + 1 : Nat) : Int) < P.n
  · simp only [decide_eq_true hlt, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨hle, ST2.at_mk hA rfl rfl rfl hm1,
      ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.r12, Or.inl ⟨g1 hlt, rfl⟩⟩)
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    exact .done _ (Or.inr ⟨hle, ST2.at_mk hA rfl rfl rfl hm1,
      ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.r12, Or.inr ⟨g2 hlt, rfl⟩⟩)

/-- `SegScanned` with the bound `2 * nnt ≤ n` (the frozen statement lacks a bound on `nnt`:
`r12 = ofNat 64 nnt` alone does not decide `nnt = 0`). -/
def SegScanned' : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((nnt = 0 ∧ st.pc = tA kRet ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 P.n) ∨
         (nnt ≠ 0 ∧ st.pc = tA kZ ∧ MapZ P 0 nnt st.data)))
      ⟨d, tA kScanned⟩

set_option maxHeartbeats 1000000 in
/-- **`.Lsc_scanned`**: `SegScanned'`. -/
theorem segScanned'_ok : SegScanned' := by
  intro t P s fr d i nnt hP hA hM hnnt
  have hn := hP.nlt
  have ez : (BitVec.ofNat 64 nnt == BitVec.zero 64) = decide (nnt = 0) := by
    rw [Track3.Refine.zero_iff64, Track3.Refine.toInt_ofNat64 (by omega)]
    simp
  obtain ⟨F, hF⟩ := ST2.w3p_load hA.mem
  sym => kstep 1; tactic =>
  rename_i v af
  have hz : (v == BitVec.zero 64) = decide (nnt = 0) := by
    simp only [v]; tsimp; rw [hM.r12, BitVec.and_self, ez]
  clear_value v
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases h0 : nnt = 0
  · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    exact .done _ ⟨ST2.at_mk hA rfl rfl rfl hA.mem, Or.inl ⟨h0, rfl, hM.rcx⟩⟩
  · simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF ?_
      tsimp
      decide
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym => kstep 1; tactic =>
    rename_i x ax
    have hx : x = 0#32 := by simp only [x]; tsimp; exact BitVec.xor_self
    clear_value x
    subst hx
    exact .done _ ⟨ST2.at_mk hA rfl rfl rfl hA.mem, Or.inr ⟨h0, rfl,
      ⟨hM.rdi, hM.rcx, hM.r8, ST2.ptr_val P.w3, rfl, hM.r12⟩⟩⟩

/-- **S**'s loop by induction on `scan`'s fuel. -/
private theorem ST2.s_loop (t : MachineData) (P : TP) (fr : Nat → Int) (hP : Fx P)
    (nnt' : Nat) (s' : St) :
    ∀ (k i nnt : Nat) (s : St) (d : MachineData), At t P s fr d → MapS P i nnt d →
      i < P.n → 2 * nnt ≤ i → scan P.par k i nnt s = some (nnt', s') →
      Eventually (step1 t3sProg.toExecutable)
        (fun st => st.pc = tA kScanned ∧ At t P s' fr st.data ∧ ∃ i', MapS P i' nnt' st.data)
        ⟨d, tA kS⟩ := by
  have hlast := hP.ptnLast
  intro k
  induction k with
  | zero =>
    intro i nnt s d _ _ hi _ hs
    rw [scan, if_pos (show i < P.par.n from hi)] at hs; cases hs
  | succ k ih =>
    intro i nnt s d hA hM hi hnnt hs
    rw [scan, if_pos (show i < P.par.n from hi)] at hs
    refine eventually_trans _ _ _ _ (segShead_ok t P s fr d i nnt hP hA hM hi) ?_
    rintro ⟨d1, pc1⟩ (⟨hgt, hpc, hA1, hM1⟩ | ⟨hle, hA1, hM1, ⟨hlt, hpc⟩ | ⟨hge, hpc⟩⟩)
    · obtain rfl : pc1 = tA kCell := hpc
      rw [if_pos (show P.par.ptn i > P.par.level from hgt)] at hs
      dsimp only at hs
      split at hs
      · cases hs
      next j w2 hfe =>
      have hb := ST2.fill_bound P hlast nnt _ i j _ w2 hi hfe
      refine eventually_trans _ _ _ _ (segCell0_ok t P s fr d1 i nnt hP hA1 hM1 hi hnnt hgt) ?_
      rintro ⟨d2, pc2⟩ ⟨hpc2, hA2, hM2, hbx2⟩
      obtain rfl : pc2 = tA kFill := hpc2
      refine eventually_trans _ _ _ _ (segFill_ok t P _ fr d2 P.n i i j nnt w2 hP hA2 hM2 hbx2
        (Nat.le_refl i) hi hnnt hfe) ?_
      rintro ⟨d3, pc3⟩ ⟨hpc3, hA3, hM3, hbx3⟩
      obtain rfl : pc3 = tA kFillx := hpc3
      refine eventually_trans _ _ _ _ (segFillx_ok t P _ fr d3 i j nnt hP hA3 hM3 hbx3
        (hb.2.2 hgt) hb.2.1 hnnt) ?_
      rintro ⟨d4, pc4⟩ ⟨hA4, hM4, ⟨hlt4, hpc4⟩ | ⟨hge4, hpc4⟩⟩
      · obtain rfl : pc4 = tA kS := hpc4
        exact ih j (nnt + 1) _ d4 hA4 hM4 hlt4 (by have := hb.2.2 hgt; omega) hs
      · obtain rfl : pc4 = tA kScanned := hpc4
        rw [ST2.scan_done P k j (nnt + 1) _ hge4] at hs
        cases hs
        exact .done _ ⟨rfl, hA4, j, hM4⟩
    · obtain rfl : pc1 = tA kS := hpc
      rw [if_neg (show ¬ P.par.ptn i > P.par.level from fun h => by
        simp only [TP.par_ptn, TP.par_level] at h; omega)] at hs
      exact ih (i + 1) nnt _ d1 hA1 hM1 hlt (by omega) hs
    · obtain rfl : pc1 = tA kScanned := hpc
      rw [if_neg (show ¬ P.par.ptn i > P.par.level from fun h => by
        simp only [TP.par_ptn, TP.par_level] at h; omega),
        ST2.scan_done P k (i + 1) nnt _ hge] at hs
      cases hs
      exact .done _ ⟨rfl, hA1, i + 1, hM1⟩

/-- **S**: `SegS`. -/
theorem segS_ok : SegS := by
  intro t P s s' fr d k i nnt nnt' hP hA hM hi hnnt hs
  exact ST2.s_loop t P fr hP nnt' s' k i nnt s d hA hM hi hnnt hs

/-- `SegScanned` holds for every bounded `nnt`. -/
theorem segScanned_of (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (i nnt : Nat) (hP : Fx P) (hA : At t P s fr d) (hM : MapS P i nnt d) (hnnt : 2 * nnt ≤ P.n) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((nnt = 0 ∧ st.pc = tA kRet ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 P.n) ∨
         (nnt ≠ 0 ∧ st.pc = tA kZ ∧ MapZ P 0 nnt st.data)))
      ⟨d, tA kScanned⟩ :=
  segScanned'_ok t P s fr d i nnt hP hA hM hnnt

end

end Track3.SpTargetcell
