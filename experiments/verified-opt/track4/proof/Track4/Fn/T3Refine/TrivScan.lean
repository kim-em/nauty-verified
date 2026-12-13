import Track4.Fn.T3Refine.TrivPart

/-!
# The trivial pass: a cell's head `.Lt_cell`, the scan `.Lt_scan`, `.Lt_scanned`/`.Lt_single`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- `next = count[cell1]` (`r10`), `cell2 = cell1` (`r9`). -/
theorem tc_load (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (cell1 : Nat) (hlt : cell1 < P.n)
    (hcnt : I32 (s.count cell1)) (hb : TvB t P v s fr d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hK : THide (∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r11 = d.regs.r11 →
      d'.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) →
      d'.regs.r9.toBitVec = BitVec.ofNat 64 cell1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 125⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 123⟩ := by
  obtain ⟨Fc, hm⟩ := count_load hb.at_.mem hlt
  have ea : P.pcnt + BitVec.ofInt 64 ((BitVec.ofNat 64 cell1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pcnt cell1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hb.mapT.r14, hr8, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym => kstep 1; tactic =>
  refine hK.out _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_ ?_
  · tsimp; exact tv_sx_int hcnt.1 hcnt.2
  · tsimp; exact hr8

set_option maxHeartbeats 1000000 in
/-- `.Lt_cell`: `cell1 ≥ n` leaves to `.Lmain`. -/
theorem tc_head (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (cell1 : Nat) (hc1 : cell1 < 2 ^ 31)
    (hb : TvB t P v s fr d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hX : THide (¬ cell1 < P.n → ∀ d' : MachineData, TvB t P v s fr d' →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 65⟩))
    (hK : THide (cell1 < P.n → ∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 123⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA kTCell⟩ := by
  have e1 : (BitVec.ofNat 64 cell1).toInt = cell1 := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 P.n).toInt = P.n := toInt_ofNat64 (by omega)
  have f1 : (P.n : Int) ≤ cell1 → ¬ cell1 < P.n := fun h => by omega
  have f2 : ¬ (P.n : Int) ≤ cell1 → cell1 < P.n := fun h => by omega
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : (st.sf == st.of) = decide ((P.n : Int) ≤ cell1) := by
    simp only [st, a]
    rw [cond_ge64]
    tsimp
    rw [hr8, hb.mapT.rbp, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : (P.n : Int) ≤ cell1
  · simp only [hge, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out (f1 hge) _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK.out (f2 hge) _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl

set_option maxHeartbeats 1000000 in
/-- The scan's entry test at `j` (`r9`, 125): `ptn[j] ≤ level` leaves to `.Lt_scanned` (131);
otherwise `++r9` and on to the bottom test (129). -/
theorem ts_step (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (j : Nat) (hj : j < P.n) (hpj : I32 (s.ptn j)) (hb : TvB t P v s fr d)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hX : THide (s.ptn j ≤ P.level → ∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r9 = d.regs.r9 → d'.regs.r10 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 131⟩))
    (hK : THide ((P.level : Int) < s.ptn j → ∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r9.toBitVec = BitVec.ofNat 64 (j + 1) →
      d'.regs.r10 = d.regs.r10 → d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 129⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 125⟩ := by
  obtain ⟨Fp, hm⟩ := ptn_load hb.at_.mem hj
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp j := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have e1 : (BitVec.ofInt 32 (s.ptn j)).toInt = s.ptn j := toInt_ofInt32 hpj.1 hpj.2
  have e2 : (BitVec.ofNat 32 P.level).toInt = P.level := toInt_ofNat32 hlev
  have f1 : ¬ s.ptn j ≤ P.level → (P.level : Int) < s.ptn j := fun h => by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hb.mapT.r13, hr9, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  have hcnd : (st.sf != st.of || st.zf) = decide (s.ptn j ≤ P.level) := by
    rw [← hst]
    simp only
    rw [cond_le32]
    simp only [ofNat32_toNat, hb.mapT.r15, setWidth32_ofNat, ofInt_ofBytes_toBytes 32 4 rfl, e1, e2]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : s.ptn j ≤ P.level
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out hle _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine hK.out (f1 hle) _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl ?_ rfl rfl
    tsimp
    rw [hr9]; exact ofNat64_add_one j

set_option maxHeartbeats 1000000 in
/-- The scan's bottom test at `j` (`r9`, 129): `level < ptn[j]` loops (`.Lt_scan`, `++r9`, back
to 129); otherwise it falls through to `.Lt_scanned` (131). -/
theorem ts_bot (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (j : Nat) (hj : j < P.n) (hpj : I32 (s.ptn j)) (hb : TvB t P v s fr d)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hX : THide (s.ptn j ≤ P.level → ∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r9 = d.regs.r9 → d'.regs.r10 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 131⟩))
    (hK : THide ((P.level : Int) < s.ptn j → ∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r9.toBitVec = BitVec.ofNat 64 (j + 1) →
      d'.regs.r10 = d.regs.r10 → d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 129⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 129⟩ := by
  obtain ⟨Fp, hm⟩ := ptn_load hb.at_.mem hj
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp j := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have e1 : (BitVec.ofInt 32 (s.ptn j)).toInt = s.ptn j := toInt_ofInt32 hpj.1 hpj.2
  have e2 : (BitVec.ofNat 32 P.level).toInt = P.level := toInt_ofNat32 hlev
  have f1 : ¬ (P.level : Int) < s.ptn j → s.ptn j ≤ P.level := fun h => by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hb.mapT.r13, hr9, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  have hcnd : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn j) := by
    rw [← hst]
    simp only
    rw [cond_g32]
    simp only [ofNat32_toNat, hb.mapT.r15, setWidth32_ofNat, ofInt_ofBytes_toBytes 32 4 rfl, e1, e2]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : (P.level : Int) < s.ptn j
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine hK.out hlt _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl ?_ rfl rfl
    tsimp
    rw [hr9]; exact ofNat64_add_one j
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out (f1 hlt) _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl

/-- The bottom-tested loop at 129, from `j` (`r9`), fuel `k ≥ n - j`, to `.Lt_scanned` with
`r9 = cellEnd ptn level k j`. -/
theorem t_scan_bot (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d0 : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hptn : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), j < P.n → P.n - j ≤ k → TvB t P v s fr d →
      d.regs.r9.toBitVec = BitVec.ofNat 64 j → d.regs.r8 = d0.regs.r8 →
      d.regs.r10 = d0.regs.r10 → d.regs.r11 = d0.regs.r11 →
      THide (∀ d' : MachineData, TvB t P v s fr d' →
        d'.regs.r8 = d0.regs.r8 → d'.regs.r10 = d0.regs.r10 → d'.regs.r11 = d0.regs.r11 →
        d'.regs.r9.toBitVec = BitVec.ofNat 64 (cellEnd s.ptn P.level k j) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 131⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 129⟩ := by
  intro k
  induction k with
  | zero => intro j d hj hk; omega
  | succ k ih =>
    intro j d hj hk hb hr9 h8 h10 h11 hK
    refine ts_bot t P v s fr d hn hlev j hj (hptn j hj) hb hr9
      (THide.mk fun hle d' hb' e8 e9 e10 e11 => ?_)
      (THide.mk fun hlt d' hb' e8 e9 e10 e11 => ?_)
    · refine hK.out d' hb' (e8.trans h8) (e10.trans h10) (e11.trans h11) ?_
      rw [cellEnd, if_neg (by omega), e9, hr9]
    · have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hlt; omega
      refine ih (j + 1) d' hj1 (by omega) hb' e9 (e8.trans h8) (e10.trans h10) (e11.trans h11)
        (THide.mk fun d'' hb'' f8 f10 f11 f9 => hK.out d'' hb'' f8 f10 f11 ?_)
      rw [cellEnd, if_pos hlt]; exact f9

/-- **The scan** (entry test at 125, then `.Lt_scan` bottom-tested): from `j` (`r9`), fuel
`k ≥ n - j`, to `.Lt_scanned` with `r9 = cellEnd ptn level k j`. -/
theorem t_scan (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d0 : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hptn : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), j < P.n → P.n - j ≤ k → TvB t P v s fr d →
      d.regs.r9.toBitVec = BitVec.ofNat 64 j → d.regs.r8 = d0.regs.r8 →
      d.regs.r10 = d0.regs.r10 → d.regs.r11 = d0.regs.r11 →
      THide (∀ d' : MachineData, TvB t P v s fr d' →
        d'.regs.r8 = d0.regs.r8 → d'.regs.r10 = d0.regs.r10 → d'.regs.r11 = d0.regs.r11 →
        d'.regs.r9.toBitVec = BitVec.ofNat 64 (cellEnd s.ptn P.level k j) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 131⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 125⟩ := by
  intro k
  cases k with
  | zero => intro j d hj hk; omega
  | succ k =>
    intro j d hj hk hb hr9 h8 h10 h11 hK
    refine ts_step t P v s fr d hn hlev j hj (hptn j hj) hb hr9
      (THide.mk fun hle d' hb' e8 e9 e10 e11 => ?_)
      (THide.mk fun hlt d' hb' e8 e9 e10 e11 => ?_)
    · refine hK.out d' hb' (e8.trans h8) (e10.trans h10) (e11.trans h11) ?_
      rw [cellEnd, if_neg (by omega), e9, hr9]
    · have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hlt; omega
      refine t_scan_bot t P v s fr d0 hn hlev hptn hlast k (j + 1) d' hj1 (by omega) hb' e9
        (e8.trans h8) (e10.trans h10) (e11.trans h11)
        (THide.mk fun d'' hb'' f8 f10 f11 f9 => hK.out d'' hb'' f8 f10 f11 ?_)
      rw [cellEnd, if_pos hlt]; exact f9

set_option maxHeartbeats 1000000 in
/-- `.Lt_scanned`: a nonsingleton cell goes to `.Lt_part` with `c1 = cell1`, `c2 = cell2`; a
singleton is unlinked (`count[prev] = next` unless `cell1 = 0`) and `cell1 = next`. -/
theorem ts_scanned (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (d : MachineData) {Q : MachineState → Prop} (hn : P.n < 1073741824)
    (cell1 cell2 prev : Nat) (next : Int) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n)
    (hprev : prev < P.n) (hnext : I32 next) (hb : TvB t P v s fr d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 prev)
    (hSplit : THide (cell1 ≠ cell2 → ∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 cell1 →
      d'.regs.rdx.toBitVec = BitVec.ofInt 64 (cell2 : Int) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 143⟩))
    (hSingle : THide (cell1 = cell2 → ∀ d' : MachineData,
      TvB t P v (if cell1 = 0 then s else { s with count := upd s.count prev next }) fr d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next → d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 131⟩ := by
  have f1 : (BitVec.ofNat 64 cell2 = BitVec.ofNat 64 cell1) ↔ cell1 = cell2 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  have f2 : (BitVec.ofNat 64 cell1 = 0#64) ↔ cell1 = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  obtain ⟨Fc, hm⟩ := count_load hb.at_.mem hprev
  have hs := count_store hb.at_.mem hprev next
  have ea : P.pcnt + BitVec.ofInt 64 ((BitVec.ofNat 64 prev).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pcnt prev := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : st.zf = decide (cell1 = cell2) := by
    simp only [st, a]
    rw [cond_z64]
    tsimp
    rw [hr8, hr9]
    exact decide_eq_decide.2 f1
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases heq : cell1 = cell2
  · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i a _
    refine gen_status _ _ fun st hst => ?_
    have hcnd : st.zf = decide (cell1 = 0) := by
      rw [← hst]
      simp only [a]
      tsimp
      rw [hr8, BitVec.and_self]
      exact (decide_eq_decide.2 f2)
    clear_value a
    sym => kstep 1; tactic =>
    simp only [hcnd]
    by_cases h0 : cell1 = 0
    · simp only [h0, decide_true, ↓reduceIte]
      sym => kstep 2; tactic =>
      refine hSingle.out heq _ ?_ ?_ rfl
      · rw [if_pos h0]; exact hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · tsimp; exact hr10
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq hm ?_
        tsimp
        rw [hb.mapT.r14, hr11, ea]
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      tsimp
      rw [hb.mapT.r14, hr11, ea, hr10, tv_lo32_val' hnext]
      sym => kstep 2; tactic =>
      refine hSingle.out heq _ ?_ ?_ rfl
      · rw [if_neg h0]
        exact hb.mem hs hb.at_.fix ⟨hb.loc.lc, hb.loc.hint, hb.loc.maxpos⟩ rfl rfl rfl rfl rfl rfl
          rfl rfl rfl
      · tsimp; exact hr10
  · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine hSplit.out heq _ ⟨hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr8, hr9, hr10⟩
      ?_ ?_
    · tsimp; exact hr8
    · tsimp; rw [hr9, BitVec.ofInt_natCast]

end Track3.Refine
