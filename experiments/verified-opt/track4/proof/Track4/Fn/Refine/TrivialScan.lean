import Track4.Fn.Refine.TrivialPure

/-!
# The trivial pass: a cell's head and the scan for its end

`L408500`: a singleton cell (`ptn[cell1] ≤ level`) goes straight to `L408630`; otherwise the
scan `L408520` finds `cell2`, the cell's end.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

theorem tr_sx32 {x : BitVec 64} {c : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 c) (hc : c < 2 ^ 31) :
    (x.setWidth 32).signExtend 64 = BitVec.ofNat 64 c := by
  rw [h, signExtend_ofNat32 hc]

theorem tr_addr_m4 (p : BitVec 64) (i : Nat) (hi : i + 1 < 2 ^ 61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 (i + 1)).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt (-4)) = cellAddr 4 p i := by
  rw [idx_addrK 4 (i + 1) (by omega), cellAddr, BitVec.add_assoc,
    show BitVec.ofInt 64 (Int64.toInt (-4)) = -(4#64) from by decide,
    show 4 * (i + 1) = 4 * i + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 4 = 4#64 from rfl, BitVec.add_right_neg, BitVec.add_zero]

section Head
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 1000000 in
/-- `L408500`: the head of the cell at `c`. -/
theorem tr_head (t : MachineData) (P : RP) (v0 : Nat) (st0 : RefineSt P.n)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (c : Nat) (stc : RefineSt P.n) (V : BV) (s : MachineData)
    (hm : TrM t P v0 V s) (hrep : Rep P V stc) (hc : c < P.n)
    (hpc : stc.ptn[c]! = st0.ptn[c]!) (hsm : st0.ptn[c]! < 2147483648)
    (hr11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hKs : THide (P.level < st0.ptn[c]! → ∀ s' : MachineData, TrM t P v0 V s' →
      s'.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (c + 1) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 516⟩))
    (hKt : THide (st0.ptn[c]! ≤ P.level → ∀ s' : MachineData, TrM t P v0 V s' →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 592⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 508⟩ := by
  obtain ⟨Fp, hp⟩ := ptn_load hm.at_.mem hc
  sym =>
  kstep 5
  case h_mem => tactic =>
    refine at_eq hp ?_
    tsimp
    rw [tr_sx32 hr11 (by omega), idx_addrK 4 c (by omega), hm.r10, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hcnd : (st.sf == st.of) = decide (st0.ptn[c]! ≤ P.level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [ofNat32_toNat, hm.rbp, ofInt_ofBytes_toBytes 32 4 rfl, hrep.ptn c hc, hpc,
      toInt_ofInt32_nat hsm, toInt_ofNat32 hlev, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : st0.ptn[c]! ≤ P.level
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hKt.out hle _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    all_goals (tsimp; try exact hr11)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine hKs.out (by omega) _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr11 ?_
    all_goals (tsimp; try rw [tr_lea1 hr11, signExtend_ofNat32 (by omega)])

set_option maxHeartbeats 1000000 in
/-- `L408520`: one step of the scan for the cell's end `e`, at position `i`. -/
theorem tr_scan_step (t : MachineData) (P : RP) (v0 : Nat) (st0 : RefineSt P.n)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (c e : Nat) (stc : RefineSt P.n) (V : BV) (hrep : Rep P V stc)
    (hin : ∀ j, c ≤ j → j < e → P.level < st0.ptn[j]!) (hend : st0.ptn[e]! ≤ P.level)
    (he : e < P.n) (hagree : ∀ j, c ≤ j → j < P.n → stc.ptn[j]! = st0.ptn[j]!)
    (hsm : ∀ j < P.n, st0.ptn[j]! < 2147483648)
    (hK : THide (∀ s' : MachineData, TrM t P v0 V s' →
      s'.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
      s'.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 c →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 528⟩))
    (i : Nat) (s : MachineData) (hci : c < i) (hie : i ≤ e) (hm : TrM t P v0 V s)
    (hr11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hnext : THide (∀ s' : MachineData, TrM t P v0 V s' → i < e →
      s'.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 516⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 516⟩ := by
  have hin' : i < P.n := by omega
  obtain ⟨Fp, hp⟩ := ptn_load hm.at_.mem hin'
  have hpi : V.ptn i = (st0.ptn[i]! : Int) := by rw [hrep.ptn i hin', hagree i (by omega) hin']
  sym =>
  kstep 2
  tactic =>
  rename_i a _
  have hav : a = BitVec.ofNat 64 (i + 1) := by
    tsimp
    rw [hrax, one_add_ofNat64]
  clear_value a; subst hav
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hp ?_
    tsimp
    rw [hm.r10, tr_addr_m4 _ i (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hsm i hin'
  have hcnd : (!st.zf && (st.sf == st.of)) = decide (P.level < st0.ptn[i]!) := by
    rw [← hst]
    simp only
    rw [cond_g32]
    simp only [ofNat32_toNat, hm.rbp, ofInt_ofBytes_toBytes 32 4 rfl, hpi,
      toInt_ofInt32_nat hpc, toInt_ofNat32 hlev, Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : P.level < st0.ptn[i]!
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hie' : i < e := by
      rcases Nat.lt_or_ge i e with h | h
      · exact h
      · exact absurd hend (by rw [show e = i by omega]; omega)
    refine hnext.out _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hie' hr11 rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hie' : i = e := by
      rcases Nat.lt_or_ge i e with h | h
      · exact absurd (hin i (by omega) h) hlt
      · omega
    subst hie'
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 c := by
      tsimp
      rw [hrax, hr11, setWidth32_ofNat]
    clear_value v; subst hv
    have hr8 : (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)).setWidth 32 =
        BitVec.ofNat 32 i := by
      rw [setWidth_setWidth32, ofNat32_toNat, hrax, setWidth32_ofNat]
    rename_i stt
    refine gen_status _ _ fun st hst => ?_
    simp only at hst ⊢
    have hne : BitVec.ofNat 32 i ≠ BitVec.ofNat 32 c := fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega
    have hz : st.zf = false := by
      rw [← hst]
      simp only [stt]
      rw [cond_z32]
      simp only [hne, decide_false]
    have hl : (st.sf != st.of) = false := by
      rw [← hst]
      simp only [stt, Nat.shiftRight_zero, ofNat_toNat_bv, BitVec.ofNat_toNat, setWidth_setWidth32,
        BitVec.setWidth_eq, ofNat32_toNat, hrax, hr11, setWidth32_ofNat]
      rw [cond_l32]
      simp only [toInt_ofNat32 (show i < 2 ^ 31 by omega),
        toInt_ofNat32 (show c < 2 ^ 31 by omega), Int.ofNat_lt]
      simp only [decide_eq_false_iff_not]
      omega
    sym => kstep 1; tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 4; tactic =>
    refine hK.out _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr11 ?_ ?_ ?_ ?_
    all_goals (tsimp; try simp only [hrax, hr11, setWidth32_ofNat, signExtend_ofNat32
      (show c < 2 ^ 31 by omega)])

/-- `L408520`: the scan for the cell's end `e`, from position `i`. -/
theorem tr_scan (t : MachineData) (P : RP) (v0 : Nat) (st0 : RefineSt P.n)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (c e : Nat) (stc : RefineSt P.n) (V : BV) (hrep : Rep P V stc)
    (hin : ∀ j, c ≤ j → j < e → P.level < st0.ptn[j]!) (hend : st0.ptn[e]! ≤ P.level)
    (he : e < P.n) (hagree : ∀ j, c ≤ j → j < P.n → stc.ptn[j]! = st0.ptn[j]!)
    (hsm : ∀ j < P.n, st0.ptn[j]! < 2147483648)
    (hK : THide (∀ s' : MachineData, TrM t P v0 V s' →
      s'.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
      s'.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 c →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 528⟩)) :
    ∀ k i (s : MachineData), e - i = k → c < i → i ≤ e → TrM t P v0 V s →
      s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 516⟩ := by
  intro k
  induction k with
  | zero =>
    intro i s hk hci hie hm hr11 hrax
    exact tr_scan_step t P v0 st0 hn hlev c e stc V hrep hin hend he hagree hsm hK i s hci hie hm
      hr11 hrax (THide.mk fun _ _ hlt _ _ => absurd hlt (by omega))
  | succ k ih =>
    intro i s hk hci hie hm hr11 hrax
    exact tr_scan_step t P v0 st0 hn hlev c e stc V hrep hin hend he hagree hsm hK i s hci hie hm
      hr11 hrax (THide.mk fun s' hm' _ hr11' hrax' =>
        ih (i + 1) s' (by omega) (by omega) (by omega) hm' hr11' hrax')

end Head

end Track4.Fn.RefineP
