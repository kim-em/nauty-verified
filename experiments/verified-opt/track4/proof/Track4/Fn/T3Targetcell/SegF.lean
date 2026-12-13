import Track4.Fn.T3Targetcell.SegHLib

/-!
# `t3_targetcell`: F (the first nonsingleton cell, `SegF`) (agent KA)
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

section
variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- `.Ltc_F_none`: `xorl %eax, %eax; ret`. -/
private theorem f_none (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hA : AtE t P s fr d) :
    Eventually (step1 t3tcProg.toExecutable) (Done t P 0) ⟨d, tA 32⟩ := by
  obtain ⟨F, hF⟩ := ret_load hA.mem
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hA.rsp]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hA.saved
  refine .done _ ⟨?_, ?_, hA.df, hA.rom, ⟨s1, s2, s3, s4, s5, s6⟩, ?_, ⟨s, fr, hA.mem⟩⟩
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [hA.rsp]; rfl
  · tsimp; simp

set_option maxHeartbeats 1000000 in
/-- `.Ltc_F_found`: `movq %r9, %rax; ret`. -/
private theorem f_found (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i : Nat) (hA : AtE t P s fr d) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3tcProg.toExecutable) (Done t P i) ⟨d, tA 35⟩ := by
  obtain ⟨F, hF⟩ := ret_load hA.mem
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hA.rsp]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hA.saved
  refine .done _ ⟨?_, ?_, hA.df, hA.rom, ⟨s1, s2, s3, s4, s5, s6⟩, ?_, ⟨s, fr, hA.mem⟩⟩
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [hA.rsp]; rfl
  · tsimp; rw [hr9, Track3.Refine.setWidth32_ofNat]

set_option maxHeartbeats 1000000 in
/-- One step of `.Ltc_F` at `i ≤ n`. -/
private theorem f_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hP : Fx P) (hA : AtE t P s fr d) (hE : MapE P d) (i : Nat)
    (hi : i ≤ P.n) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 i)
    (hX : THide (i = P.n → ∀ d' : MachineData, AtE t P s fr d' →
      Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA 32⟩))
    (hY : THide (i < P.n → P.ptn i > P.level → ∀ d' : MachineData, AtE t P s fr d' →
      d'.regs.r9 = d.regs.r9 → Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA 35⟩))
    (hZ : THide (i < P.n → P.ptn i ≤ P.level → ∀ d' : MachineData, AtE t P s fr d' →
      MapE P d' → d'.regs.r9.toBitVec = BitVec.ofNat 64 (i + 1) →
      Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kF⟩)) :
    Eventually (step1 t3tcProg.toExecutable) Q ⟨d, tA kF⟩ := by
  have hn := hP.nlt
  have e1 : (BitVec.ofNat 64 i).toInt = i := Track3.Refine.toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 P.n).toInt = P.n := Track3.Refine.toInt_ofNat64 (by omega)
  have g1 : (P.n : Int) ≤ i → i = P.n := fun h => by omega
  have g2 : ¬ (P.n : Int) ≤ i → i < P.n := fun h => by omega
  sym => kstep 1; tactic =>
  rename_i a st
  have hcnd : (st.sf == st.of) = decide ((P.n : Int) ≤ i) := by
    simp only [st, a]
    rw [Track3.Refine.cond_ge64]
    tsimp
    rw [hr9, hE.rax, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : (P.n : Int) ≤ i
  · simp only [decide_eq_true hge, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out (g1 hge) _ (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
  have hlt := g2 hge
  obtain ⟨F, hF⟩ := ptn_load hA.mem hlt
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofNat 64 i).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp i := by
    rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr]
  have e3 : (BitVec.ofInt 32 (P.ptn i)).toInt = P.ptn i := by
    have := hP.ptn _ hlt
    exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hE.rdx, hr9, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  have hcnd : (!st2.zf && st2.sf == st2.of) = decide ((P.level : Int) < P.ptn i) := by
    rw [← hst2]
    simp only
    rw [Track3.Refine.cond_g32]
    simp only [Track3.Refine.ofNat32_toNat, hE.rcx, ofInt_ofBytes_toBytes 32 4 rfl, e3,
      Track3.Refine.toInt_ofNat32 hP.levlt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : (P.level : Int) < P.ptn i
  · simp only [decide_eq_true hg, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hY.out hlt hg _ (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine hZ.out hlt (by omega) _ (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.ka_congr rfl rfl rfl rfl rfl rfl rfl) ?_
    tsimp
    rw [hr9]; exact Track3.Refine.ofNat64_add_one i

/-- **F**'s loop by induction on `first`'s fuel. -/
private theorem f_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P) :
    ∀ (k i : Nat) (d : MachineData), AtE t P s fr d → MapE P d →
      d.regs.r9.toBitVec = BitVec.ofNat 64 i → i ≤ P.n → P.n - i ≤ k →
      Eventually (step1 t3tcProg.toExecutable)
        (Done t P (if first P.par k i = P.n then 0 else first P.par k i)) ⟨d, tA kF⟩ := by
  intro k
  induction k with
  | zero =>
    intro i d hA hE hr9 hi hk
    have hin : i = P.n := by omega
    refine f_step t P s fr d hP hA hE i hi hr9 (THide.mk fun _ d' hA' => ?_)
      (THide.mk fun h _ => by omega) (THide.mk fun h _ => by omega)
    rw [first, if_pos (by simp [hin])]
    exact f_none t P s fr d' hA'
  | succ k ih =>
    intro i d hA hE hr9 hi hk
    refine f_step t P s fr d hP hA hE i hi hr9 (THide.mk fun hin d' hA' => ?_)
      (THide.mk fun hlt hg d' hA' e9 => ?_) (THide.mk fun hlt hle d' hA' hE' e9 => ?_)
    · have : first P.par (k + 1) i = P.n := by
        rw [first, if_neg (by simp; omega)]; exact hin
      rw [this, if_pos rfl]
      exact f_none t P s fr d' hA'
    · have : first P.par (k + 1) i = i := by
        rw [first, if_neg (by simp; omega)]
      rw [this, if_neg (by omega)]
      exact f_found t P s fr d' i hA' (by rw [e9, hr9])
    · have : first P.par (k + 1) i = first P.par k (i + 1) := by
        rw [first, if_pos (by simp; omega)]
      rw [this]
      exact ih (i + 1) d' hA' hE' e9 (by omega) (by omega)

/-- **F**: `SegF`. -/
theorem segF_ok : SegF := by
  intro t P s fr d k i hP hA hE hr9 hi hk
  exact f_loop t P s fr hP k i d hA hE hr9 hi hk

end

end Track3.Targetcell
