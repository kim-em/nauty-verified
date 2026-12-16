import Track4.Sp.Fn.T3Targetcell.ST1Lib
import Track4.Shared.Lib.Nauty

/-!
# `t3s_targetcell`: H (`SegH`), `.Lsc_H_no` (`SegHno`) and F (`SegF`) (agent ST1)

Ported from the dense iteration's `Fn/T3Targetcell/SegH.lean` and `SegF.lean` (agent KA): the
instructions 9 .. 37 are the same as the dense routine's.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)
open Track3.Targetcell.KA (toInt_ofInt64_small)
open Track3.SpTargetcell.ST1

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]

/-- SegH's post. -/
private def st1_HPost (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (st : MachineState) : Prop :=
  (hintOk P.par ∧ Done t P P.hint s st) ∨
    (¬ hintOk P.par ∧ st.pc = tA kHno ∧ AtE t P s fr st.data ∧ MapE P st.data)

private theorem st1_hint_msb {P : TP} (hP : Fx P) :
    (BitVec.ofInt 64 P.hint &&& BitVec.ofInt 64 P.hint).msb = decide (P.hint < 0) := by
  have h1 := hP.hintge; have h2 := hP.hintlt; have h3 := hP.nlt
  rw [BitVec.and_self, BitVec.msb_eq_toInt, toInt_ofInt64_small (by omega) (by omega)]

private theorem st1_hint_zf {P : TP} (hP : Fx P) :
    ((BitVec.ofInt 64 P.hint &&& BitVec.ofInt 64 P.hint) == BitVec.zero 64) =
      decide (P.hint = 0) := by
  have h1 := hP.hintge; have h2 := hP.hintlt; have h3 := hP.nlt
  rw [BitVec.and_self, Track3.Refine.zero_iff64, toInt_ofInt64_small (by omega) (by omega)]

set_option maxHeartbeats 1000000 in
/-- `.Lsc_H_yes`: `movq %r9, %rax; ret`. -/
private theorem st1_h_yes (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (hP : Fx P) (hA : AtE t P s fr d) (hr9 : d.regs.r9.toBitVec = BitVec.ofInt 64 P.hint)
    (hh : hintOk P.par) :
    Eventually (step1 t3sProg.toExecutable) (st1_HPost t P s fr) ⟨d, tA kHyes⟩ := by
  obtain ⟨F, hF⟩ := ret_load hA.mem
  have h0 : 0 ≤ P.hint := hh.1
  have hv : (BitVec.ofInt 64 P.hint).setWidth 32 = BitVec.ofInt 32 P.hint := by
    rw [show P.hint = ((P.hint.toNat : Nat) : Int) by omega]
    simp only [BitVec.ofInt_natCast, Track3.Refine.setWidth32_ofNat]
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
  refine .done _ (Or.inl ⟨hh, ?_, ?_, hA.df, hA.rom, ⟨s1, s2, s3, s4, s5, s6⟩, ?_, ⟨fr, hA.mem⟩⟩)
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [hA.rsp]; rfl
  · tsimp; rw [hr9, hv]

private theorem st1_h_no (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (hA : AtE t P s fr d) (hE : MapE P d) (hh : ¬ hintOk P.par) :
    Eventually (step1 t3sProg.toExecutable) (st1_HPost t P s fr) ⟨d, tA kHno⟩ :=
  .done _ (Or.inr ⟨hh, rfl, hA, hE⟩)

private theorem st1_addr_prev (p : BitVec 64) {h : Int} (h0 : 0 < h) (h1 : h < 2 ^ 40) :
    p + BitVec.ofInt 64 ((BitVec.ofInt 64 h).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt (-4)) = cellAddr 4 p (h.toNat - 1) := by
  rw [toInt_ofInt64_small (by omega) (by omega), cellAddr, BitVec.add_assoc,
    show Int64.toInt (-4) = -4 from rfl, ← BitVec.ofInt_add,
    show h * ((4 : Nat) : Int) + -4 = ((4 * (h.toNat - 1) : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

set_option maxHeartbeats 1000000 in
/-- `test %r9, %r9; je .Lsc_H_yes; cmpl %ecx, -4(%rdx,%r9,4); jg .Lsc_H_no`. -/
private theorem st1_h_c2 (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (hP : Fx P) (hA : AtE t P s fr d) (hE : MapE P d)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofInt 64 P.hint) (h0 : 0 ≤ P.hint)
    (h1 : P.ptn P.hint.toNat > P.level) :
    Eventually (step1 t3sProg.toExecutable) (st1_HPost t P s fr) ⟨d, tA 14⟩ := by
  have hb40 : P.hint < 2 ^ 40 := by have := hP.hintlt; have := hP.nlt; omega
  have hpn : P.hint.toNat - 1 < P.n := by have := hP.hintlt; omega
  have e1 : (BitVec.ofInt 32 (P.ptn (P.hint.toNat - 1))).toInt = P.ptn (P.hint.toNat - 1) := by
    have := hP.ptn _ hpn
    exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  have f1 : P.hint ≠ 0 → (P.level : Int) < P.ptn (P.hint.toNat - 1) → ¬ hintOk P.par := by
    intro hz hg ⟨_, _, h3⟩
    simp only [TP.par_ptn, TP.par_level, TP.par_hint] at h3
    rcases h3 with h3 | h3
    · exact hz h3
    · omega
  have f2 : ¬ (P.level : Int) < P.ptn (P.hint.toNat - 1) → hintOk P.par := fun hg =>
    ⟨h0, h1, Or.inr (by simp only [TP.par_ptn, TP.par_level, TP.par_hint]; omega)⟩
  sym => kstep 1; tactic =>
  rename_i a _
  refine gen_status _ _ fun st hst => ?_
  have hzf : st.zf = decide (P.hint = 0) := by
    rw [← hst]; simp only [a]; tsimp; rw [hr9]; exact st1_hint_zf hP
  clear_value a
  sym => kstep 1; tactic =>
  simp only [hzf]
  by_cases hz : P.hint = 0
  · simp only [hz, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_h_yes t P s fr _ hP (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr9 ⟨h0, h1, Or.inl hz⟩
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F, hF⟩ := ptn_load hA.mem hpn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hE.rdx, hr9]
    exact (st1_addr_prev P.pp (by omega) hb40).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  have hcnd : (!st2.zf && st2.sf == st2.of) = decide ((P.level : Int) < P.ptn (P.hint.toNat - 1)) := by
    rw [← hst2]
    simp only
    rw [Track3.Refine.cond_g32]
    simp only [Track3.Refine.ofNat32_toNat, hE.rcx, ofInt_ofBytes_toBytes 32 4 rfl, e1,
      Track3.Refine.toInt_ofNat32 hP.levlt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : (P.level : Int) < P.ptn (P.hint.toNat - 1)
  · simp only [hg, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine st1_h_no t P s fr _ (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.st1_congr rfl rfl rfl rfl rfl rfl) (f1 hz hg)
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_h_yes t P s fr _ hP (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr9
      (f2 hg)

set_option maxHeartbeats 1000000 in
/-- `cmpl %ecx, (%rdx,%r9,4); jle .Lsc_H_no` (after `hint ≥ 0`). -/
private theorem st1_h_c1 (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (hP : Fx P) (hA : AtE t P s fr d) (hE : MapE P d)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofInt 64 P.hint) (h0 : 0 ≤ P.hint) :
    Eventually (step1 t3sProg.toExecutable) (st1_HPost t P s fr) ⟨d, tA 12⟩ := by
  have hb40 : P.hint < 2 ^ 40 := by have := hP.hintlt; have := hP.nlt; omega
  have hpn : P.hint.toNat < P.n := by have := hP.hintlt; omega
  have e1 : (BitVec.ofInt 32 (P.ptn P.hint.toNat)).toInt = P.ptn P.hint.toNat := by
    have := hP.ptn _ hpn
    exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofInt 64 P.hint).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp P.hint.toNat := by
    rw [toInt_ofInt64_small (by omega) (by omega), cellAddr,
      show P.hint * ((4 : Nat) : Int) = ((4 * P.hint.toNat : Nat) : Int) by omega,
      BitVec.ofInt_natCast]
  have f1 : P.ptn P.hint.toNat ≤ (P.level : Int) → ¬ hintOk P.par := by
    intro hg ⟨_, h3, _⟩
    simp only [TP.par_ptn, TP.par_level, TP.par_hint] at h3
    omega
  have f2 : ¬ P.ptn P.hint.toNat ≤ (P.level : Int) → P.ptn P.hint.toNat > P.level := by
    intro h; omega
  obtain ⟨F, hF⟩ := ptn_load hA.mem hpn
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
  have hcnd : (st2.sf != st2.of || st2.zf) = decide (P.ptn P.hint.toNat ≤ (P.level : Int)) := by
    rw [← hst2]
    simp only
    rw [Track3.Refine.cond_le32]
    simp only [Track3.Refine.ofNat32_toNat, hE.rcx, ofInt_ofBytes_toBytes 32 4 rfl, e1,
      Track3.Refine.toInt_ofNat32 hP.levlt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : P.ptn P.hint.toNat ≤ (P.level : Int)
  · simp only [hg, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_h_no t P s fr _ (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.st1_congr rfl rfl rfl rfl rfl rfl) (f1 hg)
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_h_c2 t P s fr _ hP (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.st1_congr rfl rfl rfl rfl rfl rfl) hr9 h0 (f2 hg)

set_option maxHeartbeats 1000000 in
/-- **H**: `SegH`. -/
theorem segH_ok : SegH := by
  intro t P s fr d hP hA hE
  have f1 : P.hint < 0 → ¬ hintOk P.par := fun h ⟨h0, _⟩ => by
    simp only [TP.par_hint] at h0; omega
  have f2 : ¬ P.hint < 0 → 0 ≤ P.hint := fun h => by omega
  obtain ⟨F1, h1⟩ := vH_load hA.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rw [hA.rsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hint_val hP]
  sym => kstep 1; tactic =>
  rename_i a _
  refine gen_status _ _ fun st hst => ?_
  have hsf : st.sf = decide (P.hint < 0) := by
    rw [← hst]; simp only [a]; tsimp; exact st1_hint_msb hP
  clear_value a
  clear h1
  sym => kstep 1; tactic =>
  simp only [hsf]
  by_cases hn : P.hint < 0
  · simp only [hn, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_h_no t P s fr _ (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.st1_congr rfl rfl rfl rfl rfl rfl) (f1 hn)
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_h_c1 t P s fr _ hP (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.st1_congr rfl rfl rfl rfl rfl rfl) rfl (f2 hn)

set_option maxHeartbeats 1000000 in
/-- **`.Lsc_H_no`**: `SegHno`. -/
theorem segHno_ok : SegHno := by
  intro t P s fr d hP hA hE
  have f1 : ¬ (P.level ≤ P.tcLevel) → P.tcLevel < P.level := fun h => by omega
  sym => kstep 1; tactic =>
  refine gen_status _ _ fun st hst => ?_
  have hcnd : (st.sf != st.of || st.zf) = decide (P.level ≤ P.tcLevel) := by
    rw [← hst]
    have := Track3.Refine.cond_le32 (BitVec.ofNat 32 P.level) (BitVec.ofNat 32 P.tcLevel)
    rw [Track3.Refine.toInt_ofNat32 hP.levlt, Track3.Refine.toInt_ofNat32 hP.tclt,
      show decide ((P.level : Int) ≤ (P.tcLevel : Int)) = decide (P.level ≤ P.tcLevel) from
        decide_eq_decide.2 Int.ofNat_le] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      BitVec.ofNat_toNat, hE.rcx, hE.r8, Track3.Refine.toInt_ofNat32 hP.levlt,
      Track3.Refine.toInt_ofNat32 hP.tclt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : P.level ≤ P.tcLevel
  · simp only [decide_eq_true hg, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨hg, rfl, hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hE.st1_congr rfl rfl rfl rfl rfl rfl⟩)
  · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine .done _ (Or.inl ⟨f1 hg, rfl, hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hE.st1_congr rfl rfl rfl rfl rfl rfl, ?_⟩)
    tsimp
    simp


set_option maxHeartbeats 1000000 in
/-- `.Lsc_F_none`: `xorl %eax, %eax; ret`. -/
private theorem st1_f_none (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (hA : AtE t P s fr d) :
    Eventually (step1 t3sProg.toExecutable) (Done t P 0 s) ⟨d, tA 32⟩ := by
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
  refine .done _ ⟨?_, ?_, hA.df, hA.rom, ⟨s1, s2, s3, s4, s5, s6⟩, ?_, ⟨fr, hA.mem⟩⟩
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [hA.rsp]; rfl
  · tsimp; simp

set_option maxHeartbeats 1000000 in
/-- `.Lsc_F_found`: `movq %r9, %rax; ret`. -/
private theorem st1_f_found (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (i : Nat) (hA : AtE t P s fr d) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3sProg.toExecutable) (Done t P i s) ⟨d, tA 35⟩ := by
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
  refine .done _ ⟨?_, ?_, hA.df, hA.rom, ⟨s1, s2, s3, s4, s5, s6⟩, ?_, ⟨fr, hA.mem⟩⟩
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [hA.rsp]; rfl
  · tsimp; rw [hr9, Track3.Refine.setWidth32_ofNat, BitVec.ofInt_natCast]

set_option maxHeartbeats 1000000 in
/-- One step of `.Lsc_F` at `i ≤ n`. -/
private theorem st1_f_step (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    {Q : MachineState → Prop} (hP : Fx P) (hA : AtE t P s fr d) (hE : MapE P d) (i : Nat)
    (hi : i ≤ P.n) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 i)
    (hX : THide (i = P.n → ∀ d' : MachineData, AtE t P s fr d' →
      Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA 32⟩))
    (hY : THide (i < P.n → P.ptn i > P.level → ∀ d' : MachineData, AtE t P s fr d' →
      d'.regs.r9 = d.regs.r9 → Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA 35⟩))
    (hZ : THide (i < P.n → P.ptn i ≤ P.level → ∀ d' : MachineData, AtE t P s fr d' →
      MapE P d' → d'.regs.r9.toBitVec = BitVec.ofNat 64 (i + 1) →
      Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA kF⟩)) :
    Eventually (step1 t3sProg.toExecutable) Q ⟨d, tA kF⟩ := by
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
    exact hX.out (g1 hge) _ (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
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
    exact hY.out hlt hg _ (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine hZ.out hlt (by omega) _ (hA.st1_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.st1_congr rfl rfl rfl rfl rfl rfl) ?_
    tsimp
    rw [hr9]; exact Track3.Refine.ofNat64_add_one i

/-- **F**'s loop by induction on `first`'s fuel. -/
private theorem st1_f_loop (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (hP : Fx P) :
    ∀ (k i : Nat) (d : MachineData), AtE t P s fr d → MapE P d →
      d.regs.r9.toBitVec = BitVec.ofNat 64 i → i ≤ P.n → P.n - i ≤ k →
      Eventually (step1 t3sProg.toExecutable)
        (Done t P (if first P.par k i = P.n then 0 else (first P.par k i : Int)) s) ⟨d, tA kF⟩ := by
  intro k
  induction k with
  | zero =>
    intro i d hA hE hr9 hi hk
    have hin : i = P.n := by omega
    refine st1_f_step t P s fr d hP hA hE i hi hr9 (THide.mk fun _ d' hA' => ?_)
      (THide.mk fun h _ => by omega) (THide.mk fun h _ => by omega)
    rw [first, if_pos (by simp [hin])]
    exact st1_f_none t P s fr d' hA'
  | succ k ih =>
    intro i d hA hE hr9 hi hk
    refine st1_f_step t P s fr d hP hA hE i hi hr9 (THide.mk fun hin d' hA' => ?_)
      (THide.mk fun hlt hg d' hA' e9 => ?_) (THide.mk fun hlt hle d' hA' hE' e9 => ?_)
    · have : first P.par (k + 1) i = P.n := by
        rw [first, if_neg (by simp; omega)]; exact hin
      rw [this, if_pos rfl]
      exact st1_f_none t P s fr d' hA'
    · have : first P.par (k + 1) i = i := by
        rw [first, if_neg (by simp; omega)]
      rw [this, if_neg (by omega)]
      exact st1_f_found t P s fr d' i hA' (by rw [e9, hr9])
    · have : first P.par (k + 1) i = first P.par k (i + 1) := by
        rw [first, if_pos (by simp; omega)]
      rw [this]
      exact ih (i + 1) d' hA' hE' e9 (by omega) (by omega)

/-- **F**: `SegF`. -/
theorem segF_ok : SegF := by
  intro t P s fr d k i hP hA hE hr9 hi hk
  exact st1_f_loop t P s fr hP k i d hA hE hr9 hi hk

end

end Track3.SpTargetcell
