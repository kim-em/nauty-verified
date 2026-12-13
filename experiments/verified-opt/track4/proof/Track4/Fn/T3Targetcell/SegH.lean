import Track4.Fn.T3Targetcell.SegHLib

/-!
# `t3_targetcell`: H (the hint, `SegH`) and `.Ltc_H_no` (`SegHno`) (agent KA)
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

/-- SegH's post. -/
private def HPost (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (st : MachineState) : Prop :=
  (hintOk P.par ∧ Done t P P.hint.toNat st) ∨
    (¬ hintOk P.par ∧ st.pc = tA kHno ∧ AtE t P s fr st.data ∧ MapE P st.data)

private theorem hint_msb {P : TP} (hP : Fx P) :
    (BitVec.ofInt 64 P.hint &&& BitVec.ofInt 64 P.hint).msb = decide (P.hint < 0) := by
  have h1 := hP.hintge; have h2 := hP.hintlt; have h3 := hP.nlt
  rw [BitVec.and_self, BitVec.msb_eq_toInt, toInt_ofInt64_small (by omega) (by omega)]

private theorem hint_zf {P : TP} (hP : Fx P) :
    ((BitVec.ofInt 64 P.hint &&& BitVec.ofInt 64 P.hint) == BitVec.zero 64) =
      decide (P.hint = 0) := by
  have h1 := hP.hintge; have h2 := hP.hintlt; have h3 := hP.nlt
  rw [BitVec.and_self, Track3.Refine.zero_iff64, toInt_ofInt64_small (by omega) (by omega)]

set_option maxHeartbeats 1000000 in
/-- `.Ltc_H_yes`: `movq %r9, %rax; ret`. -/
private theorem h_yes (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hP : Fx P) (hA : AtE t P s fr d) (hr9 : d.regs.r9.toBitVec = BitVec.ofInt 64 P.hint)
    (hh : hintOk P.par) :
    Eventually (step1 t3tcProg.toExecutable) (HPost t P s fr) ⟨d, tA kHyes⟩ := by
  obtain ⟨F, hF⟩ := ret_load hA.mem
  have h0 : 0 ≤ P.hint := hh.1
  have hv : (BitVec.ofInt 64 P.hint).setWidth 32 = BitVec.ofNat 32 P.hint.toNat := by
    rw [show P.hint = ((P.hint.toNat : Nat) : Int) by omega, BitVec.ofInt_natCast,
      Track3.Refine.setWidth32_ofNat, Int.toNat_natCast]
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
  refine .done _ (Or.inl ⟨hh, ?_, ?_, hA.df, hA.rom, ⟨s1, s2, s3, s4, s5, s6⟩, ?_, ⟨s, fr, hA.mem⟩⟩)
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [hA.rsp]; rfl
  · tsimp; rw [hr9, hv]

private theorem h_no (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hA : AtE t P s fr d) (hE : MapE P d) (hh : ¬ hintOk P.par) :
    Eventually (step1 t3tcProg.toExecutable) (HPost t P s fr) ⟨d, tA kHno⟩ :=
  .done _ (Or.inr ⟨hh, rfl, hA, hE⟩)

private theorem addr_prev (p : BitVec 64) {h : Int} (h0 : 0 < h) (h1 : h < 2 ^ 40) :
    p + BitVec.ofInt 64 ((BitVec.ofInt 64 h).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt (-4)) = cellAddr 4 p (h.toNat - 1) := by
  rw [toInt_ofInt64_small (by omega) (by omega), cellAddr, BitVec.add_assoc,
    show Int64.toInt (-4) = -4 from rfl, ← BitVec.ofInt_add,
    show h * ((4 : Nat) : Int) + -4 = ((4 * (h.toNat - 1) : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

set_option maxHeartbeats 1000000 in
/-- `test %r9, %r9; je .Ltc_H_yes; cmpl %ecx, -4(%rdx,%r9,4); jg .Ltc_H_no`. -/
private theorem h_c2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hP : Fx P) (hA : AtE t P s fr d) (hE : MapE P d)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofInt 64 P.hint) (h0 : 0 ≤ P.hint)
    (h1 : P.ptn P.hint.toNat > P.level) :
    Eventually (step1 t3tcProg.toExecutable) (HPost t P s fr) ⟨d, tA 14⟩ := by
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
    rw [← hst]; simp only [a]; tsimp; rw [hr9]; exact hint_zf hP
  clear_value a
  sym => kstep 1; tactic =>
  simp only [hzf]
  by_cases hz : P.hint = 0
  · simp only [hz, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact h_yes t P s fr _ hP (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr9 ⟨h0, h1, Or.inl hz⟩
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F, hF⟩ := ptn_load hA.mem hpn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hE.rdx, hr9]
    exact (addr_prev P.pp (by omega) hb40).symm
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
    refine h_no t P s fr _ (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.ka_congr rfl rfl rfl rfl rfl rfl rfl) (f1 hz hg)
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact h_yes t P s fr _ hP (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hr9
      (f2 hg)

set_option maxHeartbeats 1000000 in
/-- `cmpl %ecx, (%rdx,%r9,4); jle .Ltc_H_no` (after `hint ≥ 0`). -/
private theorem h_c1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hP : Fx P) (hA : AtE t P s fr d) (hE : MapE P d)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofInt 64 P.hint) (h0 : 0 ≤ P.hint) :
    Eventually (step1 t3tcProg.toExecutable) (HPost t P s fr) ⟨d, tA 12⟩ := by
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
    exact h_no t P s fr _ (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.ka_congr rfl rfl rfl rfl rfl rfl rfl) (f1 hg)
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact h_c2 t P s fr _ hP (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.ka_congr rfl rfl rfl rfl rfl rfl rfl) hr9 h0 (f2 hg)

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
    rw [← hst]; simp only [a]; tsimp; exact hint_msb hP
  clear_value a
  clear h1
  sym => kstep 1; tactic =>
  simp only [hsf]
  by_cases hn : P.hint < 0
  · simp only [hn, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact h_no t P s fr _ (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.ka_congr rfl rfl rfl rfl rfl rfl rfl) (f1 hn)
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact h_c1 t P s fr _ hP (hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (hE.ka_congr rfl rfl rfl rfl rfl rfl rfl) rfl (f2 hn)

set_option maxHeartbeats 1000000 in
/-- **`.Ltc_H_no`**: `SegHno`. -/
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
    exact .done _ (Or.inr ⟨hg, rfl, hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hE.ka_congr rfl rfl rfl rfl rfl rfl rfl⟩)
  · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine .done _ (Or.inl ⟨f1 hg, rfl, hA.ka_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hE.ka_congr rfl rfl rfl rfl rfl rfl rfl, ?_⟩)
    tsimp
    simp

end

end Track3.Targetcell
