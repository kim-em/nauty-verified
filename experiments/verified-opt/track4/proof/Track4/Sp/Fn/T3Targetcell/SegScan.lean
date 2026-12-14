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
