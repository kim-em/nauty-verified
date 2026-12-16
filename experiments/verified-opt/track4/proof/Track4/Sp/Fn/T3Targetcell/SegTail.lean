import Track4.Sp.Fn.T3Targetcell.ST1Lib
import Track4.Shared.Lib.Nauty

/-!
# `t3s_targetcell`: the cell loop's tail (`SegK0`, `SegCmp`, `SegCnext`), `.Lsc_best`
(`SegBest`) and the epilogue (`SegRet`) (agent ST1)
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)
open Track3.SpTargetcell.ST1

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 1000000 in
/-- **`SegRet`**: six pops and `ret`. -/
theorem segRet_ok : SegRet := by
  intro t P s fr d res ha hres
  have g1 := fr_load ha.mem (j := 0) (by decide)
  have g2 := fr_load ha.mem (j := 1) (by decide)
  have g3 := fr_load ha.mem (j := 2) (by decide)
  have g4 := fr_load ha.mem (j := 3) (by decide)
  have g5 := fr_load ha.mem (j := 4) (by decide)
  have g6 := fr_load ha.mem (j := 5) (by decide)
  obtain ⟨F7, g7⟩ := ret_load ha.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g1.choose_spec ?_
    tsimp; rw [ha.rsp]; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g2.choose_spec ?_
    tsimp; rw [ha.rsp]; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g3.choose_spec ?_
    tsimp; rw [ha.rsp]; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g4.choose_spec ?_
    tsimp; rw [ha.rsp]; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g5.choose_spec ?_
    tsimp; rw [ha.rsp]; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g6.choose_spec ?_
    tsimp; rw [ha.rsp]; simp only [cellAddr]; all_goals bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g7 ?_
    tsimp; rw [ha.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨?_, ?_, ha.df, ha.rom, ?_, ?_, ⟨fr, ha.mem⟩⟩
  · simp [ofInt_ofBytes_toBytes 64 8 rfl]
  · tsimp; rw [ha.rsp]; bv_omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.mp <;>
      simp [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.rbx, ha.fix.rbp, ha.fix.r12, ha.fix.r13,
        ha.fix.r14, ha.fix.r15]
  · exact hres

set_option maxHeartbeats 1000000 in
/-- **`SegBest`**: `movq work1, %rax; movslq (%rax,%r15,4), %rax`. -/
theorem segBest_ok : SegBest := by
  intro t P s fr d nnt i mx best hP hA hC hb h2 h0 h1
  have hc1 := hP.c1
  have hnl := hP.nlt
  obtain ⟨F, hF⟩ := sn_w1_load hA.mem
  obtain ⟨G, hG⟩ := w1_load hA.mem (i := best) (by omega)
  have ea : P.w1 + BitVec.ofInt 64 ((BitVec.ofNat 64 best).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.w1 best := by
    rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hF (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hG ?_
    tsimp
    rw [hC.r15, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, hA.st1_congr rfl rfl rfl rfl, ?_⟩
  tsimp
  have h1' : s.w1 best < 2 ^ 31 := Int.lt_of_lt_of_le h1 (by
    have : P.n ≤ 2 ^ 31 := by have := hP.nlt; omega
    exact_mod_cast this)
  exact sx_ofInt (by omega) h1'

private theorem st1_jle_test (hc : Nat) (h : hc < 2 ^ 62) :
    ((BitVec.ofNat 64 hc).msb != false || BitVec.ofNat 64 hc == BitVec.zero 64) =
      decide (hc = 0) := by
  have h1 : (BitVec.ofNat 64 hc).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_false_iff_not, Nat.not_le]; omega
  have h2 : (BitVec.ofNat 64 hc == BitVec.zero 64) = decide (hc = 0) := by
    rw [Track3.Refine.zero_iff64, Track3.Refine.toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  rw [h1, h2]; simp

set_option maxHeartbeats 1000000 in
/-- **`SegK0`**: `xorl %ebp, %ebp; testq %rbx, %rbx; jle .Lsc_cmp`, then SIZE in `r11` and
`h = 0`. -/
theorem segK0_ok : SegK0 := by
  intro t P s fr d nnt i mx best hc hP hA hC hrbx hhc h2
  have hn := hP.nlt
  sym => kstep 1; tactic =>
  rename_i v1 af
  have hv : v1 = 0#32 := by simp only [v1]; simp
  clear_value v1
  subst hv
  sym => kstep 1; tactic =>
  rename_i a _
  refine gen_status _ _ fun st hst => ?_
  have hcnd : (st.sf != st.of || st.zf) = decide (hc = 0) := by
    rw [← hst]; simp only [a]; tsimp; rw [hrbx]
    try simp only [BitVec.and_self]
    exact st1_jle_test hc (by omega)
  clear_value a
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases h : hc = 0
  · simp only [decide_eq_true h, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st1_congr rfl rfl rfl rfl, Or.inl ⟨h, rfl,
      ⟨hC.rdi, hC.rcx, hC.r8, hC.r9, hC.r10, hC.r12, hC.r13, hC.r14, hC.r15⟩, rfl⟩⟩
  simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F, hF⟩ := sn_w1_load hA.mem
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hF (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ptr_val]
  sym => kstep 1; tactic =>
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Track4.Fn.ofNat_toNat_bv,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Kraken.Effects.All]
  intro af
  rw [hC.rcx, shr_ofNat _ (by omega)]
  sym => kstep 1; tactic =>
  sym => kstep 1; tactic =>
  rename_i v2 af2
  have hv : v2 = 0#32 := by simp only [v2]; simp
  clear_value v2
  subst hv
  refine .done _ ⟨hA.st1_congr rfl rfl rfl rfl, Or.inr ⟨h, rfl,
    ⟨⟨hC.rdi, hC.rcx, hC.r8, hC.r9, hC.r10, hC.r12, hC.r13, hC.r14, hC.r15⟩, ?_, rfl, hrbx, rfl⟩⟩⟩
  tsimp
  rw [Track3.Refine.idx_addrK 4 _ (by omega)]

end

/-! ## Corrected statements (the frozen ones lack `Fx P`: without a bound on `n` the 64-bit
compares can wrap) -/

section Fixed
variable [WellFormedLayout t3sProg]

/-- `SegCmp` with `Fx P` added. -/
def SegCmp' : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best cnt : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → d.regs.rbp.toBitVec = BitVec.ofNat 64 cnt →
    -1 ≤ mx → mx ≤ P.n → cnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kCnext ∧ At t P s fr st.data ∧
        ((mx < (cnt : Int) ∧ MapC P nnt i (cnt : Int) i st.data) ∨
         ((cnt : Int) ≤ mx ∧ MapC P nnt i mx best st.data)))
      ⟨d, tA kCmp⟩

/-- `SegCnext` with `Fx P` added. -/
def SegCnext' : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → i < nnt → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧ MapC P nnt (i + 1) mx best st.data ∧
        ((i + 1 < nnt ∧ st.pc = tA kC) ∨ (nnt ≤ i + 1 ∧ st.pc = tA kBest)))
      ⟨d, tA kCnext⟩

set_option maxHeartbeats 1000000 in
/-- **`SegCnext'`**: `incq %r13; cmpq %r12, %r13; jl .Lsc_C`. -/
theorem segCnext_ok : SegCnext' := by
  intro t P s fr d nnt i mx best hP hA hC hi h2
  have hn := hP.nlt
  sym => kstep 1; tactic =>
  rename_i v1 st1
  have hv : v1 = BitVec.ofNat 64 (i + 1) := by
    simp (config := {zetaDelta := true}) only [v1, hC.r13, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    exact Track3.Refine.ofNat64_add_one i
  clear_value v1 st1
  subst hv
  sym => kstep 1; tactic =>
  rename_i v2 st2
  have hc : (st2.sf != st2.of) = decide (i + 1 < nnt) := by
    simp (config := {zetaDelta := true}) only [hC.r12, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [Track3.Refine.cond_l64, Track3.Refine.toInt_ofNat64 (by omega),
      Track3.Refine.toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value v2 st2
  sym => kstep 1; tactic =>
  simp only [hc]
  by_cases h : i + 1 < nnt
  · simp only [decide_eq_true h, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st1_congr rfl rfl rfl rfl,
      ⟨hC.rdi, hC.rcx, hC.r8, hC.r9, hC.r10, hC.r12, rfl, hC.r14, hC.r15⟩, Or.inl ⟨h, rfl⟩⟩
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st1_congr rfl rfl rfl rfl,
      ⟨hC.rdi, hC.rcx, hC.r8, hC.r9, hC.r10, hC.r12, rfl, hC.r14, hC.r15⟩,
      Or.inr ⟨by omega, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- **`SegCmp'`**: `cmpq %r14, %rbp; jle .Lsc_Cnext; movq %r13, %r15; movq %rbp, %r14`. -/
theorem segCmp_ok : SegCmp' := by
  intro t P s fr d nnt i mx best cnt hP hA hC hrbp hm1 hm2 hc2
  have hn := hP.nlt
  have hm3 : mx < 2 ^ 31 := Int.lt_of_le_of_lt hm2 (by
    have : P.n < 2 ^ 31 := by omega
    exact_mod_cast this)
  sym => kstep 1; tactic =>
  rename_i v2 st2
  have hc : (st2.sf != st2.of || st2.zf) = decide ((cnt : Int) ≤ mx) := by
    simp (config := {zetaDelta := true}) only [hC.r14, hrbp, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [Track3.Refine.cond_le64, Track3.Refine.toInt_ofNat64 (by omega),
      Track3.Targetcell.KA.toInt_ofInt64_small (by omega) (by omega)]
  clear_value v2 st2
  sym => kstep 1; tactic =>
  simp only [hc]
  by_cases h : (cnt : Int) ≤ mx
  · simp only [decide_eq_true h, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, hA.st1_congr rfl rfl rfl rfl, Or.inr ⟨h,
      ⟨hC.rdi, hC.rcx, hC.r8, hC.r9, hC.r10, hC.r12, hC.r13, hC.r14, hC.r15⟩⟩⟩
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, hA.st1_congr rfl rfl rfl rfl, Or.inl ⟨by omega,
      ⟨hC.rdi, hC.rcx, hC.r8, hC.r9, hC.r10, hC.r12, hC.r13, ?_, ?_⟩⟩⟩
    · tsimp; rw [hrbp, BitVec.ofInt_natCast]
    · tsimp; rw [hC.r13]

end Fixed

end Track3.SpTargetcell
