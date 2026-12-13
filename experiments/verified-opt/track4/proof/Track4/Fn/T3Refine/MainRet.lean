import Track4.Fn.T3Refine.MainHead

/-!
# After the `nextelement` calls of `.Lmain` (`SegRet1`, `SegRet2`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false

theorem msb32_eq (x : BitVec 32) : x.msb = decide (x.toInt < 0) := by
  rw [BitVec.msb_eq_decide]
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  by_cases h : 2 ^ 31 ≤ x.toNat
  · simp only [h, decide_true]
    split <;> simp <;> omega
  · simp only [h, decide_false]
    split <;> simp <;> omega

theorem sx32_toInt (x : BitVec 32) : BitVec.signExtend 64 x = BitVec.ofInt 64 x.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
  have := @BitVec.toInt_lt 32 x; have := @BitVec.le_toInt 32 x
  rw [Int.bmod_def]; split <;> omega

variable [WellFormedLayout t3Prog]

/-- The post of `SegRet1`. -/
def Ret1Post (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (v : Int) (st : MachineState) :
    Prop :=
  (0 ≤ v ∧ st.pc = tA kPicked ∧ At t P s fr st.data ∧ MapT P st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v) ∨
  (v < 0 ∧ st.pc = tA kRet2 + (-16693) ∧ CallSt t P s fr (tA kRet2) (-1) st.data)

/-- The post of `SegRet2`. -/
def Ret2Post (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (v : Int) (st : MachineState) :
    Prop :=
  (0 ≤ v ∧ st.pc = tA kPicked ∧ At t P s fr st.data ∧ MapT P st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v) ∨
  (v < 0 ∧ st.pc = tA kFinish ∧ At t P s fr st.data ∧ MapT P st.data)

/-- `.Lfound: movslq %eax, %rdx`. -/
theorem mr_found (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (q : MachineData) (v : Int)
    (ha : At t P s fr q) (hT : MapT P q) (hv : (q.regs.rax.toBitVec.setWidth 32).toInt = v) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kPicked ∧ At t P s fr st.data ∧ MapT P st.data ∧
        st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v)
      ⟨q, tA kFound⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, hT.congr rfl rfl rfl rfl rfl, ?_⟩
  show BitVec.signExtend 64 (BitVec.ofNat 32 q.regs.rax.toNat) = _
  rw [ofNat32_toNat, sx32_toInt, hv]

set_option maxHeartbeats 1000000 in
/-- `movq A_ACT(%rsp), %rdi; movl S_M(%rsp), %esi; movl $-1, %edx; call nextelement`. -/
theorem mr_call2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (q : MachineData) (v : Int)
    (ha : At t P s fr q) (hl : Loc s fr) (hT : MapT P q) (hv0 : v < 0) :
    Eventually (step1 t3Prog.toExecutable) (Ret1Post t P s fr v) ⟨q, tA 83⟩ := by
  obtain ⟨F1, h1⟩ := act_arg_load ha.mem
  have h2 := low4 (fr_load ha.mem .m)
  have hm0 := ha.mem
  rw [body_eq_C] at hm0
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim hm0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [ha.rsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact slot_eq ha.rsp .m rfl
  case h_len => exact low4_len _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hmc ?_
    tsimp; rw [ha.rsp]; bv_omega
  case h_len => exact hbs
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [ha.rsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ (Or.inr ⟨hv0, rfl, rfl, ha.df, ha.rom,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, ha.fix, hl, hT.congr rfl rfl rfl rfl rfl, ?_, ?_, ?_⟩)
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptrI P.pact))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_bv]
  · show BitVec.setWidth 32 (BitVec.setWidth 64 _) = _
    rw [pk_sw3264', low4_val, ha.fix.m, BitVec.ofInt_natCast]
  · show BitVec.setWidth 32 (4294967295#64) = BitVec.ofInt 32 (-1)
    decide

set_option maxHeartbeats 1000000 in
/-- `jns .Lfound` after the first call. -/
theorem mr_jns (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (q : MachineData) (v : Int)
    (ha : At t P s fr q) (hl : Loc s fr) (hT : MapT P q)
    (hv : THide ((q.regs.rax.toBitVec.setWidth 32).toInt = v)) (hsf : q.status.sf = decide (v < 0)) :
    Eventually (step1 t3Prog.toExecutable) (Ret1Post t P s fr v) ⟨q, tA 82⟩ := by
  sym =>
  kstep 1
  tactic =>
  by_cases h : v < 0
  · simp only [hsf, h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact mr_call2 t P s fr _ v ha hl hT h
  · simp only [hsf, h, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ ?_ (mr_found t P s fr q v ha hT hv.out)
    rintro st ⟨h1, h2, h3, h4⟩
    exact Or.inl ⟨by omega, h1, h2, h3, h4⟩

set_option maxHeartbeats 1000000 in
/-- **After the first call** (`SegRet1`). -/
theorem seg_ret1 : SegRet1 := by
  intro t P s fr d v hx ha hl hT hv
  show Eventually _ (Ret1Post t P s fr v) _
  have hv' := THide.mk hv; clear hv
  sym =>
  kstep 1
  tactic =>
  rename_i w af
  refine mr_jns t P s fr _ v ?_ hl ?_ ?_ ?_
  · exact ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩
  · exact hT.congr rfl rfl rfl rfl rfl
  · exact hv'
  · simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat,
      BitVec.and_self, msb32_eq, hv'.out]

set_option maxHeartbeats 1000000 in
/-- `js .Lfinish` after the second call. -/
theorem mr_js (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (q : MachineData) (v : Int)
    (ha : At t P s fr q) (hT : MapT P q)
    (hv : THide ((q.regs.rax.toBitVec.setWidth 32).toInt = v)) (hsf : q.status.sf = decide (v < 0)) :
    Eventually (step1 t3Prog.toExecutable) (Ret2Post t P s fr v) ⟨q, tA 88⟩ := by
  sym =>
  kstep 1
  tactic =>
  by_cases h : v < 0
  · simp only [hsf, h, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨h, rfl, ha, hT⟩)
  · simp only [hsf, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ ?_ (mr_found t P s fr q v ha hT hv.out)
    rintro st ⟨h1, h2, h3, h4⟩
    exact Or.inl ⟨by omega, h1, h2, h3, h4⟩

set_option maxHeartbeats 1000000 in
/-- **After the second call** (`SegRet2`). -/
theorem seg_ret2 : SegRet2 := by
  intro t P s fr d v hx ha hl hT hv
  show Eventually _ (Ret2Post t P s fr v) _
  have hv' := THide.mk hv; clear hv
  sym =>
  kstep 1
  tactic =>
  rename_i w af
  refine mr_js t P s fr _ v ?_ ?_ ?_ ?_
  · exact ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩
  · exact hT.congr rfl rfl rfl rfl rfl
  · exact hv'
  · simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat,
      BitVec.and_self, msb32_eq, hv'.out]

end Track3.Refine
