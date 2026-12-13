import Track4.Fn.T3Refine.Segs
import Track4.Fn.T3Refine.MainLib

/-!
# `.Lmain`: the main loop's head (`SegHead`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

theorem pk_sw3264' (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

set_option linter.unusedSimpArgs false

variable [WellFormedLayout t3Prog]

/-- `SegHead`'s post. -/
def HeadPost (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (st : MachineState) : Prop :=
  (st.pc = tA kFinish ∧ ¬ s.numcells < P.n ∧ At t P s fr st.data ∧ MapT P st.data) ∨
  (st.pc = tA kPicked ∧ s.numcells < P.n ∧ isElt s.active s.hint.toNat = true ∧
    At t P s fr st.data ∧ MapT P st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 s.hint.toNat) ∨
  (st.pc = tA kRet1 + (-16667) ∧ s.numcells < P.n ∧ isElt s.active s.hint.toNat = false ∧
    CallSt t P s fr (tA kRet1) s.hint st.data)

set_option maxHeartbeats 1000000 in
/-- `movl S_M(%rsp), %esi; call nextelement` (the first call). -/
theorem mh_call1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (q : MachineData)
    (ha : At t P s fr q) (hl : Loc s fr) (hT : MapT P q)
    (hrdi : q.regs.rdi.toBitVec = P.pact) (hrdx : q.regs.rdx.toBitVec = BitVec.ofInt 64 s.hint)
    (hnc : s.numcells < P.n) (hm : isElt s.active s.hint.toNat = false) :
    Eventually (step1 t3Prog.toExecutable) (HeadPost t P s fr) ⟨q, tA 79⟩ := by
  have h1 := low4 (fr_load ha.mem .m)
  have hm0 := ha.mem
  rw [body_eq_C] at hm0
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim hm0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .m rfl
  case h_len => exact low4_len _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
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
  refine .done _ (Or.inr (Or.inr ⟨rfl, hnc, hm, rfl, ha.df, ha.rom,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, ha.fix, hl, hT.congr rfl rfl rfl rfl rfl, hrdi, ?_, ?_⟩))
  · show BitVec.setWidth 32 (BitVec.setWidth 64 _) = _
    rw [pk_sw3264', low4_val, ha.fix.m, BitVec.ofInt_natCast]
  · show BitVec.setWidth 32 q.regs.rdx.toBitVec = _
    rw [hrdx, setWidth_ofInt64]

set_option maxHeartbeats 1000000 in
/-- `testq %rsi, (%rdi,%rax,8); jne .Lpicked` (`ISELEMENT(active, hint)`). -/
theorem mh_test (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (q : MachineData)
    (hx : Fx P) (ha : At t P s fr q) (hl : Loc s fr) (hT : MapT P q)
    (hh0 : 0 ≤ s.hint) (hh1 : s.hint < P.n)
    (hrdi : q.regs.rdi.toBitVec = P.pact) (hrdx : q.regs.rdx.toBitVec = BitVec.ofInt 64 s.hint)
    (hrax : q.regs.rax.toBitVec = BitVec.ofNat 64 (s.hint.toNat / 64))
    (hrsi : q.regs.rsi.toBitVec = bit s.hint.toNat)
    (hnc : s.numcells < P.n) :
    Eventually (step1 t3Prog.toExecutable) (HeadPost t P s fr) ⟨q, tA 77⟩ := by
  have hq : s.hint.toNat / 64 < P.M := by have := hx.nM; omega
  obtain ⟨F1, h1⟩ := active_load ha.mem hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [hrdi, hrax]; exact (lea8' _ (by have := hx.Mlt; omega)).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrsi, isElt_zf]
  sym =>
  kstep 1
  tactic =>
  have hpos : BitVec.ofInt 64 s.hint = BitVec.ofNat 64 s.hint.toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hh0]
  cases hb : isElt s.active s.hint.toNat
  · simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    sym => kstep 0; tactic =>
    exact mh_call1 t P s fr _ ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩ hl
      (hT.congr rfl rfl rfl rfl rfl) hrdi hrdx hnc hb
  · simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr (Or.inl ⟨rfl, hnc, hb, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
      hT.congr rfl rfl rfl rfl rfl, by rw [← hpos]; exact hrdx⟩))

set_option maxHeartbeats 1000000 in
theorem mh_hint (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hx : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hT : MapT P d) (hg : Glob P s)
    (hnc : s.numcells < P.n) :
    Eventually (step1 t3Prog.toExecutable) (HeadPost t P s fr) ⟨d, tA 70⟩ := by
  obtain ⟨F1, h1⟩ := act_arg_load ha.mem
  have h2 := fr_load ha.mem .hint
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [ha.rsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact slot_eq ha.rsp .hint rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af
  sym =>
  kstep 3
  tactic =>
  have hh0 : 0 ≤ s.hint := hg.hint.1
  have hh1 : s.hint < P.n := hg.hint.2
  have hpos : BitVec.ofInt 64 s.hint = BitVec.ofNat 64 s.hint.toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hh0]
  rename_i cnt
  have hc : cnt = s.hint.toNat % 64 := by
    simp only [cnt, hl.hint, ofInt_ofBytes_toBytes 64 8 rfl, hpos, Nat.shiftRight_zero,
      BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hc
  have := hx.nlt
  simp only [hl.hint, ofInt_ofBytes_toBytes 64 8 rfl, hpos, Track4.Fn.ofNat_toNat_bv,
    BitVec.ofInt_natCast, bit_eq]
  have hax : (BitVec.ofNat 64 s.hint.toNat).ushiftRight 6 = BitVec.ofNat 64 (s.hint.toNat / 64) :=
    ushr6_ofNat _ (by omega)
  have key := fun q hA hTq hrdi hrdx hrax hrsi =>
    mh_test t P s fr q hx hA hl hTq hh0 hh1 hrdi hrdx hrax hrsi hnc
  have hA : ∀ {q : MachineData}, q.regs.rsp = d.regs.rsp → q.df = d.df → q.rom = d.rom →
      q.dmem = d.dmem → At t P s fr q := fun h1 h2 h3 h4 =>
    ⟨h1 ▸ ha.rsp, h2 ▸ ha.df, h3 ▸ ha.rom, h4 ▸ ha.mem, ha.fix⟩
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    refine key _ (hA rfl rfl rfl rfl) (hT.congr rfl rfl rfl rfl rfl) rfl hpos.symm hax ?_
    show _ = (1#64 <<< 63) >>> (s.hint.toNat % 64)
    rw [hz]; rfl
  simp only [Kraken.Effects.All]; intro af2
  split
  · split
    · exact key _ (hA rfl rfl rfl rfl) (hT.congr rfl rfl rfl rfl rfl) rfl hpos.symm hax rfl
    · simp only [Kraken.Effects.All]; intro of
      exact key _ (hA rfl rfl rfl rfl) (hT.congr rfl rfl rfl rfl rfl) rfl hpos.symm hax rfl
  · exfalso; omega

set_option maxHeartbeats 1000000 in
/-- **`.Lmain`** (`SegHead`). -/
theorem seg_head : SegHead := by
  intro t P s fr d hx ha hl hT hg
  show Eventually _ (HeadPost t P s fr) _
  have h1 := fr_load ha.mem .pnc
  have hnc := nc_load ha.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; rw [ha.rsp]; simp [SF.off]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hnc ?_
    tsimp
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.pnc, BitVec.ofInt_toInt]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v0 st0
  have hnc32 : 0 ≤ s.numcells ∧ s.numcells < 2147483648 := by
    have := hg.nc; have := hx.nlt; omega
  have hbp : BitVec.ofNat 32 d.regs.rbp.toNat = BitVec.ofNat 32 P.n := by
    rw [ofNat32_toNat, hT.rbp, setWidth32_ofNat]
  have hge : (st0.sf == st0.of) = decide ((P.n : Int) ≤ s.numcells) := by
    simp only [st0, v0, hbp, ofInt_ofBytes_toBytes 32 4 rfl, cond_ge32]
    rw [toInt_ofNat32 (by have := hx.nlt; omega), toInt_ofInt32 (by omega) (by omega)]
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (P.n : Int) ≤ s.numcells
  · simp only [hge, hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, Int.not_lt.mpr hc, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
      hT.congr rfl rfl rfl rfl rfl⟩)
  simp only [hge, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact mh_hint t P s fr _ hx ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩ hl
    (hT.congr rfl rfl rfl rfl rfl) hg (Int.not_le.mp hc)

end Track3.Refine
