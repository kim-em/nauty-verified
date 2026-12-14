import Track4.Sp.Fn.RefineSg.DistCTH

/-!
# `TailSeg`, part J: the replace's tests (1474-1486) and `L40c170` (1517-1519)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (replace)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- **1517-1519**: `r13d = last`, back to the head 226. -/
theorem dt_1517 (t : MachineData) (P : RP) (last : Nat) (s : RefineSt P.n) (V : BV)
    (m : MachineData) (hD : DM t P s V m)
    (h14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧ ∃ V',
        DM t P s V' m'.data ∧ m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last)
      ⟨m, refineSgProg.toExecutable.addrOf 1517⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have h13 : s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, h14]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e1
  have hdm := hD.mv' e4 e3 e1 e2 e6 e5 e7 e8
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, V, hdm, h13⟩

set_option maxHeartbeats 12000000 in
/-- **1474-1486**: `bigpos = -1` or `first` already active: to 1517; else to 1487. -/
theorem dt_1474 (t : MachineData) (P : RP) (first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hX : DtFX t P first last s bp V m) (hfn : first < P.n)
    (hbp : ∀ p, bp = some p → p < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 1517 1555) ∧
          replace first true s bp = s ∧ DM t P s V m'.data ∧
          m'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1487 1555) ∧ ∃ p, bp = some p ∧
          s.active.mem first = false ∧ J1487 t P first last s p V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1474⟩ := by
  have hD := hX.dm
  have hm := hD.at_.mem
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (bp = none) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hX.rbp]
    rw [cond_z32]
    cases bp with
    | none => simp only [bpI]; decide
    | some p =>
      have hp := hbp p rfl
      simp only [bpI, pk_ofInt32_nat, reduceCtorEq, decide_false, decide_eq_false_iff_not]
      intro h
      have := congrArg BitVec.toNat h
      simp at this
      omega
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = m.regs ∧ s1.dmem = m.dmem ∧ s1.rom = m.rom ∧ s1.df = m.df ∧
      s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5⟩ := e1
  have hdm1 := hD.mv' e2 e3 (by rw [e1]) e4 (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1])
  sym =>
  kstep 1
  tactic =>
  simp only [e5]
  cases bp with
  | none =>
    simp only [hcnd, decide_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, rfl, hdm1, by rw [e1]; exact hX.r14⟩)
  | some p =>
    have hp := hbp p rfl
    simp only [hcnd, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
    try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 4
    tactic =>
    refine pk_ckpt fun s2 hs2 => ?_
    have hrsi2 : s2.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64) := by
      subst hs2
      simp (config := { zetaDelta := true }) only [pk_lo32, e1, hX.r13,
        pk_sar6 (show first < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
        pk_sext (show first / 64 < 2147483648 by omega), hD.act, BitVec.ofInt_toInt]
      first
        | exact pk_idx8 (by omega)
        | (rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
           exact (BitVec.add_zero _).symm.trans (pk_idx8 (by omega)))
    have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (first % 64) := by
      subst hs2
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
        Track4.Fn.RefineP.pk_sw3264, e1]
      exact dt_and63 first _ hX.r13
    have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = m.dmem ∧
        s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧
        s2.regs.r8 = m.regs.r8 ∧ s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbp = m.regs.rbp ∧
        s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 := by
      subst hs2
      exact ⟨by rw [e1], e4, e3, e2, by rw [e1], by rw [e1], by rw [e1], by rw [e1], by rw [e1],
        by rw [e1], by rw [e1]⟩
    clear hs2
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := f1
    refine dt_rom1483 _ (first % 64) (Nat.mod_lt _ (by decide))
      (by rw [f3]; exact hD.at_.mach.rom.1) (by rw [f4]; exact hab) hrax2 ?_
    have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
    rw [← f4] at hm
    obtain ⟨Fa, ha⟩ := aw_load hm hiM
    have hmem : (V.aw (first / 64)).getMsbD (first % 64) = s.active.mem first :=
      hD.rep.act.2 first (by have := hD.rep.act.1; omega)
    sym =>
    kstep 1
    kstep 1
    case h_mem => tactic =>
      refine at_eq ha ?_
      kaddr
      first | exact hrsi2 | exact hrsi2.symm
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [Track4.words, pk_word]
    try intro _
    refine gen_status (q := refineSgProg) _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : sf2.zf = !s.active.mem first := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
      first
        | rw [dt_and_bitAt (Nat.mod_lt _ (by decide)), hmem]
        | rw [BitVec.and_comm, dt_and_bitAt (Nat.mod_lt _ (by decide)), hmem]
    refine pk_ckpt fun s3 hs3 => ?_
    have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = m.dmem ∧
        s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧
        s3.regs.r8 = m.regs.r8 ∧ s3.regs.rcx = m.regs.rcx ∧ s3.regs.rbp = m.regs.rbp ∧
        s3.regs.r13 = m.regs.r13 ∧ s3.regs.r14 = m.regs.r14 ∧ s3.regs.rsi = s2.regs.rsi ∧
        s3.regs.rdi.toBitVec = bitAt (first % 64) ∧ s3.status = sf2 := by
      subst hs3; exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, rfl, rfl, rfl⟩
    clear hs3
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := g1
    have hdm3 := hD.mv' g4 g3 g1 g2 g6 g5 g7 g8
    sym =>
    kstep 1
    tactic =>
    simp only [g14]
    cases hmf : s.active.mem first
    · simp only [hcnd2, hmf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact .done _ (Or.inr ⟨rfl, p, by simp, by simp [hmf], hdm3,
        by rw [g9]; simpa [bpI, pk_ofInt32_nat] using hX.rbp, by rw [g12]; exact hrsi2, g13,
        by rw [g10]; exact hX.r13, by rw [g11]; exact hX.r14⟩)
    · simp only [hcnd2, hmf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact .done _ (Or.inl ⟨rfl, by first | exact dt_replace_mem first s p hmf | trivial, hdm3,
        by rw [g11]; exact hX.r14⟩)

end
end Track4.Sp.Fn.RefineSg
