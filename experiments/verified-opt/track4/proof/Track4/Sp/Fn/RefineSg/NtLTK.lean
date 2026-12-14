import Track4.Sp.Fn.RefineSg.NtLTJ

/-!
# `NtTailSeg`, part K: the loop's exit (1104-1108)

`r14 = bigpos`, `r12 = level`, slot `0x08 = longcode`; no `bigpos`: to the join (674), else to
the replace (1109).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- **At 1109** (`bigpos = p`): the join's facts with `r14 = p`, slot `0x70 = first`. -/
structure K1109 (t : MachineData) (P : RP) (T : Array Nat) (i first : Nat) (s : RefineSt P.n)
    (p : Nat) (V : BV) (m : MachineData) : Prop where
  ne : NlE t P T i s V m
  r14 : m.regs.r14.toBitVec = BitVec.ofNat 64 p
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first

/-- `TC` with slot `0x24`, the code slot and `r12 = level` is the join's `NlE`. -/
theorem TC.nle {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat}
    {s : RefineSt P.n} {V : BV} {m : MachineData} (h : TC t P T i first last s V m)
    (h24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 s.queue.size)
    (hcode : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 s.longcode) (hlc : s.longcode < 2 ^ 31)
    (hlv : m.regs.r12.toBitVec = BitVec.ofNat 64 P.level) : NlE t P T i s V m :=
  ⟨⟨h.at_, h.rq.rep h24, h.hits, hcode, hlc, h.cells, h.s74, h.s18, h.s30, h.s40, h.lab, h.hitsp,
    hlv⟩, h.r11, h.s10⟩

theorem lt_sx_lo (x : BitVec 32) : (BitVec.signExtend 64 x).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have : j < 64 := by omega
  simp [this, hj]

theorem lt_bp_none (bp : Option Nat) (hbp : ∀ p, bp = some p → p < 2 ^ 31) :
    ((BitVec.ofInt 32 (ltBp bp) - 4294967295#32) == BitVec.zero 32) = decide (bp = none) := by
  rw [cond_z32]
  cases bp with
  | none => decide
  | some p =>
    have hp := hbp p rfl
    simp only [ltBp, pk_ofInt32_nat, reduceCtorEq, decide_false, decide_eq_false_iff_not]
    intro h
    have := congrArg BitVec.toNat h
    simp at this
    omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1104-1108**. -/
theorem lt_1104 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hX : FX t P T i first last s bp V m) (hbp : ∀ p, bp = some p → p < P.n)
    (hlc : s.longcode < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧ bp = none ∧
          NlE t P T i s V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1109 1555) ∧ ∃ p, bp = some p ∧
          K1109 t P T i first s p V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1104⟩ := by
  have hC := hX.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have h48 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s48))) = BitVec.ofInt 32 (ltBp bp) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hX.s48
  have h38 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s38))) = BitVec.ofNat 32 P.level := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hX.s38
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s48 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h48]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s38 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h38]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX1 : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX1
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX1
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (bp = none) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, lt_sx_lo]
    exact lt_bp_none bp (fun p hp => by have := hbp p hp; omega)
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.r12.toBitVec = BitVec.ofNat 64 P.level ∧
      s1.regs.r14.toBitVec = BitVec.signExtend 64 (BitVec.ofInt 32 (ltBp bp)) ∧ s1.status = sf := by
    subst hs1
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    show BitVec.setWidth 64 (BitVec.ofNat 32 P.level) = _
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e1
  rw [← e4] at hm1 hab1
  obtain ⟨V1, hV1, hm1'⟩ : ∃ V1, V1 = { V with fr := setF V.fr .s08 m.regs.r8.toBitVec.toInt } ∧
      Body P V1 s1.dmem := ⟨_, rfl, hm1⟩
  have hfr : ∀ g ∈ tcSlots, V1.fr g = V.fr g := by
    intro g hg; simp only [tcSlots, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hV1
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hC1 : TC t P T i first last s V1 s1 :=
    TC.mv hC (by subst hV1; rfl) hfr hm1' hab1 e3 e1 e2 e5 e6 e7 e8
  have hE1 : NlE t P T i s V1 s1 := hC1.nle
    (by subst hV1; lt_fs; exact hX.s24)
    (by subst hV1; lt_fs; rw [BitVec.ofInt_toInt]; exact hX.r8) hlc e10
  sym =>
  kstep 1
  tactic =>
  simp only [e12]
  cases bp with
  | none =>
    simp only [hcnd, decide_true, ↓reduceIte]
    exact .done _ ⟨V1, Or.inl ⟨rfl, by trivial, hE1⟩⟩
  | some p =>
    have hp := hbp p rfl
    simp only [hcnd, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨V1, Or.inr ⟨rfl, p, rfl, hE1,
      by rw [e11]; simp only [ltBp, pk_ofInt32_nat]; exact pk_sext (by omega),
      by subst hV1; lt_fs; exact hC.s70⟩⟩

end
end Track4.Sp.Fn.RefineSg
