import Track4.Sp.Fn.T3Cs.Defs
import Track4.Fn.KStep

/-!
# `t3s_cs`, part 3: the CELLSTART init's entry (19-24), head (25-28) and singleton exit (60-62)

`ce_entry` is gcc's 145-150 (`StartB.cs_entry`) at `csProg`'s 19-24 (the `work1` pointer at its
absolute address, gcc's `jg .L40acda` here a `jle` to the `n ≤ 0` exit, not taken as `0 < n`);
`edx = 0` and `edi = n` are zero-extending, so `rdx = 0`, `rdi = n` in full. `ce_top` (25-28):
`i + 4 ≤ n` to the x4 scan (29), else to the scalar one (52). `ce_es` (60-62): `jmp 0x40ad0b`.
-/

namespace Track4.Sp.Fn.T3Cs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Track4.IO (rip_addr bv_ne_zero)
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
variable [WellFormedLayout csProg]

set_option maxHeartbeats 4000000 in
/-- 19-24: `rsi = work1`, `r10d = edi = n`, `edx = 0`, `n > 0`: to the head (25). -/
theorem ce_entry (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData) (hF : Fixed t P)
    (hS : S145 t P lab ptn active numcells V q s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => m.pc = csProg.toExecutable.addrOf 25 ∧
        CB t P lab ptn active numcells V q (Array.replicate P.n P.n) 0 0 m.data)
      ⟨s, csProg.toExecutable.addrOf 19⟩ := by
  have hm := hS.at_.mem
  have hrsp := hS.at_.mach.rsp
  obtain ⟨Fw, hw⟩ := b_load hm .work1
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  rename_i vx vxa vt va
  have hn0 := hF.nm.n0
  have hn1 := hF.nm.nlt
  have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [vx, BitVec.xor_self]
  have hvt : vt = BitVec.ofNat 32 P.n := by
    simp (config := { zetaDelta := true }) only [vt, BitVec.and_self, ofNat_toNat_bv,
      BitVec.ofNat_toNat, Nat.shiftRight_zero, BitVec.setWidth_eq, hn32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  clear_value vx vt
  subst hvx hvt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = false := by
    rw [← hsf]
    have hz : (BitVec.ofNat 32 P.n == BitVec.zero 32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact absurd this (by show P.n ≠ 0; omega)
    simp only [hz, Track4.Sp.Fn.msb_ofNat32 (show P.n < 2 ^ 31 by omega)]
    rfl
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  refine .done _ ⟨rfl, ⟨⟨⟨⟨⟨hrsp, hS.at_.mach.df, hS.at_.mach.rom⟩, hS.at_.fr, hm⟩, hS.sv, hS.r11,
    hS.r14, hS.r15, ?_, ?_, hS.s08, hS.s24, hS.q, hS.r12⟩, ?_⟩, ?_, by omega, w1_zero _ _ _ _,
    ix_init _ _ _, by simp⟩⟩
  · exact ofInt_ofBytes_toBytes 64 8 rfl _
  · show BitVec.setWidth 32 (BitVec.setWidth 64 _) = _
    rw [hn32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt))) = _
    rw [hn32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rfl

set_option maxHeartbeats 4000000 in
/-- 25-28 (`.Lcs_top`): `i + 4 ≤ n` to the x4 scan (29), else to the scalar scan (52). -/
theorem ce_top (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hH : CB t P lab ptn active numcells V q starts i 0 s) (hi : i < P.n) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 29 ∧ i + 4 ≤ P.n ∧
          CB t P lab ptn active numcells V q starts i 0 m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 52 ∧
          CB t P lab ptn active numcells V q starts i 0 m.data))
      ⟨s, csProg.toExecutable.addrOf 25⟩ := by
  have hn1 := hF.nm.nlt
  have hrdx := hH.rdx
  have hrdi := hH.k.rdi
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (P.n < i + 4) := by
    rw [← hsf]
    cnorm [hrdx, hrdi]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  have hH' : ∀ s' : MachineData, s'.regs.rdx = s.regs.rdx → s'.regs.rdi = s.regs.rdi →
      s'.regs.r11 = s.regs.r11 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rsi = s.regs.rsi → s'.regs.r12 = s.regs.r12 → s'.regs.rsp = s.regs.rsp →
      s'.df = s.df → s'.dmem = s.dmem → s'.rom = s.rom →
      CB t P lab ptn active numcells V q starts i 0 s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    have hC := hH.k.c
    exact ⟨⟨⟨⟨⟨e8 ▸ hC.at_.mach.rsp, e9 ▸ hC.at_.mach.df, by
      exact ⟨e11 ▸ hC.at_.mach.rom.1, e10 ▸ hC.at_.mach.rom.2⟩⟩, hC.at_.fr, e10 ▸ hC.at_.mem⟩,
      hC.sv, e3 ▸ hC.r11, e4 ▸ hC.r14, e5 ▸ hC.r15, e6 ▸ hC.rsi, e2 ▸ hC.rdi, hC.s08, hC.s24,
      hC.q, e7 ▸ hC.r12⟩, e2 ▸ hrdi⟩, e1 ▸ hrdx, hH.le, hH.w1, hH.ix, hH.ssz⟩
  by_cases h4 : P.n < i + 4
  · simp only [hcnd, h4, decide_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hH' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  · simp only [hcnd, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, by omega, hH' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)

set_option maxHeartbeats 4000000 in
/-- 60-61 alone: `ecx = n - 1` (`rcx` is not constrained after it; the continuation takes any
value, so the kernel never sees the `lea` value in the final state). -/
theorem ce_61 {Q : MachineState → Prop} (s : MachineData)
    (hK : ∀ c : UInt64, Eventually (step1 csProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rcx := c } }, csProg.toExecutable.addrOf 62⟩) :
    Eventually (step1 csProg.toExecutable) Q ⟨s, csProg.toExecutable.addrOf 60⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact hK _

set_option maxHeartbeats 4000000 in
/-- 60-62 (`.Lcs_es`): `ecx = n - 1`, `jmp 0x40ad0b`. -/
theorem ce_es (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData)
    (hS : S175 t P lab ptn active numcells V q s) :
    Eventually (step1 csProg.toExecutable)
      (CsT t P lab ptn active numcells q fun j => csProg.toExecutable.addrOf j)
      ⟨s, csProg.toExecutable.addrOf 60⟩ := by
  refine ce_61 s fun c => ?_
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨Or.inl rfl, V, hS.c.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hS.w1⟩

end

end Track4.Sp.Fn.T3Cs
