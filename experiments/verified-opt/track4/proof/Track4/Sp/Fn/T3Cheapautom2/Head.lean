import Track4.Sp.Fn.T3Cheapautom2.Blk

/-!
# `t3s_cheapautom2`: the splat (8..11), the block head (12..14) and the skip (27..30)

`setup_spec`: `edx = level + 1`, `xmm0` its four copies (`splatL`), `r10 = n − 8`.
`head_spec`: `cmpq %r10, %rax; jg` goes to `.Lc2_sing` (31) iff `n < i + 8`, else to 15.
`skip_spec`: `addq $8, %rax; cmpq %rcx, %rax; jae .Lc2_fin; jmp .Lc2_v`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track3.SpCheapautom2
open Track3.SpCheapautom (Hk b64)
open Track4 (CellsAt cellAddr)
open Track4.Sp Track4.Sp.Fn Track4.Sp.Fn.Cheap

/-- `jg` after `cmpq %r10, %rax` with `r10 = n − 8`, `rax = i`. -/
theorem head_cond (i n : Nat) (hi : i < 2 ^ 30) (hn : n < 2 ^ 30) :
    decide ((BitVec.ofNat 64 n - 8#64).toInt < (BitVec.ofNat 64 i).toInt) = decide (n < i + 8) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_decide]
  split <;> split <;> omega

variable [WellFormedLayout ca2Prog]
variable {t : MachineData} {ra : Int64}

set_option maxHeartbeats 1000000 in
theorem setup_spec (level n : Nat) (hlev : level < 2 ^ 31) (s : MachineData) (hf : Frame t s)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) (Q : MachineState → Prop)
    (K : Hk (∀ s', Frame t s' → s'.regs.rax = s.regs.rax → s'.regs.rcx = s.regs.rcx →
      s'.regs.rsi = s.regs.rsi → s'.regs.rdi = s.regs.rdi → s'.regs.r8 = s.regs.r8 →
      s'.regs.r9 = s.regs.r9 → s'.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64 →
      s'.zmms.zmm0.setWidth 128 = splatL level →
      Eventually (step1 ca2Prog.toExecutable) Q ⟨s', ca2Prog.toExecutable.addrOf 12⟩)) :
    Eventually (step1 ca2Prog.toExecutable) Q ⟨s, ca2Prog.toExecutable.addrOf 8⟩ := by
  obtain ⟨K⟩ := K
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym => kstep 4; tactic =>
  refine K _ ?_ rfl rfl rfl rfl rfl rfl ?_ ?_
  · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, hrcx,
      show BitVec.ofInt 64 (Int64.toInt (-8)) = -8#64 by decide, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    bv_omega
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, zt, rl128, rl128', Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 by decide, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    unfold splatL
    apply Track4.Sp.Fn.Distvals.splat_eq
    have h := congrArg BitVec.toNat hrsi
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega

theorem eight_add (x : Nat) : 8#64 + BitVec.ofNat 64 x = BitVec.ofNat 64 (x + 8) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- `cmpq %r10, %rax; jg .Lc2_sing` (13..14). -/
theorem head_spec (i n : Nat) (hi : i < 2 ^ 30) (hn : n < 2 ^ 30) (s : MachineData)
    (hf : Frame t s) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64) (Q : MachineState → Prop)
    (k1 : Hk (∀ s', Frame t s' → Keep s s' → n < i + 8 →
      Eventually (step1 ca2Prog.toExecutable) Q ⟨s', ca2Prog.toExecutable.addrOf 31⟩))
    (k2 : Hk (∀ s', Frame t s' → Keep s s' → i + 8 ≤ n →
      Eventually (step1 ca2Prog.toExecutable) Q ⟨s', ca2Prog.toExecutable.addrOf 15⟩)) :
    Eventually (step1 ca2Prog.toExecutable) Q ⟨s, ca2Prog.toExecutable.addrOf 12⟩ := by
  obtain ⟨k1⟩ := k1
  obtain ⟨k2⟩ := k2
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym => kstep 2; tactic =>
  rename_i v st
  have hv : v = s.regs.rax.toBitVec - s.regs.r10.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_u64]
  clear_value v st
  subst hv
  rw [cond_g64, hrax, hr10, head_cond i n hi hn]
  by_cases hc : n < i + 8
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine k1 _ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hc
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine k2 _ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by omega)
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]

/-- `addq $8, %rax; cmpq %rcx, %rax; jae .Lc2_fin; jmp .Lc2_v` (27..30). -/
theorem skip_spec (i n : Nat) (hi : i + 8 ≤ n) (hn : n < 2 ^ 30) (s : MachineData)
    (hf : Frame t s) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) (Q : MachineState → Prop)
    (k1 : Hk (∀ s', Frame t s' → s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 8) →
      s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 → n = i + 8 →
      Eventually (step1 ca2Prog.toExecutable) Q ⟨s', ca2Prog.toExecutable.addrOf 56⟩))
    (k2 : Hk (∀ s', Frame t s' → s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 8) →
      s'.regs.rcx = s.regs.rcx → s'.regs.rsi = s.regs.rsi → s'.regs.rdi = s.regs.rdi →
      s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 → s'.regs.r10 = s.regs.r10 →
      s'.zmms.zmm0 = s.zmms.zmm0 → i + 8 < n →
      Eventually (step1 ca2Prog.toExecutable) Q ⟨s', ca2Prog.toExecutable.addrOf 12⟩)) :
    Eventually (step1 ca2Prog.toExecutable) Q ⟨s, ca2Prog.toExecutable.addrOf 27⟩ := by
  obtain ⟨k1⟩ := k1
  obtain ⟨k2⟩ := k2
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (i + 8) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
      eight_add, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 by decide]
    rw [Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  rename_i v st
  have hst : st.cf = decide (i + 8 < n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrcx]
    exact b64 _ _ (by omega) (by omega)
  clear_value v st
  sym => kstep 1; tactic =>
  simp only [hst]
  by_cases hm : i + 8 < n
  · simp only [hm, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine k2 _ ?_ (by simp) rfl rfl rfl rfl rfl rfl rfl hm
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simp only [hm, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine k1 _ ?_ (by simp) rfl rfl (by omega)
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]

end Track3.SpCheapautom2
