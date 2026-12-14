import Track4.Sp.Fn.Search.Othernode.LeafAutoD
import Track4.Sp.Fn.Search.Othernode.Rip4

/-!
# `othernode0`: the entries of the scatter loops (chunk-level)

* `oseg_a740` (740 to `L402df0`, 748): `r8d = n`, `rdi = workperm`, `r9 = canonlab`, `rsi = n`,
  `rax = 0`; the `jle` past the loop is not taken (`n ≥ 1`).
* `oseg_a445` (445 to `L402908`, 452): `rdi = workperm`, `r9 = firstlab`, `rsi = n`, `rax = 0`
  (`r8d = numcells = n`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (fp_conv ofInt_ptr)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- `test %e,%e; jle` on `1 ≤ n < 2 ^ 31`: not taken. -/
theorem otest_pos {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 31) :
    ((BitVec.ofNat 32 n &&& BitVec.ofNat 32 n) == BitVec.zero 32) = false ∧
      (BitVec.ofNat 32 n &&& BitVec.ofNat 32 n).msb = false := by
  rw [BitVec.and_self]
  constructor
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.zero_eq, BitVec.toNat_zero] at this
    omega
  · simp only [BitVec.msb_eq_decide, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega

private theorem esw740 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 740 to the scatter loop `L402df0` (748). -/
theorem oseg_a740 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (n : Nat)
    (pW pC : BitVec 64) (hn1 : 1 ≤ n) (hn : n < 2 ^ 31)
    (hbn : bs .n = n) (hbw : bs .workperm = ptr pW) (hbc : bs .canonlab = ptr pC)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 748 ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rdi.toBitVec = pW ∧ t.data.regs.r9.toBitVec = pC ∧
      t.data.regs.rsi.toBitVec = BitVec.ofNat 64 n ∧ t.data.regs.rax.toBitVec = BitVec.ofNat 64 0 ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 740⟩ := by
  have h1 := nautyR.load hm .n
  have h2 := nautyR.load hm .workperm
  have h3 := nautyR.load hm .canonlab
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .n) (bs .n))) =
      BitVec.ofNat 32 n := by
    rw [show nautyR.width .n = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .workperm) (bs .workperm))) =
      pW := by
    rw [show nautyR.width .workperm = 8 from rfl, ofInt_bytes8, hbw, ofInt_ptr]
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canonlab) (bs .canonlab))) =
      pC := by
    rw [show nautyR.width .canonlab = 8 from rfl, ofInt_bytes8, hbc, ofInt_ptr]
  have ht := otest_pos hn1 hn
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a741]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a742]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv2]
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hx : x = BitVec.ofNat 32 n &&& BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, esw740]
  clear_value x; subst hx
  simp only [ht.1, ht.2]
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_eq_true, ite_false, Bool.or_false, bne_self_eq_false, Bool.false_or]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a745]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv3]
  sym =>
  kstep 3
  tactic =>
  rename_i _ vx _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, by simp only [esw740], rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, esw740, signExtend_ofNat32' hn]

end C

end Track4.Sp.Search.Othernode
