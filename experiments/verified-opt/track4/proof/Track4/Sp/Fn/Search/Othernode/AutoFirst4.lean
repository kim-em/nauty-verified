import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB2
import Track4.Sp.Fn.Search.Othernode.Fmseg
import Track4.Sp.Fn.Search.Othernode.Classify

/-!
# `othernode0`: the entry of the `autoFirst` leaf (`L4028e0`, 442), chunk-level

* `oseg_a442` (442): `cmp %r8d,n; jne L402690` (292): to 445 if `numcells = n`, else 292.
* `oseg_a445` (445 to `L402908`, 452): `rdi = workperm`, `r9 = firstlab`, `rsi = n`, `rax = 0`.
* `c19a459_460`: the label `L40291c` (459) has size 0.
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
theorem otest_pos4 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 31) :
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

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a459_460 : chunk019.toExecutable.addrOf 459 = chunk019.toExecutable.addrOf 460 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4028e0` (442): `cmp %r8d,n; jne L402690` (292). -/
theorem oseg_a442 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (n nc : Nat)
    (hn : n < 2 ^ 31) (hnc : nc < 2 ^ 31) (hbn : bs .n = n)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 nc)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if nc = n then chunk019.toExecutable.addrOf 445
        else chunk019.toExecutable.addrOf 292) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem ∧ t.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 442⟩ := by
  have h1 := nautyR.load hm .n
  have hr8' : BitVec.ofNat 32 s.regs.r8.toNat = BitVec.ofNat 32 nc := by
    rw [← hr8]; apply BitVec.eq_of_toNat_eq; simp
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .n) (bs .n))) =
      BitVec.ofNat 32 n := by
    rw [show nautyR.width .n = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a444]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hz : fl.zf = decide (n = nc) := by
    simp (config := { zetaDelta := true }) only [hv1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8, hr8']
    exact eq32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hq : nc = n
  · simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    exact .done _ ⟨by simp, rfl, rfl, rfl⟩
  · have hq' : ¬ n = nc := fun h => hq h.symm
    simp only [hq', hq, decide_false, Bool.not_false, ite_true, ite_false]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 445 to the scatter loop `L402908` (452): `rdi = workperm`, `r9 = firstlab`, `rsi = n`,
`rax = 0` (`r8d = numcells = n`); the `jle` past the loop is not taken (`n ≥ 1`). -/
theorem oseg_a445 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (n : Nat)
    (pW pF : BitVec 64) (hn1 : 1 ≤ n) (hn : n < 2 ^ 31)
    (hbw : bs .workperm = ptr pW) (hbf : bs .firstlab = ptr pF)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 452 ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rdi.toBitVec = pW ∧ t.data.regs.r9.toBitVec = pF ∧
      t.data.regs.rsi.toBitVec = BitVec.ofNat 64 n ∧ t.data.regs.rax.toBitVec = BitVec.ofNat 64 0 ∧
      t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 445⟩ := by
  have h2 := nautyR.load hm .workperm
  have h3 := nautyR.load hm .firstlab
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .workperm) (bs .workperm))) =
      pW := by
    rw [show nautyR.width .workperm = 8 from rfl, ofInt_bytes8, hbw, ofInt_ptr]
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firstlab) (bs .firstlab))) =
      pF := by
    rw [show nautyR.width .firstlab = 8 from rfl, ofInt_bytes8, hbf, ofInt_ptr]
  have ht := otest_pos4 hn1 hn
  have hr8' : BitVec.ofNat 32 s.regs.r8.toNat = BitVec.ofNat 32 n := by
    rw [← hr8]; apply BitVec.eq_of_toNat_eq; simp
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a446]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a447]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv2, hv3]
  sym =>
  kstep 2
  kstep 1
  tactic =>
  rename_i x _
  have hx : x = BitVec.ofNat 32 n &&& BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8, hr8']
  clear_value x; subst hx
  simp only [ht.1, ht.2]
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_eq_true, ite_false, Bool.or_false, bne_self_eq_false, Bool.false_or]
  sym =>
  kstep 1
  tactic =>
  rename_i vx _ _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hr8, hr8', signExtend_ofNat32' hn]

end C

end Track4.Sp.Search.Othernode
