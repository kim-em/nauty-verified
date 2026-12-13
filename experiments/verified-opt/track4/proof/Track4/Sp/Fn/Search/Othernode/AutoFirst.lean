import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB2
import Track4.Sp.Fn.Search.Othernode.Fmseg
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Classify

/-!
# `othernode0`: the `isautom` test of the `autoFirst` leaf (chunk-level)

nauty.c: `if (gca_first >= noncheaplevel || (*dispatch.isautom)(g, workperm, digraph, m, n))`
is an automorphism (to `L402943`, 468), else (`getcanon = 1`) on to the canonical-labelling test
`L4023be` (115) with `ecx = comp_canon`.

* `oseg_af460` (`L40291c`, 460 to 666 / 464): `ecx = m`; `jl L402c85` (666) if
  `gca_first < noncheaplevel`.
* `oseg_af667` (667 to `isautom`'s entry): `rsi = workperm`, `edx = digraph`, `rdi = g`,
  `call *dispatch` (`dIsautom`), return address `addrOf 671`.
* `oseg_af671` (671 to 468 / 682): `test %eax,%eax; je L402cc7` (682) if `isautom` failed;
  otherwise `maxlevel := level` if larger, `r8d = n`, `rdi = workperm`, `ecx = m`, to 468.
* `oseg_af682` (`L402cc7`, 682 to 115): `getcanon = 1`: the `je` to `L4025d0` (240) is not taken;
  `ecx = comp_canon`, `jmp L4023be` (115).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr owned_pull toBytes8_congr)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

namespace AutoFirst

theorem sw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem ofNat_sw (x : BitVec 32) :
    BitVec.ofNat 32 (({ toBitVec := BitVec.setWidth 64 x } : UInt64).toNat) = x := by
  show BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x
  rw [BitVec.ofNat_toNat, sw]

end AutoFirst

open AutoFirst

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40291c` (460 to 666 / 464): `eax = noncheaplevel`, `cmp gca_first`, `ecx = m`;
`jl L402c85` (666) if `gca_first < noncheaplevel`, else 464. -/
theorem oseg_af460 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop)
    (M nch gf : Nat) (hM : M < 2 ^ 31) (hnch : nch < 2 ^ 31) (hgf : gf < 2 ^ 31)
    (hbm : bs .m = M) (hbn : bs .noncheaplevel = nch) (hbg : bs .gcaFirst = gf)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if gf < nch then chunk019.toExecutable.addrOf 666
        else chunk019.toExecutable.addrOf 464) ∧
      t.data.dmem = s.dmem ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 460⟩ := by
  have h1 := nautyR.load hm .noncheaplevel
  have h2 := nautyR.load hm .gcaFirst
  have h3 := nautyR.load hm .m
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .noncheaplevel)
      (bs .noncheaplevel))) = BitVec.ofNat 32 nch := by
    rw [show nautyR.width .noncheaplevel = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaFirst)
      (bs .gcaFirst))) = BitVec.ofNat 32 gf := by
    rw [show nautyR.width .gcaFirst = 4 from rfl, hbg, Track4.Sp.IO.ofInt_cell4]
  have hv3 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m) (bs .m))) =
      BitVec.ofNat 32 M := by
    rw [show nautyR.width .m = 4 from rfl, hbm, Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a461]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a462]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hlt : (fl.sf != fl.of) = decide (gf < nch) := by
    simp (config := { zetaDelta := true }) only [hv2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofNat_sw]
    exact cmp_l32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a463]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv3]
  sym =>
  kstep 1
  tactic =>
  simp only [hlt]
  by_cases hq : gf < nch
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨rfl, rfl, by simp only [sw], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    exact .done _ ⟨by simp, rfl, by simp only [sw], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩

end C

end Track4.Sp.Search.Othernode
