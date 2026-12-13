import Track4.Fn.Search.Othernode.Classify

/-!
# `othernode0`: the prune tail (`L4025e4`, index 248 on)

nauty.c's shared tail of the bad and the better leaf (HexGraphIso's `pruneReturn`).
* `oseg_p0` (248): `edx = noncheaplevel`; to `L40264b` (274) if `level == noncheaplevel`, else
  to the `fmptn` block (252).
* `osave`, `onewlevel`: the levels `pruneReturn` computes.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- `pruneReturn`'s `save`. -/
def osave {n : Nat} (st : Search n) : Int :=
  if Int.ofNat st.allsamelevel > st.eqlevCanon then Int.ofNat st.allsamelevel - 1 else st.eqlevCanon

/-- `pruneReturn`'s `newlevel`. -/
def onewlevel {n : Nat} (st : Search n) : Int :=
  if Int.ofNat st.noncheaplevel ≤ osave st then Int.ofNat st.noncheaplevel - 1 else osave st

theorem onewlevel_lt {n : Nat} (st : Search n) {level : Nat} (h : st.noncheaplevel ≤ level) :
    onewlevel st < level := by
  unfold onewlevel; simp only [Int.ofNat_eq_coe] at *; split <;> omega

theorem onewlevel_nonneg {n : Nat} (st : Search n) (h1 : 1 ≤ st.noncheaplevel)
    (h2 : 0 ≤ st.eqlevCanon) : 0 ≤ onewlevel st := by
  unfold onewlevel osave; simp only [Int.ofNat_eq_coe] at *; split <;> split <;> omega

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4025e4` (248): `edx = noncheaplevel`; to `L40264b` (274) if `level == noncheaplevel`,
else to 252. -/
theorem oseg_p0 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (hl : level < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if level = st.noncheaplevel then chunk019.toExecutable.addrOf 274
        else chunk019.toExecutable.addrOf 252) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.noncheaplevel ∧
      t.data.regs.rax = s.regs.rax ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 248⟩ := by
  have hsc := (NautyStatics.open hm).1.scalars
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .noncheaplevel
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .noncheaplevel)
      (bssOf S n st nsp (chainHead chain) fr1 .noncheaplevel))) = BitVec.ofNat 32 st.noncheaplevel := by
    rw [show nautyR.width .noncheaplevel = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr1 .noncheaplevel = ((st.noncheaplevel : Nat) : Int) from rfl,
      Track4.IO.ofInt_cell4]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a250]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv]
  sym =>
  kstep 1
  tactic =>
  rename_i d _
  have hz : (d == BitVec.zero 32) = decide (level = st.noncheaplevel) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hb32, nat32_val (show st.noncheaplevel < 2 ^ 32 by omega)]
    rw [hrbx, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    exact eq32n (by omega) (by omega)
  clear_value d
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hq : level = st.noncheaplevel
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

end C

end Track4.Search.Othernode
