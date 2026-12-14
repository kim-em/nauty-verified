import Track4.Sp.Fn.Search.Othernode.InternalA
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Newlevel

/-!
# `othernode0`: into the child loop (index 311 to 320, or 219)

* `oseg_i3` (311): `tv1 = eax` into the low half of the slot `v08` and into `r15d`; the `js` at
  `0x402730` goes to the return block `L402584` (219) when the cell is empty, else on to 315.
* `oseg_i4` (315 to 320): `r12d = level + 1`, the slot `tcThis := r14`, `r14 = r12` (`lab`);
  then the loop head `L4026f4`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv storeInt_val)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- A 32-bit `lea 1(%r), %e`. -/
theorem lea32p1 (r : BitVec 64) (a : Nat) (c : Int64) (hr : r.setWidth 32 = BitVec.ofNat 32 a)
    (hc : c.toInt = 1) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofNat 32 (a + 1) := by
  rw [hc, BitVec.setWidth_add _ _ (by decide), hr,
    show BitVec.setWidth 32 (BitVec.ofInt 64 1) = 1#32 by decide, BitVec.ofNat_add]

section B
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 311**: `tv1` into `v08`'s low half and `r15d`; `js` to 219 on an empty cell. -/
theorem oseg_i3 (E : Env) (b : OP → Int) (s : MachineData) (X : Mem 64 → Prop) (v : Int)
    (hv1 : -1 ≤ v) (hv2 : v < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 v)
    (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (if v < 0 then 219 else 315) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 v) ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧
      OBody E (setF b .v08 (lo4 v (b .v08))) X t.data)
      ⟨s, chunk019.toExecutable.addrOf 311⟩ := by
  obtain ⟨F8, h8⟩ := obody_load4 hm .v08 rfl
  have hax : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofInt 32 v := by
    rw [← hrax]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  have hti : (BitVec.ofInt 32 v).toInt = v := Track4.Sp.Search.Othernode.toInt32_ofInt (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hax, hti]
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : OBody E (setF b .v08 (lo4 v (b .v08))) X { s with dmem := dm1 } := by
    rw [← hA1]
    exact store_at (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
      (obody_store4 hm .v08 rfl v)
  sym =>
  kstep 2
  tactic =>
  rename_i x1 x2
  have hx1e : x1 = BitVec.ofInt 32 v := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self]
    rw [← hax]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_zero, UInt64.toNat]; omega
  have hx1 : x1.msb = decide (v < 0) := by
    rw [hx1e, BitVec.msb_eq_toInt, hti]
  clear_value x1
  simp only [hx1]
  by_cases hv : v < 0
  · simp only [hv, decide_true]
    sym =>
    kstep 1
    tactic =>
    simp only [↓reduceIte, ite_true]
    refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hm1⟩
    show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = _
    rw [hax]
  · simp only [hv, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ↓reduceIte, ite_false]
    refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hm1⟩
    show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = _
    rw [hax]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 315**: `lea 0x1(%rbx),%eax` (`eax = level + 1`), alone (kernel-depth pitfall). -/
theorem oseg_i4a (s : MachineData) (level : Nat)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 316 ∧
      ∃ v : UInt64, v.toBitVec.setWidth 32 = BitVec.ofNat 32 (level + 1) ∧
        t.data = { s with regs := { s.regs with rax := v } })
      ⟨s, chunk019.toExecutable.addrOf 315⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, _, ?_, rfl⟩
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.ofInt_toInt, show BitVec.ofInt 64 (0 : Int) = 0#64 from by decide, BitVec.add_zero]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  exact lea32p1 _ level _ hrbx (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 316 to 320**: `tcThis := r14`, `r14 = r12`, `r12d = eax`. -/
theorem oseg_i4 (E : Env) (b : OP → Int) (s : MachineData) (X : Mem 64 → Prop) (level : Nat)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level + 1))
    (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 320 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1)) ∧
      t.data.regs.r14 = s.regs.r12 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r15 = s.regs.r15 ∧
      OBody E (setF b .tcThis s.regs.r14.toBitVec.toInt) X t.data)
      ⟨s, chunk019.toExecutable.addrOf 316⟩ := by
  obtain ⟨F8, h8⟩ := obody_load hm .tcThis
  have hax : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 (level + 1) := by
    rw [← hrax]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : OBody E (setF b .tcThis s.regs.r14.toBitVec.toInt) X { s with dmem := dm1 } := by
    rw [← hA1]
    exact store_at (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
      (obody_store hm .tcThis _)
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hm1⟩
  show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = _
  rw [hax]

end B

end Track4.Sp.Search.Othernode
