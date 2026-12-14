import Track4.Sp.Fn.RefineSg.DistCTDefs
import Track4.Sp.Fn.Search.Spec
import Track4.Lib.IO

/-!
# `TailSeg`: the `bit[]` loads (1397, 1432, 1483, 1498)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open NautyVerified.Spec (SetRep bitAt)
open Track4.Sp.Search (sparse_sparseBit)

theorem dt_bit_addr {j : Nat} (hj : j < 64) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4266656) = cellAddr 8 sparseBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4266656 = 4266656 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [BitVec.zero_add, show BitVec.ofInt 64 (4266656 : Int) = 4266656#64 from rfl]
  bv_omega

/-- Normalise the values `kstep` leaves. -/
macro "dt_tsimp" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, ofInt_disp_zero,
  BitVec.add_zero, ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero])

section
variable [WellFormedLayout refineSgProg]

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rsi,8), %rsi` (1397). -/
theorem dt_rom1397 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rsi.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rsi := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 1398⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 1397⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%r9,8), %r9` (1432). -/
theorem dt_rom1432 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with r9 := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 1433⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 1432⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rax,8), %rdi` (1483). -/
theorem dt_rom1483 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rax.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdi := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 1484⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 1483⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdx,8), %rdx` (1498). -/
theorem dt_rom1498 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 1499⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 1498⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom
end
end Track4.Sp.Fn.RefineSg
