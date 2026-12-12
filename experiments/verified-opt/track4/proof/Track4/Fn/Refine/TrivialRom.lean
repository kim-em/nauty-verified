import Track4.Fn.Refine.TrivialScan

/-!
# The trivial pass: the three `bit[]` loads from `.rodata`

`bit[j]` is read from read-only memory (`use_load_rom`): in the swap loop's adjacency test
(`and bit(,%r9,8), %rax; je`), and in the two `ADDELEMENT`s of the split's bookkeeping.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)

theorem tr_bit_addr {j : Nat} (hj : j < 64) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 bitTbl j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  bv_omega

section Rom
variable [WellFormedLayout refineProg]
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `and bit(,%r9,8), %rax; je L408588`: the adjacency test of the swap loop. -/
theorem tr_rom538 (t : MachineData) {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent bitTbl 512 s.dmem) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hK0 : s.regs.rax.toBitVec.getMsbD j = false → ∀ fl : StatusFlags,
      Eventually (step1 refineProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rax := ⟨s.regs.rax.toBitVec &&& bitAt j⟩ }, status := fl },
          refineProg.toExecutable.addrOf 546⟩)
    (hK1 : s.regs.rax.toBitVec.getMsbD j = true → ∀ fl : StatusFlags,
      Eventually (step1 refineProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rax := ⟨s.regs.rax.toBitVec &&& bitAt j⟩ }, status := fl },
          refineProg.toExecutable.addrOf 540⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 538⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    tsimp
    rw [hr9, tr_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    tsimp
    rw [hr9, tr_bit_addr hj, hrom]
    exact hbit j hj
  kstep 0
  tactic =>
  rename_i va _
  have hva : va = s.regs.rax.toBitVec &&& bitAt j := by
    simp (config := { zetaDelta := true }) only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value va; subst hva
  simp only [Iso.and_bitAt hj]
  sym => kstep 1; tactic =>
  cases hb : s.regs.rax.toBitVec.getMsbD j
  · simp only [Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK0 hb _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK1 hb _

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdi,8), %rdi`: `bit[cell1 % 64]`, in the split's bookkeeping. -/
theorem tr_rom577 (t : MachineData) {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent bitTbl 512 s.dmem) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdi := ⟨bitAt j⟩ } }, refineProg.toExecutable.addrOf 578⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 577⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    tsimp
    rw [hrdi, tr_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    tsimp
    rw [hrdi, tr_bit_addr hj, hrom]
    exact hbit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitsU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdx,8), %rdx`: `bit[c1 % 64]`, in the split's bookkeeping. -/
theorem tr_rom605 (t : MachineData) {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent bitTbl 512 s.dmem) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := ⟨bitAt j⟩ } }, refineProg.toExecutable.addrOf 606⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 605⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    tsimp
    rw [hrdx, tr_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    tsimp
    rw [hrdx, tr_bit_addr hj, hrom]
    exact hbit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitsU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

end Track4.Fn.RefineP
