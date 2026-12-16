import Track4.Fn.T3Refine.PwFirst
import Track4.Fn.T3Refine.NcCountT3
import Track4.Fn.T3Refine.B2Sum

/-!
# `t3_pw` (D16-PW2): `.Lpw_same`, a cell whose counts all equal `b` (41..55)

`bucket[b] = cell2 + 1 - cell1`, `longcode = MASH(longcode, b + cell1)` in `rdi`,
`count[cell1] = next`, `count[cell1+1] = cell2`, `prev = cell1`, `cell1 = next`, back to the walk
head (3).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine.Nc (RegK)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The memory state after `.Lpw_same`. -/
def pwSameS (S : St) (cell1 cell2 b : Nat) (nx : Int) : St :=
  { S with bucket := upd S.bucket b ((cell2 + 1 - cell1 : Nat) : Int),
           count := upd (upd S.count cell1 nx) (cell1 + 1) cell2 }

theorem pw_mash (lc c b : Nat) (hlc : lc < 2 ^ 62) (hc : c < 2 ^ 62) (hb : b < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 ((BitVec.ofNat 64 ((BitVec.ofNat 64 c).toNat +
      (BitVec.ofNat 64 b).toNat)).toNat + (BitVec.ofNat 64 lc ^^^ 27421#64).toNat)) &&& 32767#32) =
      BitVec.ofNat 64 (mash lc (b + c)) := by
  apply BitVec.eq_of_toNat_eq
  have hx : lc ^^^ 27421 < 2 ^ 62 := Nat.xor_lt_two_pow hlc (by decide)
  have h32 : (32767#32).toNat = 2 ^ 15 - 1 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_xor, h32,
    Nat.and_two_pow_sub_one_eq_mod, mash, Nat.reduceMod, Nat.mod_eq_of_lt (show lc < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  have : (32767 : Nat) = 2 ^ 15 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  generalize lc ^^^ 27421 = x at *
  omega

variable [WellFormedLayout pwProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lpw_same`** (41..55). -/
theorem pw_same (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 cell2 b lc : Nat) (nx : Int)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hfb : fr .bucket = P.pB.toInt) (hnlt : P.n < 1073741824) (hc12 : cell1 < cell2)
    (hc2 : cell2 < P.n) (hb : b ≤ P.n + 1) (hcb : S.count cell1 = b) (hnx : I32 nx)
    (hlc : lc < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lc) :
    Eventually (step1 pwProg.toExecutable) (fun st => st.pc = pA 3 ∧
      (st.data.dmem =⋆ Body P (pwSameS S cell1 cell2 b nx) fr) ∧
      st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (mash lc (b + cell1)) ∧
      st.data.regs.r8.toBitVec = BitVec.ofInt 64 nx ∧
      st.data.regs.r11.toBitVec = BitVec.ofNat 64 cell1 ∧
      RegK [.rax, .rcx, .rdx, .rdi, .r8, .r11] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, pA 41⟩ := by
  have hc1 : cell1 < P.n := by omega
  have hc1n : cell1 + 1 < P.n := by omega
  have hbI : I32 (S.count cell1) := by rw [hcb]; constructor <;> omega
  rw [pw_label 41 "L40bf8f" (by decide)]
  obtain ⟨F, hF⟩ := count_load hm hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx _ hbI]
  simp only [hcb, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .bucket) ?_
    tsimp; exact slot_eq hrsp .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hfb, BitVec.ofInt_toInt]
  sym =>
  kstep 2
  tactic =>
  try tsimp
  simp only [h9, h8, Nc.lea_d1 cell2 (by omega), t7_sub (cell2 + 1) cell1 (by omega) (by omega)]
  obtain ⟨Fb, hFb⟩ := bucket_load hm (show b < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [idx_addrK 4 b (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { S with bucket := upd S.bucket b ((cell2 + 1 - cell1 : Nat) : Int) } fr := by
    rw [← hdm]
    tsimp
    rw [idx_addrK 4 b (by omega), Nc.b2_lo32 (by omega)]
    exact bucket_store hm (show b < P.n + 2 by omega) _
  clear hdm
  sym =>
  kstep 4
  tactic =>
  rename_i x1 _ x2 _ x3 _ x4 _
  have hv : BitVec.setWidth 64 x4 = BitVec.ofNat 64 (mash lc (b + cell1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hdi, h8]
    exact pw_mash lc cell1 b (by omega) (by omega) (by omega)
  clear_value x1 x2 x3 x4
  rw [hv]
  obtain ⟨F1, hF1⟩ := count_load hm1 hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P { S with bucket := upd S.bucket b ((cell2 + 1 - cell1 : Nat) : Int), count := upd S.count cell1 nx } fr := by
    rw [← hdm]; tsimp
    rw [h14, h8, idx_addrK 4 cell1 (by omega), ← cellAddr, h10, nc_low32 _ hnx]
    exact count_store hm1 hc1 nx
  clear hdm
  obtain ⟨F2, hF2⟩ := count_load hm2 hc1n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h8, addr_4p4 _ cell1 (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ Body P (pwSameS S cell1 cell2 b nx) fr := by
    rw [← hdm]; tsimp
    rw [h14, h8, h9, ← addr_4p4 _ cell1 (by omega), nc_low32n (by omega)]
    exact count_store hm2 hc1n _
  clear hdm
  sym =>
  kstep 3
  tactic =>
  exact .done _ ⟨rfl, hm3, rfl, by tsimp; exact h10, by tsimp; exact h8, by regk, rfl, rfl⟩

end Track3.Refine
