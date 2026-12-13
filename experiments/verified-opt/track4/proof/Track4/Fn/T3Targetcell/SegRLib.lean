import Track4.Fn.T3Targetcell.Segs

/-!
# Helpers for the rows loop of `t3_targetcell` (KB)

Value lemmas for `kstep`'s leftovers (copies of the iteration-1 helpers of `T3Refine`, which
this tier may not import), under the prefix `rb_`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (ofInt_ofBytes_toBytes toInt_sx32 toInt_ofInt32 cond_z64)

/-- `movl %r32, mem` of a 64-bit register holding an `int`. -/
theorem rb_low32 (x : Int) (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    (BitVec.setWidth 32 (BitVec.ofInt 64 x)).toInt = x := by
  have e : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  rw [e, toInt_ofInt32 h1 h2]

/-- `movslq` of an `int` cell. -/
theorem rb_sx (x : Int) (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) = BitVec.ofInt 64 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sx32 h1 h2, BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

/-- `movslq` of a nonnegative `int` cell, as a natural. -/
theorem rb_sxN (x : Int) (h1 : 0 ≤ x) (h2 : x < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) =
      BitVec.ofNat 64 x.toNat := by
  rw [rb_sx x (by omega) h2, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg h1]

/-- A 64-bit register's `ofInt` from an 8-byte cell. -/
theorem rb_ofInt8 (x : Int) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x)) = BitVec.ofInt 64 x :=
  ofInt_ofBytes_toBytes 64 8 rfl x

theorem rb_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem rb_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]

theorem rb_succ (x : Nat) : BitVec.ofNat 64 x + 1 = BitVec.ofNat 64 (x + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]

theorem At.kbCongr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hd : d'.df = d.df) (ho : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) : At t P s fr d' :=
  ⟨hr ▸ h.rsp, hd ▸ h.df, ho ▸ h.rom, hm ▸ h.mem, h.fix⟩

theorem MapR.kbCongr {P : TP} {v2 : Nat} {d d' : MachineData} (h : MapR P v2 d)
    (h1 : d'.regs.rbx = d.regs.rbx) (h2 : d'.regs.r15 = d.regs.r15) : MapR P v2 d' :=
  ⟨h1 ▸ h.rbx, h2 ▸ h.r15⟩

theorem rb_ushr6 (h : Nat) (hh : h < 2 ^ 64) :
    (BitVec.ofNat 64 h).ushiftRight 6 = BitVec.ofNat 64 (h / 64) := by
  show (BitVec.ofNat 64 h) >>> 6 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem rb_bit (h : Nat) : (9223372036854775808#64).ushiftRight (h % 64) = bit h := rfl

/-- `disp(base, idx, k)` with `disp = k`: the next cell. -/
theorem rb_addr4 (p : BitVec 64) (j : Nat) :
    cellAddr 4 p (j + 1) = p + BitVec.ofNat 64 (4 * j) + BitVec.ofInt 64 (Int64.toInt 4) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, rb_add,
    cellAddr, Nat.mul_succ]

end Track3.Targetcell
