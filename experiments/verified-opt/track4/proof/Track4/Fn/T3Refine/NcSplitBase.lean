import Track4.Fn.T3Refine.Segs

/-!
# K5's common helpers for the nontrivial cell tail (`.Ln_groups` .. `.Ln_subdone`)

`RegK` (registers kept but a list), `Wrap` (a continuation hidden from `kstep`), value lemmas.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The registers other than `l` are unchanged. -/
def RegK (l : List Reg64) (s s' : MachineData) : Prop :=
  ∀ r : Reg64, r ∉ l → s'.regs.get64 r = s.regs.get64 r

theorem RegK.trans {l : List Reg64} {a b c : MachineData} (h1 : RegK l a b) (h2 : RegK l b c) :
    RegK l a c := fun r hr => (h2 r hr).trans (h1 r hr)

theorem RegK.mono {l l' : List Reg64} {a b : MachineData} (h : RegK l a b)
    (hl : ∀ r ∈ l, r ∈ l') : RegK l' a b := fun r hr => h r fun h' => hr (hl r h')

theorem RegK.refl (l : List Reg64) (a : MachineData) : RegK l a a := fun _ _ => rfl

macro "regk" : tactic =>
  `(tactic| (intro r hr; cases r <;> first | rfl | (exfalso; exact hr (by simp))))

/-- A continuation hypothesis hidden from `kstep`. -/
structure Wrap (p : Prop) : Prop where
  out : p

theorem sx64_ofNat {x : Nat} (hx : x < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 hx, toInt_ofNat64 (by omega)]

theorem sub_beq64 {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    (BitVec.ofNat 64 x - BitVec.ofNat 64 y == BitVec.zero 64) = decide (x = y) := by
  rw [cond_z64]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro he; have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this; omega

theorem z32_nat {b : Nat} (h : b < 2147483648) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (b : Int))) &&&
        BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (b : Int))) == BitVec.zero 32) =
      decide (b = 0) := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, BitVec.and_self]
  by_cases hb : b = 0
  · subst hb; rfl
  · simp only [hb, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; have := congrArg BitVec.toNat he
    simp [BitVec.zero] at this
    omega

theorem zx32_nat {b : Nat} (h : b < 2147483648) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (b : Int)) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

theorem inc64 (i : Nat) (h : i + 1 < 2 ^ 64) :
    BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  omega

theorem toInt_ofInt64 {y : Int} (h1 : -2^63 ≤ y) (h2 : y < 2^63) : (BitVec.ofInt 64 y).toInt = y := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

theorem inc32 {x : Int} (h1 : -2147483648 ≤ x) (h2 : x + 1 < 2147483648) :
    (BitVec.ofInt 32 x + 1).toInt = x + 1 := by
  rw [BitVec.toInt_add, toInt_ofInt32 h1 (by omega), show (1 : BitVec 32).toInt = 1 from rfl,
    Int.bmod_def]
  split <;> omega

/-- A loaded 32-bit value stored back. -/
theorem v32_rt {w : Int} (h : I32 w) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32 w)).toNat).toNat).toInt
      = w := by
  have e : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32 w)).toNat).toNat
      = BitVec.ofInt 32 w := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    have := (BitVec.ofInt 32 w).isLt
    omega
  rw [e]; exact toInt_ofInt32 h.1 h.2

/-- `MASH` as the code computes it (`xorq; addq; andl`). -/
theorem mash_bv (lc j : Nat) (hlc : lc < 2 ^ 62) (hj : j < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j + (BitVec.ofInt 64 (lc : Int) ^^^ 27421#64))
      &&& 32767#32) = BitVec.ofNat 64 (mash lc j) := by
  apply BitVec.eq_of_toNat_eq
  have hx : lc ^^^ 27421 < 2 ^ 62 := Nat.xor_lt_two_pow hlc (by decide)
  have e1 : (BitVec.ofInt 64 (lc : Int) ^^^ 27421#64) = BitVec.ofNat 64 (lc ^^^ 27421) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast]
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show lc < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show lc ^^^ 27421 < 2 ^ 64 by omega)]
  rw [e1]
  have h32 : (32767#32).toNat = 2 ^ 15 - 1 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, h32,
    Nat.and_two_pow_sub_one_eq_mod, mash]
  have : (32767 : Nat) = 2 ^ 15 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem mash_lt (l i : Nat) : mash l i < 32768 := by
  simp only [mash]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- `leaq (%a,%c), %r` with `kstep`'s zero displacement. -/
theorem lea1 (a c : Nat) (hc : c < 2 ^ 63) :
    BitVec.ofNat 64 a + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (a + c) := by
  rw [toInt_ofNat64 hc, show Int64.toInt 0 = 0 from rfl, Track4.Fn.ofInt_zero64, BitVec.add_zero]
  show BitVec.ofNat 64 a + BitVec.ofInt 64 ((c : Int) * 1) = _
  rw [Int.mul_one, BitVec.ofInt_natCast, ← BitVec.ofNat_add]

theorem lea1' (x c : BitVec 64) : x + BitVec.ofInt 64 (c.toInt * ((1 : Nat) : Int)) = x + c := by
  show x + BitVec.ofInt 64 (c.toInt * 1) = _
  rw [Int.mul_one, BitVec.ofInt_toInt]

theorem ushr6 (h : Nat) (hh : h < 2 ^ 64) :
    (BitVec.ofNat 64 h).ushiftRight 6 = BitVec.ofNat 64 (h / 64) := by
  show (BitVec.ofNat 64 h) >>> 6 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- `A_ACT(%rsp)` is the stack argument `active`. -/
theorem act_slot (r : BitVec 64) :
    r - 184#64 + BitVec.ofInt 64 (Int64.toInt 192) = r + 8#64 := by
  rw [show Int64.toInt 192 = 192 from rfl]; bv_omega

/-- The low 4 bytes of an 8-byte cell, with a frame. -/
theorem low4 {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ Eq ((Int.toBytes 8 v).At a) ⋆ F) :
    m =⋆ Eq (((Int.toBytes 8 v).take 4).At a) ⋆
      ((Eq (((Int.toBytes 8 v).take 0).At a) ⋆
        Eq (((Int.toBytes 8 v).drop (0 + 4)).At (a + BitVec.ofNat 64 (0 + 4)))) ⋆ F) := by
  obtain ⟨m1, m2, hu, hd, hc, h2⟩ := h
  rw [Track4.eqAt_window _ a 0 4 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])] at hc
  rw [show a + BitVec.ofNat 64 0 = a by simp, List.drop_zero] at hc
  rw [← Std.ExtHashMap.sep_assoc]; exact ⟨m1, m2, hu, hd, hc, h2⟩

theorem low4_len (v : Int) : ((Int.toBytes 8 v).take 4).length = 4 := by
  simp [Int.toBytes_length]

theorem low4_val (v : Int) :
    BitVec.ofInt 32 (Int.ofBytes ((Int.toBytes 8 v).take 4)) = BitVec.ofInt 32 v := by
  rw [← BitVec.ofInt_ofBytes_take 32 4 rfl, ofBytes_toBytes]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, Int.take]
  rw [Int.emod_emod_of_dvd _ (by decide)]

/-- `-4(%p,%c,4)`: cell `c - 1`. -/
theorem addr_m4 (p : BitVec 64) (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt (-4)) = cellAddr 4 p (c - 1) := by
  rw [idx_addrK 4 c (by omega), show Int64.toInt (-4) = -4 from by decide]
  simp only [cellAddr]
  have e : BitVec.ofNat 64 (4 * c) = BitVec.ofNat 64 (4 * (c - 1)) + 4#64 := by
    rw [show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [e, BitVec.add_assoc, BitVec.add_assoc, show (4#64) + BitVec.ofInt 64 (-4) = 0#64 from by decide,
    BitVec.add_zero]

/-- A register kept by `RegK`. -/
theorem RegK.get {l : List Reg64} {a b : MachineData} (h : RegK l a b) (r : Reg64) (hr : r ∉ l) :
    b.regs.get64 r = a.regs.get64 r := h r hr

theorem RegK.r8 {l : List Reg64} {a b : MachineData} (h : RegK l a b) (hr : Reg64.r8 ∉ l) :
    b.regs.r8 = a.regs.r8 := by
  have := h .r8 hr; simp only [Reg64s.get64] at this; exact UInt64.toBitVec_inj.mp this

/-- A register value carried along `RegK`. -/
theorem RegK.v {l : List Reg64} {a b : MachineData} (h : RegK l a b) (r : Reg64) (hr : r ∉ l)
    {x : BitVec 64} (hx : a.regs.get64 r = x) : b.regs.get64 r = x := (h r hr).trans hx

end Track3.Refine.Nc
