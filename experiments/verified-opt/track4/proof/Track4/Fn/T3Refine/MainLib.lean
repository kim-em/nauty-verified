import Track4.Fn.T3Refine.StateLib
import Track4.Fn.T3Refine.Model

/-!
# Helpers for the main loop's head and the entry guard (Tier A)

* `low4`, `low4_val`: the 4-byte load (`movl`/`movslq disp(%rsp)`) of the low half of an 8-byte
  cell;
* `ushr6_ofNat`, `bit_eq`: the index and mask `ISELEMENT` computes.
-/

namespace Track3.Refine

open Kraken.X64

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

/-- The value of the low 4 bytes, as a 32-bit word. -/
theorem low4_val (v : Int) :
    BitVec.ofInt 32 (Int.ofBytes ((Int.toBytes 8 v).take 4)) = BitVec.ofInt 32 v := by
  rw [← BitVec.ofInt_ofBytes_take 32 4 rfl, ofBytes_toBytes]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, Int.take]
  rw [Int.emod_emod_of_dvd _ (by decide)]

theorem ushr6_ofNat (h : Nat) (hh : h < 2 ^ 64) :
    (BitVec.ofNat 64 h).ushiftRight 6 = BitVec.ofNat 64 (h / 64) := by
  show (BitVec.ofNat 64 h) >>> 6 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem bit_eq (h : Nat) : (9223372036854775808#64).ushiftRight (h % 64) = bit h := by
  rfl

theorem setWidth_ofInt64 (x : Int) : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem lea8' (a : BitVec 64) {q : Nat} (hq : q < 2 ^ 40) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 q).toInt * ((8 : Nat) : Int)) = Track4.cellAddr 8 a q := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((q : Int) * ((8 : Nat) : Int)) = ((8 * q : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, Track4.cellAddr]

theorem isElt_zf (a : Nat → BitVec 64) (c : Nat) :
    (a (c / 64) &&& bit c == BitVec.zero 64) = !isElt a c := by
  simp only [isElt, bne, Bool.not_not]; rfl

end Track3.Refine
