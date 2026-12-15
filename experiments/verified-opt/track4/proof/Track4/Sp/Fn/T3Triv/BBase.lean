import Track4.Sp.Fn.T3Triv.Segs

/-!
# TPMC half B: shared arithmetic helpers
-/

namespace Track4.Sp.Fn.T3Triv

theorem bb_mul4 (x : BitVec 64) :
    BitVec.ofInt 64 (x.toInt * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem bb_ofNat4 (c : Nat) :
    BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c).toNat) = BitVec.ofNat 64 (4 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- `lea (a, b, 4)` -/
theorem bb_lea4 (a b : BitVec 64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 b.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (4 * b.toNat) := by
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq,
    BitVec.ofInt_toInt, bb_mul4, show Int64.toInt 0 = 0 from rfl]
  simp

end Track4.Sp.Fn.T3Triv

namespace Track4.Sp.Fn.T3Triv

/-- `lea (a, b, 4)` on registers. -/
theorem bb_lea4u (a b : UInt64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 b.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a.toBitVec + BitVec.ofNat 64 (4 * b.toBitVec.toNat) :=
  bb_lea4 a.toBitVec b.toBitVec

end Track4.Sp.Fn.T3Triv

namespace Track4.Sp.Fn.T3Triv
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.RefineSg

/-- `cmp` of two `HITCELL` slot addresses. -/
theorem bb_z4 (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 60) (hy : y < 2 ^ 60) :
    (a + BitVec.ofNat 64 (4 * x) - (a + BitVec.ofNat 64 (4 * y)) == BitVec.zero 64) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · rw [decide_eq_false h]
    cases hb : (a + BitVec.ofNat 64 (4 * x) - (a + BitVec.ofNat 64 (4 * y)) == BitVec.zero 64)
    · rfl
    · exfalso
      have e := beq_iff_eq.mp hb
      apply h
      have e' : (a + BitVec.ofNat 64 (4 * x) - (a + BitVec.ofNat 64 (4 * y))).toNat = 0 := by
        rw [e]; rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at e'
      have := a.isLt
      omega

/-- `TPC` at a state with the same memory and fixed registers. -/
theorem TPC.mv {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {V : BV} {s s' : MachineData} (h : TPC t P st L w V s) (hmem : s'.dmem = s.dmem)
    (hrom : s'.rom = s.rom) (hdf : s'.df = s.df) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h15 : s'.regs.r15 = s.regs.r15) (h12 : s'.regs.r12 = s.regs.r12)
    (h11 : s'.regs.r11 = s.regs.r11) (h9 : s'.regs.r9 = s.regs.r9)
    (hsi : s'.regs.rsi = s.regs.rsi) (h13 : s'.regs.r13 = s.regs.r13)
    (h14 : s'.regs.r14 = s.regs.r14) (hbp : s'.regs.rbp = s.regs.rbp) : TPC t P st L w V s' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hmem]; exact h.at_.mach.rom.2⟩⟩, h.at_.fr,
      by rw [hmem]; exact h.at_.mem⟩, h.rep,
    ⟨by rw [h15]; exact h.regs.lab, by rw [h12]; exact h.regs.ptn, by rw [h11]; exact h.regs.level⟩,
    h.s40, by rw [h9]; exact h.r9, by rw [hsi]; exact h.rsi, by rw [h13]; exact h.r13,
    by rw [h14]; exact h.r14, by rw [hbp]; exact h.rbp, h.mk2, h.w4⟩

end Track4.Sp.Fn.T3Triv

namespace Track4.Sp.Fn.T3Triv

/-- `xorq $0x6b1d, %r10; addq %reg, %r10; andl $32767, %r10d` as `MASH`. -/
theorem bb_mash (lc c : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 c +
      BitVec.ofNat 64 (lc ^^^ 27421)).toNat &&& 32767#32) =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc c) := by
  apply BitVec.eq_of_toNat_eq
  unfold Hex.GraphIso.Nauty.mash
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (2 ^ 15 - 1 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end Track4.Sp.Fn.T3Triv
