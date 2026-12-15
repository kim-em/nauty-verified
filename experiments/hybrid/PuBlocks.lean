import PuStep
import PuArith

/-!
# Blocks of `nv_put_core`

Each lemma runs one straight-line block (up to its branch) and states the exact machine data it
ends in. Instruction numbers are positions in `puProgram` (labels count): `0` the entry label,
`17` `.Lnum` (load and range check), `21` the arithmetic, `34` `lea`, `35` `tzcnt`, `36` the
shift, `39` the store and the pointer steps, `44` the limit exit (`js`), `46` the loop test
(`jne`), `48` `.Ldone` (the result and the return).
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ## Flag and value facts -/

/-- `ja` after `cmpq $9999`: unsigned `a > 9999`. -/
theorem ja9999 (a : BitVec 64) :
    (!((a - 9999#64).unsigned != a.unsigned - (9999#64).unsigned) && !(a - 9999#64 == 0#64)) =
      decide (9999 < a.toNat) := by
  have := a.isLt
  have e0 : (a - 9999#64 == 0#64) = decide (a.toNat = 9999) := by
    by_cases h : a.toNat = 9999
    · have : a = 9999#64 := BitVec.eq_of_toNat_eq h
      subst this; rfl
    · have : a - 9999#64 ≠ 0#64 := by
        intro e; apply h
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_sub] at this; simp at this; omega
      simp [this, h]
  rw [e0]
  simp only [BitVec.unsigned, BitVec.toNat_sub, show (9999#64).toNat = 9999 from rfl]
  by_cases h : 9999 < a.toNat
  · have e1 : ((2 ^ 64 - 9999 + a.toNat) % 2 ^ 64 : Nat) = a.toNat - 9999 := by omega
    simp only [e1, h, decide_true, show ¬ a.toNat = 9999 by omega, decide_false]
    simp; omega
  · by_cases h' : a.toNat = 9999
    · simp [h']
    · have e1 : ((2 ^ 64 - 9999 + a.toNat) % 2 ^ 64 : Nat) = 2 ^ 64 - 9999 + a.toNat := by omega
      simp only [e1, h, h', decide_false]
      simp; omega

/-- `js` after `cmpq`: the sign of `(B + L) - (B + l)` is `L < l`, for small `L` and `l`. -/
theorem js_lt (B : BitVec 64) (L l : Nat) (hL : L < 2 ^ 62) (hl : l < 2 ^ 62) :
    ((B + BitVec.ofNat 64 L) - (B + BitVec.ofNat 64 l)).msb = decide (L < l) := by
  rw [show (B + BitVec.ofNat 64 L) - (B + BitVec.ofNat 64 l) = BitVec.ofNat 64 L - BitVec.ofNat 64 l by
    bv_omega]
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
  by_cases h : L < l
  · simp only [h, decide_true]; apply decide_eq_true; omega
  · simp only [h, decide_false]; apply decide_eq_false; omega

/-- `jne` after `cmpq`: `(A + a) - (A + b) = 0` iff `a = b`. -/
theorem jne_eq (A : BitVec 64) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((A + BitVec.ofNat 64 a) - (A + BitVec.ofNat 64 b) == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : (A + BitVec.ofNat 64 a) - (A + BitVec.ofNat 64 b) ≠ 0#64 := by
      intro e; apply h
      have e' : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by bv_omega
      have := congrArg BitVec.toNat e'
      rwa [toNat_ofNat_lt _ ha, toNat_ofNat_lt _ hb] at this
    simp [this, h]

/-- The shift count of `shrq %cl` after `andl $56`. -/
theorem cnt8 (z : Nat) (hz : z ≤ 3) : (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * z))).toNat &&& 63 = 8 * z := by
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- `shrl $3` of `8 z`. -/
theorem shr3 (z : Nat) (hz : z ≤ 3) :
    BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 (8 * z))).ushiftRight 3) = BitVec.ofNat 64 z := by
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem ushr0 (x : BitVec 64) : x.ushiftRight 0 = x := by
  rw [BitVec.ushiftRight_eq]; exact BitVec.ushiftRight_zero ..

/-- A register restored from its parking place in an `xmm` register. -/
theorem unpark (x : BitVec 64) : BitVec.setWidth 64 (BitVec.ofNat 128 (BitVec.toNat (vx x))) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [vx, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The result `(k << 32) | len` from the pointers. -/
theorem result_eq (P B : BitVec 64) (k len : Nat) (hk : k < 2 ^ 31) (hl : len < 2 ^ 32) :
    B + BitVec.ofNat 64 len - B + (P + BitVec.ofNat 64 (4 * k) - P).ushiftRight 2 <<< 32 =
      BitVec.ofNat 64 (k * 2 ^ 32 + len) := by
  rw [show B + BitVec.ofNat 64 len - B = BitVec.ofNat 64 len by bv_omega,
    show P + BitVec.ofNat 64 (4 * k) - P = BitVec.ofNat 64 (4 * k) by bv_omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega),
    toNat_ofNat_lt _ (by omega)]
  omega

/-- A sign-extended `int` in range. -/
theorem sext_int (v : Int) (h : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-- The range check of an `int` in range: unsigned `> 9999` is `¬ Small`. -/
theorem big_iff (v : Int) (h : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    (9999 < (BitVec.ofInt 64 v).toNat) ↔ ¬ NautyVerified.PutCore.Small v := by
  rw [BitVec.toNat_ofInt]
  unfold NautyVerified.PutCore.Small
  omega

theorem ofInt_small (v : Int) (h : NautyVerified.PutCore.Small v) :
    BitVec.ofInt 64 v = BitVec.ofNat 64 v.toNat := by
  unfold NautyVerified.PutCore.Small at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, toNat_ofNat_lt _ (by omega)]
  omega

variable [Kraken.WellFormedLayout pu]

/-! ## The blocks -/

/-- Instructions 1-16: park `rbx, r12, r13, r14` in `xmm0-3`; `end = &a[n]`, `start = p = &a[j]`,
    `limit = buf + NV_CAP - 24 - pos`, `r14 = buf`, the constants. -/
theorem blk_entry (s : MachineData) (A B : BitVec 64) (n j pos : Nat)
    (hrdi : s.regs.rdi.toBitVec = A) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos)
    (hr8 : s.regs.r8.toBitVec = B) :
    At 0 s (Post 17
      { s.regs with
          rbx := .ofBitVec 103#64, rdx := .ofBitVec 5243#64,
          rsi := .ofBitVec (A + BitVec.ofNat 64 (4 * n)), rdi := .ofBitVec (A + BitVec.ofNat 64 (4 * j)),
          r9 := .ofBitVec (A + BitVec.ofNat 64 (4 * j)), r10 := .ofBitVec (B + (32744#64 - BitVec.ofNat 64 pos)),
          r11 := .ofBitVec 18446744073702998017#64, r12 := .ofBitVec 18446744073709549057#64,
          r13 := .ofBitVec 43758137392#64, r14 := .ofBitVec B }
      { s.zmms with
          zmm0 := vx s.regs.rbx.toBitVec, zmm1 := vx s.regs.r12.toBitVec,
          zmm2 := vx s.regs.r13.toBitVec, zmm3 := vx s.regs.r14.toBitVec }
      s.dmem s.df) := by
  unfold At
  sym =>
    kstep 16
    tactic =>
      knorm [hrdi, hrsi, hrdx, hrcx, hr8]
      kfin

/-- Instructions 18-20 (`.Lnum`): `x = a[j + k]` sign-extended; `x > 9999` (unsigned)? -/
theorem blk_load (s : MachineData) (PA : BitVec 64) (v : BitVec 32) (hr9 : s.regs.r9.toBitVec = PA)
    (hld : Mem.loadInt s.dmem PA 4 = some (v.toNat : Int)) :
    At 17 s (Post (if 9999 < (v.signExtend 64).toNat then 48 else 21)
      { s.regs with rax := .ofBitVec (v.signExtend 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr9]
      rw [ja9999]
      by_cases h : 9999 < (v.signExtend 64).toNat
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 21-33: `hi`, `m`, `t`, `d` (`PuArith`). -/
theorem blk_arith (s : MachineData) (x : Nat) (hx : x ≤ 9999)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x) (hrdx : s.regs.rdx.toBitVec = 5243#64)
    (hr11 : s.regs.r11.toBitVec = 18446744073702998017#64) (hrbx : s.regs.rbx.toBitVec = 103#64)
    (hr12 : s.regs.r12.toBitVec = 18446744073709549057#64) :
    At 21 s (Post 34
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (dN x)),
          rcx := .ofBitVec (BitVec.ofNat 64 (tN x) * 18446744073709549057#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 5
            tactic =>
              simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
              intro f5 f6
              sym =>
                kstep 3
                tactic =>
                  simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
                  intro f7 f8
                  sym =>
                    kstep 1
                    tactic =>
                      knorm [hrax, hrdx, hr11, hrbx, hr12]
                      simp only [hi_eq x hx, m_eq x hx, t_eq x hx, d_eq x hx]
                      kfin

theorem imm24 : BitVec.ofInt 64 (Int64.toInt 16777216) = 16777216#64 := by decide

/-- Instruction 34: `rcx = d + 2^24`. -/
theorem blk_lea (s : MachineData) (D : BitVec 64) (hrax : s.regs.rax.toBitVec = D) :
    At 34 s (Post 35 { s.regs with rcx := .ofBitVec (D + 16777216#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrax, imm24]
      kfin'

/-- Instruction 35: `tzcnt`. It leaves OF, SF, PF and AF undefined; nothing reads them. -/
theorem blk_tz (s : MachineData) :
    At 35 s (Post 36 { s.regs with rcx := .ofBitVec s.regs.rcx.toBitVec.ctz } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp only [Kraken.Effects.All]
      knorm []
      kfin

/-- Instructions 36-38: `z8 = rcx & 56`, `v = (d + "0000\n") >> z8`. -/
theorem blk_shift (s : MachineData) (T D C : BitVec 64) (z : Nat) (hz : z ≤ 3)
    (hrcx : s.regs.rcx.toBitVec = T) (hT : BitVec.setWidth 64 (BitVec.setWidth 32 T &&& 56#32) = BitVec.ofNat 64 (8 * z))
    (hrax : s.regs.rax.toBitVec = D) (hr13 : s.regs.r13.toBitVec = C) :
    At 36 s (Post 39
      { s.regs with rax := .ofBitVec ((C + D).ushiftRight (8 * z)), rcx := .ofBitVec (BitVec.ofNat 64 (8 * z)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrcx, hrax, hr13, hT, cnt8 z hz]
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) with rfl | rfl | rfl | rfl
      · simp (config := { decide := true }) only [↓reduceIte, Kraken.Effects.All, Nat.mul_zero, ushr0]
        kfin
      all_goals
        simp (config := { decide := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
        intro f1 f2
        kfin

/-- Instruction 39: the 8-byte store of `v` at `dst`. -/
theorem blk_st (s : MachineData) (Dst V : BitVec 64)
    (hr8 : s.regs.r8.toBitVec = Dst) (hrax : s.regs.rax.toBitVec = V)
    (hm : (Mem.loadInt s.dmem s.regs.r8.toBitVec 8).isSome) :
    At 39 s (Post 40 s.regs s.zmms (Mem.storeInt s.dmem Dst 8 V.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp only [Kraken.Effects.All_require_write_access]
      knorm [hr8, hrax]
      kfin

/-- Instructions 40-43: `dst += 5 - z`, `p += 4`. -/
theorem blk_adv (s : MachineData) (Dst PA : BitVec 64) (z : Nat) (hz : z ≤ 3)
    (hr8 : s.regs.r8.toBitVec = Dst) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * z))
    (hr9 : s.regs.r9.toBitVec = PA) :
    At 40 s (Post 44
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 z), r8 := .ofBitVec (5#64 + (Dst - BitVec.ofNat 64 z)),
          r9 := .ofBitVec (4#64 + PA) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 3
        tactic =>
          knorm [hr8, hrcx, hr9, shr3 z hz]
          kfin

/-- Instructions 44-45: `limit - dst < 0` (`js`)? -/
theorem blk_lim (s : MachineData) (B : BitVec 64) (L l : Nat) (hL : L < 2 ^ 62) (hl : l < 2 ^ 62)
    (hr10 : s.regs.r10.toBitVec = B + BitVec.ofNat 64 L) (hr8 : s.regs.r8.toBitVec = B + BitVec.ofNat 64 l) :
    At 44 s (Post (if L < l then 48 else 46) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr10, hr8]
          rw [js_lt B L l hL hl]
          by_cases h : L < l
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin'
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin'

/-- Instructions 46-47: `p != end` (`jne`)? -/
theorem blk_more (s : MachineData) (A : BitVec 64) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hr9 : s.regs.r9.toBitVec = A + BitVec.ofNat 64 a) (hrsi : s.regs.rsi.toBitVec = A + BitVec.ofNat 64 b) :
    At 46 s (Post (if a = b then 48 else 17) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr9, hrsi]
      rw [jne_eq A a b ha hb]
      by_cases h : a = b
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 49-59 (`.Ldone`): `rax = (k << 32) | len`, restore `rbx, r12, r13, r14`, return. -/
theorem blk_ret (s : MachineData) (P B : BitVec 64) (k len : Nat) (hk : k < 2 ^ 31) (hl : len < 2 ^ 32)
    (b0 b1 b2 b3 : BitVec 64) (ra : _root_.Int64)
    (hrdi : s.regs.rdi.toBitVec = P) (hr9 : s.regs.r9.toBitVec = P + BitVec.ofNat 64 (4 * k))
    (hr14 : s.regs.r14.toBitVec = B) (hr8 : s.regs.r8.toBitVec = B + BitVec.ofNat 64 len)
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1) (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 48 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 (k * 2 ^ 32 + len)), r8 := .ofBitVec (BitVec.ofNat 64 len),
        rbx := .ofBitVec b0, r12 := .ofBitVec b1, r13 := .ofBitVec b2, r14 := .ofBitVec b3,
        rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 7
            tactic =>
              knorm [hrdi, hr9, hr14, hr8, hz0, hz1, hz2, hz3, unpark, result_eq P B k len hk hl]
              refine done_ret rfl ?_
              simp only [Reg64s.mk.injEq, true_and, and_true]
              all_goals (and_intros <;> first | rfl | (apply uint64_ext; simp only [UInt64.toBitVec_ofBitVec]; bv_omega))

end NautyVerified.Hybrid.PuAsm
