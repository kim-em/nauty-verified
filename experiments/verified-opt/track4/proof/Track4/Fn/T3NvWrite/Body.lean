import Track4.Fn.T3NvWrite.Digits
import Track4.Fn.T3NvWrite.Prog

/-!
# `t3_nv_write`: the body (any layout of `nwProg`)

Directive indices of `nwProg` (`chunk064`, 36 directives): 0..4 the entry tests (`w_entry`),
5..11 the leading zero count `zc x` (`w_cnt`), 12..15 the early `outlen` store (`w_len`), 16..29 the
ASCII word `WB x` (`w_dig`), 30..33 the shift, the 8-byte store and `ret` (`w_st`), 34 `.Lw_old`,
35 `jmp 0x40b700` (`t3_nvw`; `w_old`, target `addrOf 36 + 3728`). `w_body`: from the entry, `Done`
(returned, `outlen` and `outbuf` updated) or `Old` (at `t3_nvw` with the entry state up to `r8` and
the flags), the latter only off the fast path: `¬(0 ≤ x ∧ x ≤ 9999 ∧ L ≤ 65528)` (from `w_entry`).
-/

namespace Track3.NvWrite
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.IO
open Track4.Fn (lsd ovw cell_store nvw_swap nvw_rot3)
open Track4.Fn (ofNat_toNat_u64 ofNat_toNat_bv ofInt_zero64 ofInt_disp_zero)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

theorem bv_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

theorem bv_ushr (a k : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ushiftRight k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ha]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem bv_shl (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (2 ^ k * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]
theorem bv_and (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ hb)]

/-- A continuation hypothesis, kept opaque to `kstep`. -/
structure Hid (p : Prop) : Prop where
  out : p

/-- What every path keeps of the entry state `s` up to the old routine's entry. -/
structure Fx (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  rdi : s'.regs.rdi = s.regs.rdi
  df : s'.df = s.df
  dmem : s'.dmem = s.dmem
  rom : s'.rom = s.rom
  saved : SavedRegs s s'

/-- What the fast path keeps of the entry state `s`. -/
structure Fr (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  rdi : s'.regs.rdi = s.regs.rdi
  r8 : s'.regs.r8 = s.regs.r8
  df : s'.df = s.df
  rom : s'.rom = s.rom
  saved : SavedRegs s s'

theorem bv_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem bv_ofNat_toNat (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  simp [Nat.mod_eq_of_lt h]

/-- `simp` with the let-bound values unfolded and the `ofNat` arithmetic of the body. -/
macro "nws" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, bv_mul, bv_add, Nat.reducePow, Nat.reduceMul, Bool.false_eq_true, ↓reduceIte,
    reduceIte, Nat.reduceBEq, Nat.reduceLT, $ts,*])

theorem at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- The output buffer after the 8-byte word `a` at `L`. -/
def buf2 (buf : List UInt8) (L a : Nat) : List UInt8 :=
  ovw buf L (Int.toBytes 8 (BitVec.ofNat 64 a).toInt)

theorem ja_cond (a k : BitVec 64) :
    (!((a - k).unsigned != a.unsigned - k.unsigned) && !(a - k == BitVec.zero 64)) = decide (k.toNat < a.toNat) := by
  rw [Track4.Fn.cf_sub64, Track4.Fn.zf_sub64]
  by_cases h1 : a.toNat < k.toNat
  · simp [h1]; omega
  · by_cases h2 : a.toNat = k.toNat
    · simp [h2]
    · simp [h1, h2]; omega

/-- The digit count and the ASCII word of `0 ≤ x ≤ 9999`. -/
abbrev nd (x : Int) : Nat := (lsd x.natAbs).length

abbrev aw (x : Int) : Nat := WB x.natAbs / 2 ^ (8 * zc x.natAbs)

/-- Returned with the new `outlen` and buffer. -/
def Done (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop)
    (st : MachineState) : Prop :=
  0 ≤ x ∧ x ≤ 9999 ∧ L ≤ 65528 ∧ st.pc = ra ∧
    st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
    st.data.rom = s.rom ∧
    (st.data.dmem =⋆ cell 8 outlenA ((L + nd x + 1 : Nat) : Int) ⋆
      (Eq ((buf2 buf L (aw x)).At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) ∧
    SameKeys s.dmem st.data.dmem

/-- At the old routine's entry `tgt`, with the entry state up to scratch registers. -/
def Old (s : MachineData) (tgt : Int64) (st : MachineState) : Prop := st.pc = tgt ∧ Fx s st.data

theorem zc_eq (x : Nat) :
    0 + (0 + (0 + (decide (x < 1000)).toNat) + (decide (x < 100)).toNat) + (decide (x < 10)).toNat = zc x := by
  unfold zc
  by_cases h1 : x < 1000 <;> by_cases h2 : x < 100 <;> by_cases h3 : x < 10 <;> simp [h1, h2, h3] <;> omega

section
variable {k1 k2 k3 : Int64} [WellFormedLayout (nwProgK k1 k2 k3)]

set_option maxHeartbeats 4000000 in
theorem w_entry (s : MachineData) (x : Int) (L : Nat) (hL : L ≤ 65536) (F : Mem 64 → Prop)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ F) (Q : MachineState → Prop)
    (Kf : Hid <| ∀ s', Fx s s' → s'.regs.r8.toBitVec = BitVec.ofNat 64 L → L ≤ 65528 → 0 ≤ x → x ≤ 9999 →
      Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s', (nwProgK k1 k2 k3).toExecutable.addrOf 5⟩)
    (Ko : Hid <| ∀ s', Fx s s' → ¬(0 ≤ x ∧ x ≤ 9999 ∧ L ≤ 65528) →
      Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s', (nwProgK k1 k2 k3).toExecutable.addrOf 34⟩) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  nws [hrdi, ja_cond, show (9999#64).toNat = 9999 from rfl]
  have ht : (BitVec.ofInt 64 x).toNat = (x % ((2 ^ 64 : Nat) : Int)).toNat := BitVec.toNat_ofInt x
  by_cases hxr : 0 ≤ x ∧ x ≤ 9999
  · nws [show decide (9999 < (BitVec.ofInt 64 x).toNat) = false by simp; omega]
    sym => kstep 2; tactic =>
    nws [ofInt_cell8, ja_cond, bv_ofNat_toNat L (by omega), show (65528#64).toNat = 65528 from rfl]
    by_cases hle : L ≤ 65528
    · nws [show decide (65528 < L) = false by simp; omega]
      exact Kf.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl hle hxr.1 hxr.2
    · nws [show decide (65528 < L) = true by simp; omega]
      exact Ko.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ (fun h => hle h.2.2)
  · nws [show decide (9999 < (BitVec.ofInt 64 x).toNat) = true by simp; omega]
    exact Ko.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ (fun h => hxr ⟨h.1, h.2.1⟩)

set_option maxHeartbeats 4000000 in
theorem w_old (s : MachineData) (Q : MachineState → Prop)
    (K : Q ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 36 + 3728⟩) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 34⟩ := by
  sym =>
  kstep 0
  kstep 1
  tactic =>
  exact .done _ K

set_option maxHeartbeats 4000000 in
theorem w_cnt (s : MachineData) (x : Nat) (hx : x ≤ 9999) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 x)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Fr s s' → s'.dmem = s.dmem → s'.regs.rax.toBitVec = BitVec.ofNat 64 (zc x) →
      Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s', (nwProgK k1 k2 k3).toExecutable.addrOf 12⟩) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 5⟩ := by
  have hx64 : x < 2 ^ 64 := by omega
  sym =>
  kstep 1
  tactic =>
  nws [BitVec.xor_self, BitVec.setWidth_zero]
  sym => kstep 1; tactic =>
  nws [hrdi, Track4.Fn.cf_sub64, bv_ofNat_toNat x hx64]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hrdi, Track4.Fn.cf_sub64, bv_ofNat_toNat x hx64]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hrdi, Track4.Fn.cf_sub64, bv_ofNat_toNat x hx64]
  sym => kstep 1; tactic =>
  nws []
  exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl (by rw [← zc_eq x])

set_option maxHeartbeats 4000000 in
theorem w_len (s : MachineData) (L z : Nat) (hz : z ≤ 3) (hL : L ≤ 65528) (F : Mem 64 → Prop)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 L) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 z)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ F) (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Fr s s' → s'.regs.rax = s.regs.rax →
      (s'.dmem =⋆ cell 8 outlenA ((L + (5 - z) : Nat) : Int) ⋆ F) → SameKeys s.dmem s'.dmem →
      Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s', (nwProgK k1 k2 k3).toExecutable.addrOf 16⟩) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 12⟩ := by
  sym =>
  kstep 1
  tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hrax]
  sym => kstep 1; tactic =>
  have hd : 5#64 - BitVec.ofNat 64 z = BitVec.ofNat 64 (5 - z) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  nws [hr8, hd, bv_ofNat_toNat L (by omega), bv_ofNat_toNat (5 - z) (by omega)]
  obtain ⟨hs3, hk3⟩ := cell_store 8 hm (L + (5 - z))
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    rw [show (0#64 + BitVec.ofInt 64 (Int64.toInt 4325696)) = outlenA from by decide]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [show (0#64 + BitVec.ofInt 64 (Int64.toInt 4325696)) = outlenA from by decide]
  exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl hs3 hk3


set_option maxHeartbeats 4000000 in
theorem w_dig (s : MachineData) (x : Nat) (hx : x ≤ 9999) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 x)
    (hk1 : k1 = -6553599) (hk2 : k2 = 983055) (hk3 : k3 = -2559) (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Fr s s' → s'.regs.rax = s.regs.rax → s'.dmem = s.dmem →
      s'.regs.rsi.toBitVec = BitVec.ofNat 64 (WB x) →
      Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s', (nwProgK k1 k2 k3).toExecutable.addrOf 30⟩) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 16⟩ := by
  have hx64 : x < 2 ^ 64 := by omega
  obtain ⟨e1a, e1b⟩ := c_hi x hx
  simp only [Nat.reducePow] at e1a e1b
  sym =>
  kstep 1
  tactic =>
  nws [hrdi, bv_ofNat_toNat x hx64]
  sym => kstep 1; tactic =>
  nws [hrdi]
  sym => kstep 1; tactic =>
  nws [bv_shl]
  have h19 : (BitVec.ofNat 64 (x * 5243)).ushiftRight 19 = BitVec.ofNat 64 (x / 100) := by
    rw [bv_ushr _ _ (by omega)]; congr 1; omega
  sym => kstep 1; tactic =>
  nws [h19]
  sym => kstep 1; tactic =>
  nws []
  have hM : BitVec.ofNat 64 ((BitVec.ofNat 64 (x / 100) * k1.toBitVec).toNat + (BitVec.ofNat 64 (65536 * x)).toNat) =
      BitVec.ofNat 64 (65536 * (x % 100) + x / 100) := by
    have hK : k1.toBitVec.toNat = 18446744073702998017 := by subst hk1; rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, hK, Nat.mod_eq_of_lt (show x / 100 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 65536 * x < 2 ^ 64 by omega)]
    rw [Nat.mod_add_mod, Nat.add_comm (x / 100 * 18446744073702998017), c_m x hx,
      Nat.mod_eq_of_lt (show 65536 * (x % 100) + x / 100 < 2 ^ 64 by omega)]
  sym => kstep 1; tactic =>
  nws [hM]
  have bM : 65536 * (x % 100) + x / 100 < 2 ^ 64 := by omega
  sym => kstep 1; tactic =>
  nws [bv_ofNat_toNat _ bM]
  have bM3 : (65536 * (x % 100) + x / 100) * 103 < 2 ^ 64 := by omega
  sym => kstep 1; tactic =>
  nws [bv_ushr _ _ bM3]
  have hT : BitVec.ofNat 64 ((65536 * (x % 100) + x / 100) * 103 / 1024) &&& k2.toBitVec =
      BitVec.ofNat 64 (65536 * (x % 100 / 10) + x / 100 / 10) := by
    have hK : k2.toBitVec = BitVec.ofNat 64 983055 := by subst hk2; rfl
    rw [hK, bv_and _ _ (by omega) (by decide), c_t x hx]
  sym => kstep 1; tactic =>
  nws [hT]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  have hW : BitVec.ofNat 64 ((BitVec.ofNat 64 (65536 * (x % 100 / 10) + x / 100 / 10) * k3.toBitVec).toNat +
      (BitVec.ofNat 64 (43758137392 + (BitVec.ofNat 64 (256 * (65536 * (x % 100) + x / 100))).toNat)).toNat) =
      BitVec.ofNat 64 (WB x) := by
    have hK : k3.toBitVec.toNat = 18446744073709549057 := by subst hk3; rfl
    have hWl := WB_lt x
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, hK,
      Nat.mod_eq_of_lt (show 65536 * (x % 100 / 10) + x / 100 / 10 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 256 * (65536 * (x % 100) + x / 100) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 43758137392 + 256 * (65536 * (x % 100) + x / 100) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show WB x < 2 ^ 64 by omega)]
    rw [Nat.mod_add_mod, ← c_w x hx]
    congr 1
    omega
  exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl hW

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem w_shr (s : MachineData) (z a : Nat) (hz : z ≤ 3) (ha : a < 2 ^ 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 z) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 a)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Fr s s' → s'.dmem = s.dmem → s'.regs.rsi.toBitVec = BitVec.ofNat 64 (a / 2 ^ (8 * z)) →
      Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s', (nwProgK k1 k2 k3).toExecutable.addrOf 32⟩) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable) Q ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 30⟩ := by
  sym =>
  kstep 1
  tactic =>
  have hzi : (BitVec.ofNat 64 z).toInt = (z : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [bv_ofNat_toNat z (by omega), show 2 * z < 2 ^ 64 by omega, ↓reduceIte]
  have hlea : BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 z).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (8 * z) := by
    rw [ofInt_zero64, ofInt_disp_zero, BitVec.zero_add, BitVec.add_zero, hzi,
      show (z : Int) * ((8 : Nat) : Int) = ((8 * z : Nat) : Int) by omega, BitVec.ofInt_natCast]
  nws [ofNat_toNat_u64, hrax, hlea]
  have hcnt : (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * z))).toNat &&& 63 = 8 * z := by
    rw [BitVec.toNat_setWidth, bv_ofNat_toNat _ (by omega), show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  sym => kstep 1; tactic =>
  nws [hrsi, hcnt]
  by_cases hz0 : z = 0
  · subst hz0
    nws []
    exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl (by simp)
  · have h1 : (8 * z == 0) = false := by simp; omega
    have h2 : (8 * z == 1) = false := by simp; omega
    have h3 : 8 * z < 64 := by omega
    nws [h1, h2, h3]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl (bv_ushr _ _ ha)

set_option maxHeartbeats 4000000 in
theorem w_out (s : MachineData) (L w n : Nat) (hL : L ≤ 65528)
    (buf : List UInt8) (hb : buf.length = 65536) (ra : Int64) (G : Mem 64 → Prop)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 L)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 w)
    (hm : s.dmem =⋆ cell 8 outlenA n ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        SavedRegs s st.data ∧ st.data.df = s.df ∧ st.data.rom = s.rom ∧
        (st.data.dmem =⋆ cell 8 outlenA n ⋆
          (Eq ((buf2 buf L w).At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) ∧
        SameKeys s.dmem st.data.dmem)
      ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 32⟩ := by
  have h1 := nvw_swap hm
  have hF := bytes_focus h1 L 8 (by omega) (by omega)
  have hA : s.regs.r8.toBitVec + BitVec.ofInt 64 (Int64.toInt 4325728) = outbufA + BitVec.ofNat 64 L := by
    rw [hr8, show BitVec.ofInt 64 (Int64.toInt 4325728) = 4325728#64 from by decide]; bv_omega
  have hA8 : (Int.toBytes 8 (BitVec.ofNat 64 w).toInt).length = 8 := Int.toBytes_length _ _
  have hs1 := bytes_store h1 L (Int.toBytes 8 (BitVec.ofNat 64 w).toInt) (by omega) (by omega)
  have hk1 := bytes_sameKeys h1 L (Int.toBytes 8 (BitVec.ofNat 64 w).toInt) (by omega) (by omega)
  rw [hA8] at hs1
  change s.dmem.storeBytes _ _ =⋆ Eq ((ovw buf L (Int.toBytes 8 (BitVec.ofNat 64 w).toInt)).At outbufA) ⋆ _ at hs1
  generalize hM1 : s.dmem.storeBytes (outbufA + BitVec.ofNat 64 L) (Int.toBytes 8 (BitVec.ofNat 64 w).toInt) = m1
    at hs1 hk1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr
    exact hA.symm
  case h_len => tactic => simp; omega
  kstep 0
  tactic =>
  kaddr
  rw [hA, hrsi]
  have hS : Mem.storeInt s.dmem (outbufA + BitVec.ofNat 64 L) 8 (BitVec.ofNat 64 w).toInt = m1 := hM1
  rw [hS]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact nvw_rot3 hs1
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, hk1⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact nvw_swap hs1

theorem saved_trans {a b c : MachineData} (h1 : SavedRegs a b) (h2 : SavedRegs b c) : SavedRegs a c := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
  exact ⟨g1.trans f1, g2.trans f2, g3.trans f3, g4.trans f4, g5.trans f5, g6.trans f6⟩

theorem zc_le (x : Nat) : zc x ≤ 3 := by
  unfold zc; split <;> split <;> split <;> omega

set_option maxHeartbeats 4000000 in
theorem w_body (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop)
    (hL : L ≤ 65536) (hb : buf.length = 65536) (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x)
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G)))
    (hk1 : k1 = -6553599) (hk2 : k2 = 983055) (hk3 : k3 = -2559) :
    Eventually (step1 (nwProgK k1 k2 k3).toExecutable)
      (fun st => Done s x L buf ra G st ∨
        (¬(0 ≤ x ∧ x ≤ 9999 ∧ L ≤ 65528) ∧ Old s ((nwProgK k1 k2 k3).toExecutable.addrOf 36 + 3728) st))
      ⟨s, (nwProgK k1 k2 k3).toExecutable.addrOf 0⟩ := by
  refine w_entry s x L hL _ hrdi hx1 hx2 hm _ ⟨fun s1 hf1 hr8 hle hx0 hx9 => ?_⟩
    ⟨fun s1 hf1 hno => w_old _ _ (Or.inr ⟨hno, rfl, hf1⟩)⟩
  have hx' : x.natAbs ≤ 9999 := by omega
  have hrdi1 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 x.natAbs := by
    rw [hf1.rdi, hrdi, Track4.Fn.ofInt_natAbs_pos x hx0]
  refine w_cnt s1 x.natAbs hx' hrdi1 _ ⟨fun s2 hf2 hd2 hrax2 => ?_⟩
  have hz3 := zc_le x.natAbs
  have hr82 : s2.regs.r8.toBitVec = BitVec.ofNat 64 L := by rw [hf2.r8]; exact hr8
  have hm2 : s2.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G)) := by
    rw [hd2, hf1.dmem]; exact hm
  refine w_len s2 L (zc x.natAbs) hz3 hle _ hr82 hrax2 hm2 _ ⟨fun s3 hf3 hrax3 hm3 hk3' => ?_⟩
  have hrdi3 : s3.regs.rdi.toBitVec = BitVec.ofNat 64 x.natAbs := by rw [hf3.rdi, hf2.rdi]; exact hrdi1
  refine w_dig s3 x.natAbs hx' hrdi3 hk1 hk2 hk3 _ ⟨fun s4 hf4 hrax4 hd4 hrsi4 => ?_⟩
  have hrax4' : s4.regs.rax.toBitVec = BitVec.ofNat 64 (zc x.natAbs) := by rw [hrax4, hrax3]; exact hrax2
  refine w_shr s4 (zc x.natAbs) (WB x.natAbs) hz3 (by have := WB_lt x.natAbs; omega) hrax4' hrsi4 _
    ⟨fun s5 hf5 hd5 hrsi5 => ?_⟩
  have hr85 : s5.regs.r8.toBitVec = BitVec.ofNat 64 L := by rw [hf5.r8, hf4.r8, hf3.r8]; exact hr82
  have hrsp5 : s5.regs.rsp = s.regs.rsp := by rw [hf5.rsp, hf4.rsp, hf3.rsp, hf2.rsp, hf1.rsp]
  have hm5 : s5.dmem =⋆ cell 8 outlenA ((L + (5 - zc x.natAbs) : Nat) : Int) ⋆
      (Eq (buf.At outbufA) ⋆ (RetCell ra s5.regs.rsp.toBitVec ⋆ G)) := by
    rw [hd5, hd4, hrsp5]; exact hm3
  refine _root_.eventually_weaken _ _ _ _ (fun st h => Or.inl ?_) (w_out s5 L _ _ hle buf hb ra G hr85 hrsi5 hm5)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h
  have hlen := len_zc x.natAbs hx'
  rw [show L + (5 - zc x.natAbs) = L + (lsd x.natAbs).length + 1 by omega, hrsp5] at p6
  refine ⟨hx0, hx9, hle, p1, by rw [p2, hrsp5],
    saved_trans hf1.saved (saved_trans hf2.saved (saved_trans hf3.saved (saved_trans hf4.saved
      (saved_trans hf5.saved p3)))),
    by rw [p4, hf5.df, hf4.df, hf3.df, hf2.df, hf1.df],
    by rw [p5, hf5.rom, hf4.rom, hf3.rom, hf2.rom, hf1.rom], p6, ?_⟩
  rw [hd5, hd4] at p7
  rw [← hf1.dmem, ← hd2]
  exact sameKeys_trans hk3' p7

end
end Track3.NvWrite
