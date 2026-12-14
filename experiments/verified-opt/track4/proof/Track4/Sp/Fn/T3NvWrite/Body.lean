import Track4.Sp.Fn.T3NvWrite.Digits
import Track4.Sp.Fn.T3NvWrite.Prog

/-!
# `t3s_nv_write`: the body (any layout of `nwProg`)

Directive indices of `nwProg` (`chunk076`, 49 directives): 0..4 the entry tests (`w_entry`),
5..28 the digit word (`w_seg1`), 29..38 the leading zeros and the ASCII word (`w_seg2`), 39..46
the stores and `ret` (`w_seg3`), 47 `.Lw_old`, 48 `jmp 0x401410` (`w_old`, target
`addrOf 49 + -51408`). `w_body`: from the entry, `Done` (returned, `outlen` and `outbuf`
updated) or `Old` (at the old `nv_write` with the entry state up to `rax`, `r8` and the flags).
-/

namespace Track3.SpNvWrite
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.Sp.IO
open Track4.Sp.Fn (lsd ovw cell_store byte_focus store_byte10 nvw_swap nvw_rot3)
open Track4.Sp.Fn (ofNat_toNat_u64 ofNat_toNat_bv ofInt_zero64 ofInt_disp_zero)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

theorem ovw2_take (B A : List UInt8) (L n : Nat) (hn : n ≤ A.length) (hB : L + A.length ≤ B.length) :
    (ovw (ovw B L A) (L + n) [10]).take (L + n + 1) = B.take L ++ A.take n ++ [10] := by
  have hl : (ovw B L A).length = B.length := by simp [ovw]; omega
  have h1 : (ovw B L A).take (L + n) = B.take L ++ A.take n := by
    unfold ovw
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega),
      List.length_take, Nat.min_eq_left (by omega), show L + n - L = n by omega,
      List.take_append_of_le_length hn]
  have h2 : ovw (ovw B L A) (L + n) [10] = (ovw B L A).take (L + n) ++ ([10] ++
      (ovw B L A).drop (L + n + 1)) := by
    simp only [ovw, List.length_singleton, List.append_assoc]
  rw [h2, h1, List.take_append, List.take_of_length_le (by simp; omega)]
  simp only [List.length_append, List.length_take, Nat.min_eq_left (show L ≤ B.length by omega),
    Nat.min_eq_left hn, show L + n + 1 - (L + n) = 1 by omega, List.append_assoc]
  simp

theorem ovw2_length (B A : List UInt8) (L n : Nat) (hn : n ≤ A.length) (hB : L + A.length ≤ B.length)
    (hB2 : L + n + 1 ≤ B.length) :
    (ovw (ovw B L A) (L + n) [10]).length = B.length := by
  simp [ovw]; omega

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

theorem bv_sub (a b : Nat) (_ha : a < 2 ^ 64) (hb : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem bv_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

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
  dmem : s'.dmem = s.dmem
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

/-- The output buffer after the digit word at `L` and `'\n'` at `L + n`. -/
def buf2 (buf : List UInt8) (L n a : Nat) : List UInt8 :=
  ovw (ovw buf L (Int.toBytes 8 (BitVec.ofNat 64 a).toInt)) (L + n) [10]

theorem ja_cond (a k : BitVec 64) :
    (!((a - k).unsigned != a.unsigned - k.unsigned) && !(a - k == BitVec.zero 64)) = decide (k.toNat < a.toNat) := by
  rw [Track4.Sp.Fn.cf_sub64, Track4.Sp.Fn.zf_sub64]
  by_cases h1 : a.toNat < k.toNat
  · simp [h1]; omega
  · by_cases h2 : a.toNat = k.toNat
    · simp [h2]
    · simp [h1, h2]; omega

/-- The digit count and the ASCII word of `x ≥ 0`. -/
abbrev nd (x : Int) : Nat := (lsd x.natAbs).length

abbrev aw (x : Int) : Nat := W8 (fun j => 48 + D x.natAbs j) / 2 ^ (8 * (8 - nd x))

/-- Returned with the new `outlen` and buffer. -/
def Done (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop)
    (st : MachineState) : Prop :=
  0 ≤ x ∧ x < 10 ^ 8 ∧ L ≤ 65512 ∧ st.pc = ra ∧
    st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
    st.data.rom = s.rom ∧
    (st.data.dmem =⋆ cell 8 outlenA ((L + nd x + 1 : Nat) : Int) ⋆
      (Eq ((buf2 buf L (nd x) (aw x)).At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) ∧
    SameKeys s.dmem st.data.dmem

/-- At the old routine's entry `tgt`, with the entry state up to scratch registers. -/
def Old (s : MachineData) (tgt : Int64) (st : MachineState) : Prop := st.pc = tgt ∧ Fx s st.data

section
variable [WellFormedLayout nwProg]

set_option maxHeartbeats 4000000 in
theorem w_seg1 (s : MachineData) (x : Nat) (hx : x < 10 ^ 8) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 x)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Fr s s' → s'.regs.rsi.toBitVec = BitVec.ofNat 64 (W8 (D x)) →
      Eventually (step1 nwProg.toExecutable) Q ⟨s', nwProg.toExecutable.addrOf 29⟩) :
    Eventually (step1 nwProg.toExecutable) Q ⟨s, nwProg.toExecutable.addrOf 5⟩ := by
  have e1 := c_hi x hx
  have hx64 : x < 2 ^ 64 := by omega
  have hq : x / 10000 * 10000 ≤ x := Nat.div_mul_le_self x 10000
  have hq2 : x - x / 10000 * 10000 = x % 10000 := by omega
  simp only [Nat.reducePow] at e1 hx64
  obtain ⟨e1a, e1b⟩ := e1
  have e2 : 4294967296 * (x % 10000) ||| x / 10000 = 4294967296 * (x % 10000) + x / 10000 :=
    (Nat.two_pow_add_eq_or_of_lt (i := 32) (show x / 10000 < 2 ^ 32 by omega) (x % 10000)).symm
  have e3 := c_h x hx
  simp only [Nat.reducePow] at e3
  obtain ⟨e3a, e3b⟩ := e3
  have e4 : (4294967296 * (x % 10000 / 100) + x / 10000 / 100) * 100 ≤ 4294967296 * (x % 10000) + x / 10000 := by
    omega
  have e5 := c_m2 x hx
  simp only [Nat.reducePow] at e5
  have l0 : x / 10000 / 100 < 100 := by omega
  have l1 : x / 10000 % 100 < 100 := by omega
  have l2 : x % 10000 / 100 < 100 := by omega
  have l3 : x % 10000 % 100 < 100 := by omega
  have e6 := c_t _ _ _ _ l0 l1 l2 l3
  simp only [Nat.reducePow] at e6
  obtain ⟨e6a, e6b⟩ := e6
  have bW : W4 (x / 10000 / 100) (x / 10000 % 100) (x % 10000 / 100) (x % 10000 % 100) < 2 ^ 64 := by
    unfold W4; omega
  have bT : W4 (x / 10000 / 100 / 10) (x / 10000 % 100 / 10) (x % 10000 / 100 / 10) (x % 10000 % 100 / 10) <
      2 ^ 64 := by
    unfold W4; omega
  have e7 : W4 (x / 10000 / 100 / 10) (x / 10000 % 100 / 10) (x % 10000 / 100 / 10) (x % 10000 % 100 / 10) * 10 ≤
      W4 (x / 10000 / 100) (x / 10000 % 100) (x % 10000 / 100) (x % 10000 % 100) := by
    unfold W4; omega
  have e8 : 256 * (W4 (x / 10000 / 100) (x / 10000 % 100) (x % 10000 / 100) (x % 10000 % 100) -
      W4 (x / 10000 / 100 / 10) (x / 10000 % 100 / 10) (x % 10000 / 100 / 10) (x % 10000 % 100 / 10) * 10) <
      2 ^ 64 := by
    unfold W4; omega
  have e9 := c_dg _ _ _ _ l0 l1 l2 l3
  simp only [Nat.reducePow] at e9
  have e10 := c_D x hx
  have bm : 4294967296 * (x % 10000) + x / 10000 < 2 ^ 64 := by omega
  have bh : 4294967296 * (x % 10000 / 100) + x / 10000 / 100 < 2 ^ 64 := by omega
  sym =>
  kstep 2
  tactic =>
  nws [hrdi, bv_ofNat_toNat x hx64]
  sym => kstep 1; tactic =>
  nws [bv_ushr _ _ e1a, e1b]
  sym => kstep 3; tactic =>
  nws [hrdi, bv_ofNat_toNat (x / 10000) (by omega), bv_sub _ _ hx64 hq, hq2]
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws [bv_or _ _ (show 4294967296 * (x % 10000) < 2 ^ 64 by omega) (show x / 10000 < 2 ^ 64 by omega), e2]
  sym => kstep 1; tactic =>
  nws [bv_ofNat_toNat _ bm]
  sym => kstep 1; tactic =>
  nws [bv_ushr _ _ e3a]
  sym => kstep 2; tactic =>
  nws [bv_and _ _ (show (4294967296 * (x % 10000) + x / 10000) * 10486 / 1048576 < 2 ^ 64 by omega)
    (show 545460846719 < 2 ^ 64 by decide), e3b]
  sym => kstep 2; tactic =>
  nws [bv_ofNat_toNat _ bh, bv_sub _ _ (show 4294967296 * (x % 10000) + x / 10000 < 2 ^ 64 by omega) e4, bv_shl]
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws [bv_or _ _ (show 65536 * (4294967296 * (x % 10000) + x / 10000 -
    (4294967296 * (x % 10000 / 100) + x / 10000 / 100) * 100) < 2 ^ 64 by omega) bh, e5]
  sym => kstep 1; tactic =>
  nws [bv_ofNat_toNat _ bW]
  sym => kstep 1; tactic =>
  nws [bv_ushr _ _ e6a]
  sym => kstep 2; tactic =>
  nws [bv_and _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) e6a) (show 4222189076152335 < 2 ^ 64 by decide), e6b]
  sym => kstep 2; tactic =>
  nws [bv_ofNat_toNat _ bT, bv_sub _ _ bW e7]
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws [bv_or _ _ e8 bT, e9, e10]
  exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl

set_option maxHeartbeats 4000000 in
theorem w_seg2 (s : MachineData) (w k : Nat) (hw : w < 2 ^ 60) (hk64 : k < 64)
    (hY : w ||| 1152921504606846976 = w + 1152921504606846976)
    (hand : BitVec.ofNat 64 (w + 1152921504606846976) &&& -BitVec.ofNat 64 (w + 1152921504606846976) =
      1#64 <<< k)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 w)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Fr s s' →
      s'.regs.rsi.toBitVec = BitVec.ofNat 64 ((w + 3472328296227680304) / 2 ^ (8 * (k / 8))) →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * (k / 8)) →
      Eventually (step1 nwProg.toExecutable) Q ⟨s', nwProg.toExecutable.addrOf 39⟩) :
    Eventually (step1 nwProg.toExecutable) Q ⟨s, nwProg.toExecutable.addrOf 29⟩ := by
  have hlt : w + 3472328296227680304 < 2 ^ 64 := by omega
  sym =>
  kstep 2
  tactic =>
  nws [hrsi, bv_or w 1152921504606846976 (by omega) (by omega), hY]
  generalize BitVec.ofNat 64 (w + 1152921504606846976) = Y at hand ⊢
  generalize (BitVec.ofNat 64 w).getLsbD 60 = c
  sym => kstep 3; tactic =>
  nws [hand]
  sym => kstep 1; tactic =>
  nws [shl_ne k hk64]
  sym => kstep 1; tactic =>
  nws [bsr_pow' k hk64]
  generalize hm : k / 8 = m at K
  have hm8 : m < 8 := by omega
  sym => kstep 2; tactic =>
  nws [hrsi, bv_ofNat_toNat w (by omega)]
  have hA := bv_ushr (3472328296227680304 + w) (8 * m) (by omega)
  rw [Nat.add_comm 3472328296227680304 w] at hA ⊢
  generalize BitVec.ofNat 64 (w + 3472328296227680304) = A at hA ⊢
  sym => kstep 1; tactic =>
  rename_i cnt
  have hc : cnt = 8 * m := by
    simp (config := { zetaDelta := true }) [cnt]
    rw [Nat.mod_eq_of_lt (by omega), show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hc
  by_cases hm0 : m = 0
  · subst hm0
    nws []
    exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ (by simpa using hA) rfl
  · have h1 : (8 * m == 0) = false := by simp; omega
    have h2 : (8 * m == 1) = false := by simp; omega
    have h3 : 8 * m < 64 := by omega
    nws [h1, h2, h3]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ hA rfl

set_option maxHeartbeats 4000000 in
theorem w_seg3 (s : MachineData) (L z a : Nat) (hL : L ≤ 65512) (hz : z ≤ 7)
    (buf : List UInt8) (hb : buf.length = 65536) (ra : Int64) (G : Mem 64 → Prop)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 L)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 a)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * z))
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 nwProg.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        SavedRegs s st.data ∧ st.data.df = s.df ∧ st.data.rom = s.rom ∧
        (st.data.dmem =⋆ cell 8 outlenA ((L + (8 - z) + 1 : Nat) : Int) ⋆
          (Eq ((buf2 buf L (8 - z) a).At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) ∧
        SameKeys s.dmem st.data.dmem)
      ⟨s, nwProg.toExecutable.addrOf 39⟩ := by
  have h1 := nvw_swap hm
  have hF := bytes_focus h1 L 8 (by omega) (by omega)
  have hA : s.regs.r8.toBitVec + BitVec.ofInt 64 (Int64.toInt 4342144) = outbufA + BitVec.ofNat 64 L := by
    rw [hr8, show BitVec.ofInt 64 (Int64.toInt 4342144) = 4342144#64 from by decide]; bv_omega
  have hA8 : (Int.toBytes 8 (BitVec.ofNat 64 a).toInt).length = 8 := Int.toBytes_length _ _
  have hs1 := bytes_store h1 L (Int.toBytes 8 (BitVec.ofNat 64 a).toInt) (by omega) (by omega)
  have hk1 := bytes_sameKeys h1 L (Int.toBytes 8 (BitVec.ofNat 64 a).toInt) (by omega) (by omega)
  have hb1 : (ovw buf L (Int.toBytes 8 (BitVec.ofNat 64 a).toInt)).length = 65536 := by
    rw [Track4.Sp.Fn.ovw_length _ _ _ (by omega)]; exact hb
  rw [hA8] at hs1
  change s.dmem.storeBytes _ _ =⋆ Eq ((ovw buf L (Int.toBytes 8 (BitVec.ofNat 64 a).toInt)).At outbufA) ⋆ _ at hs1
  generalize hM1 : s.dmem.storeBytes (outbufA + BitVec.ofNat 64 L) (Int.toBytes 8 (BitVec.ofNat 64 a).toInt) = m1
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
  have hS : Mem.storeInt s.dmem (outbufA + BitVec.ofNat 64 L) 8 (BitVec.ofNat 64 a).toInt = m1 := hM1
  rw [hS]
  have hz8 : 8 * z / 2 ^ 3 = z := by omega
  sym => kstep 1; tactic =>
  nws [hrcx, bv_ushr (8 * z) 3 (by omega), hz8]
  have hlea : BitVec.ofNat 64 L + BitVec.ofInt 64 (Int64.toInt 8) - BitVec.ofNat 64 z =
      BitVec.ofNat 64 (L + (8 - z)) := by
    rw [show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  have hB : BitVec.ofNat 64 (L + (8 - z)) + BitVec.ofInt 64 (Int64.toInt 4342144) =
      outbufA + BitVec.ofNat 64 (L + (8 - z)) := by
    rw [show BitVec.ofInt 64 (Int64.toInt 4342144) = 4342144#64 from by decide]; bv_omega
  obtain ⟨G1, hG1⟩ := byte_focus hs1 (L + (8 - z)) (by omega) (by omega)
  have hs2 := bytes_store hs1 (L + (8 - z)) [10] (by simp; omega) (by omega)
  have hk2 := bytes_sameKeys hs1 (L + (8 - z)) [10] (by simp; omega) (by omega)
  sym => kstep 2; tactic =>
  nws [ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, hr8, hlea]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hG1 ?_
    kaddr
    exact hB.symm
  case h_len => exact rfl
  kstep 0
  tactic =>
  kaddr
  rw [hB, store_byte10 rfl]
  generalize hM2 : Mem.storeBytes m1 (outbufA + BitVec.ofNat 64 (L + (8 - z))) [10] = m2 at hs2 hk2
  have h3 := nvw_swap hs2
  obtain ⟨hs3, hk3⟩ := cell_store 8 h3 (L + (8 - z) + 1)
  sym => kstep 1; tactic =>
  nws [bv_add]
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    rw [show (0#64 + BitVec.ofInt 64 (Int64.toInt 4342112)) = outlenA from by decide]
    exact h3
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hadd : 1 + (L + (8 - z)) = L + (8 - z) + 1 := by omega
  nws [bv_ofNat_toNat (L + (8 - z)) (by omega), hadd]
  kaddr
  rw [show (0#64 + BitVec.ofInt 64 (Int64.toInt 4342112)) = outlenA from by decide]
  generalize hM3 : Mem.storeInt m2 outlenA 8 (BitVec.ofNat 64 (L + (8 - z) + 1)).toInt = m3 at hs3 hk3
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact nvw_rot3 hs3
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact hs3
  · exact sameKeys_trans hk1 (sameKeys_trans hk2 hk3)

set_option maxHeartbeats 4000000 in
theorem w_entry (s : MachineData) (x : Int) (L : Nat) (hL : L ≤ 65536) (F : Mem 64 → Prop)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ F) (Q : MachineState → Prop)
    (Kf : Hid <| ∀ s', Fx s s' → s'.regs.r8.toBitVec = BitVec.ofNat 64 L → L ≤ 65512 → 0 ≤ x → x < 10 ^ 8 →
      Eventually (step1 nwProg.toExecutable) Q ⟨s', nwProg.toExecutable.addrOf 5⟩)
    (Ko : Hid <| ∀ s', Fx s s' →
      Eventually (step1 nwProg.toExecutable) Q ⟨s', nwProg.toExecutable.addrOf 47⟩) :
    Eventually (step1 nwProg.toExecutable) Q ⟨s, nwProg.toExecutable.addrOf 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  nws [ofInt_cell8, ja_cond, bv_ofNat_toNat L (by omega), show (65512#64).toNat = 65512 from rfl]
  by_cases hle : L ≤ 65512
  · nws [show decide (65512 < L) = false by simp; omega]
    sym => kstep 2; tactic =>
    nws [hrdi, ja_cond, show (99999999#64).toNat = 99999999 from rfl]
    have ht : (BitVec.ofInt 64 x).toNat = (x % ((2 ^ 64 : Nat) : Int)).toNat := BitVec.toNat_ofInt x
    by_cases hxr : 0 ≤ x ∧ x < 10 ^ 8
    · nws [show decide (99999999 < (BitVec.ofInt 64 x).toNat) = false by simp; omega]
      exact Kf.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl hle hxr.1 hxr.2
    · nws [show decide (99999999 < (BitVec.ofInt 64 x).toNat) = true by simp; omega]
      exact Ko.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · nws [show decide (65512 < L) = true by simp; omega]
    exact Ko.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 4000000 in
theorem w_old (s : MachineData) (Q : MachineState → Prop)
    (K : Q ⟨s, nwProg.toExecutable.addrOf 49 + -51408⟩) :
    Eventually (step1 nwProg.toExecutable) Q ⟨s, nwProg.toExecutable.addrOf 47⟩ := by
  sym =>
  kstep 0
  kstep 1
  tactic =>
  exact .done _ K

set_option maxHeartbeats 4000000 in
theorem w_body (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop)
    (hL : L ≤ 65536) (hb : buf.length = 65536) (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x)
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 nwProg.toExecutable)
      (fun st => Done s x L buf ra G st ∨ Old s (nwProg.toExecutable.addrOf 49 + -51408) st)
      ⟨s, nwProg.toExecutable.addrOf 0⟩ := by
  refine w_entry s x L hL _ hrdi hx1 hx2 hm _ ⟨fun s1 hf1 hr8 hle hx0 hx8 => ?_⟩
    ⟨fun s1 hf1 => w_old _ _ (Or.inr ⟨rfl, hf1⟩)⟩
  have hxn : x = (x.natAbs : Int) := by omega
  have hx' : x.natAbs < 10 ^ 8 := by omega
  have hrdi1 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 x.natAbs := by
    rw [hf1.rdi, hrdi, Track4.Sp.Fn.ofInt_natAbs_pos x hx0]
  refine w_seg1 s1 x.natAbs hx' hrdi1 _ ⟨fun s2 hf2 hrsi2 => ?_⟩
  obtain ⟨k, hk64, hk8, hand⟩ := lowbit_fact x.natAbs hx'
  refine w_seg2 s2 (W8 (D x.natAbs)) k (W8_lt60 _ (fun j _ => D_lt _ j)) hk64 (W8_or60 _) hand hrsi2 _
    ⟨fun s3 hf3 hrsi3 hrcx3 => ?_⟩
  obtain ⟨hn1, hn8⟩ := lsd_len_le x.natAbs hx'
  rw [hk8, W8_add] at hrsi3
  rw [hk8] at hrcx3
  have hr8' : s3.regs.r8.toBitVec = BitVec.ofNat 64 L := by rw [hf3.r8, hf2.r8]; exact hr8
  have hrsp : s3.regs.rsp = s.regs.rsp := by rw [hf3.rsp, hf2.rsp, hf1.rsp]
  have hm3 : s3.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s3.regs.rsp.toBitVec ⋆ G)) := by
    rw [hf3.dmem, hf2.dmem, hf1.dmem, hrsp]; exact hm
  refine _root_.eventually_weaken _ _ _ _ (fun st h => Or.inl ?_)
    (w_seg3 s3 L (8 - (lsd x.natAbs).length) _ hle (by omega) buf hb ra G hr8' hrsi3 hrcx3 hm3)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h
  rw [show 8 - (8 - (lsd x.natAbs).length) = (lsd x.natAbs).length by omega] at p6
  refine ⟨hx0, hx8, hle, p1, by rw [p2, hrsp], ?_, by rw [p4, hf3.df, hf2.df, hf1.df],
    by rw [p5, hf3.rom, hf2.rom, hf1.rom], by rw [← hrsp]; exact p6, ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := p3
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hf3.saved
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf2.saved
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf1.saved
    exact ⟨e1.trans (f1.trans (g1.trans h1)), e2.trans (f2.trans (g2.trans h2)),
      e3.trans (f3.trans (g3.trans h3)), e4.trans (f4.trans (g4.trans h4)),
      e5.trans (f5.trans (g5.trans h5)), e6.trans (f6.trans (g6.trans h6))⟩
  · rw [← hf1.dmem, ← hf2.dmem, ← hf3.dmem]; exact p7

end
end Track3.SpNvWrite
