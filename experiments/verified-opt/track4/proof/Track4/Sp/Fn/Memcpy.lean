import Track4.Sparse.Program
import Track4.Sparse.All
import Track4.Contract
import Track4.Sp.Lib.Heap
import Track4.Sp.Fn.KStep
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `memcpy`

`memcpy(d, s, n)` (`freestanding.c`) copies the `n` bytes at `s` to `d` and returns `d`. gcc
copies 8-byte words (16 bytes at a time with `movdqu`/`movups` when `n ≥ 32` and `d ≠ s + 8`,
one word at a time otherwise), then up to seven single bytes.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

namespace Memcpy

/-- The bytes of a value loaded from the bytes `w`. -/
theorem toBytes_ofInt_ofBytes (k : Nat) (w : List UInt8) (hw : w.length = k) :
    Int.toBytes k (BitVec.ofInt (8 * k) (Int.ofBytes w)).toInt = w := by
  rw [toBytes_toInt]
  have h0 := Int.ofBytes_ge_zero w
  have h1 := Int.ofBytes_lt w
  have hp : (256 : Int) ^ w.length = 2 ^ (8 * k) := by
    rw [hw, show (256 : Int) = 2 ^ 8 by rfl, ← Int.pow_mul]
  rw [hp] at h1
  have : ((BitVec.ofInt (8 * k) (Int.ofBytes w)).toNat : Int) = Int.ofBytes w := by
    have hpos : ((2 ^ (8 * k) : Nat) : Int) ≠ 0 := by
      have := Nat.two_pow_pos (8 * k); omega
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos)]
    exact Int.emod_eq_of_lt h0 (by push_cast; exact h1)
  rw [this]
  conv => lhs; arg 1; rw [← hw]
  rw [Int.toBytes_ofBytes_all]

/-- The window of `k` source bytes at `sp + i`, with a frame. -/
theorem src_window {src : List UInt8} {sp : BitVec 64} {P Q : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ P ⋆ (Eq (src.At sp) ⋆ Q)) (i k : Nat) (hik : i + k ≤ src.length)
    (hn : src.length ≤ 2 ^ 64) :
    m =⋆ Eq (((src.drop i).take k).At (sp + BitVec.ofNat 64 i)) ⋆
      (P ⋆ ((Eq ((src.take i).At sp) ⋆
        Eq ((src.drop (i + k)).At (sp + BitVec.ofNat 64 (i + k)))) ⋆ Q)) := by
  rw [eqAt_window src sp i k hik hn] at h
  ecancel

/-- The byte `movzbl` loads and `mov %sil`/`mov %dl` stores back. -/
theorem byte_val (w : List UInt8) (hw : w.length = 1) :
    Int.toBytes 1 (BitVec.ofNat 8 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 8 (Int.ofBytes w)))).toNat).toNat).toInt = w := by
  have e : ∀ y : BitVec 8, BitVec.ofNat 8 (BitVec.ofNat 64 (BitVec.setWidth 64
      (BitVec.setWidth 32 y)).toNat).toNat = y := by
    intro y; rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat]; bv_decide
  rw [e]
  exact toBytes_ofInt_ofBytes 1 w hw

/-- `lea 8(,%rdi,8)` after `shr $3, %rdi`, with `rdi = n - 8`: the end of the words. -/
theorem words_end (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) (h8 : 8 ≤ n) (hx : x.toNat = n - 8) :
    0#64 + x.ushiftRight 3 * BitVec.ofInt 64 ((8 : Nat) : Int) + BitVec.ofInt 64 (Int64.toInt 8) =
      BitVec.ofNat 64 (8 * (n / 8)) := by
  rw [show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show x.ushiftRight 3 = x >>> 3 from rfl]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hx]
  omega

theorem and7 (x : BitVec 64) (n : Nat) (hx : x.toNat = n) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) &&&
      7#32)).toNat = n % 8 := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, hx,
    show (7#32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The word `mov (%rcx,%rax), %rsi` loads and `mov %rsi, (%r8,%rax)` stores back. -/
theorem word_val (w : List UInt8) (hw : w.length = 8) :
    Int.toBytes 8 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofInt 64 (Int.ofBytes w)).toNat).toNat).toInt = w := by
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact toBytes_ofInt_ofBytes 8 w hw

theorem ofInt_one : BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 := rfl

theorem and_neg2 (x : BitVec 64) :
    (x &&& 18446744073709551614#64).toNat = 2 * (x.toNat / 2) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hx := x.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp only [Nat.testBit_zero]; simp
  | succ j =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show 18446744073709551614 % 2 ^ 64 / 2 = 2 ^ 63 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      show 2 * (x.toNat / 2) / 2 = x.toNat / 2 by omega]
    by_cases hj : j < 63
    · simp [hj]
    · rw [← Nat.testBit_add_one, Nat.testBit_lt_two_pow (by
        calc x.toNat < 2 ^ 64 := hx
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega))]
      simp

/-- The 16 bytes `movdqu (%rcx,%rax), %xmm0` loads and `movups %xmm0, (%r8,%rax)` stores back. -/
theorem xmm_val (z : ZmmValue) (w : List UInt8) (hw : w.length = 16) :
    Int.toBytes 16 (BitVec.ofNat 128 (BitVec.replaceLow z
      (BitVec.ofInt 128 (Int.ofBytes w))).toNat).toInt = w := by
  have e : ∀ v : BitVec 128, BitVec.setWidth 128 (BitVec.replaceLow z v) = v := by
    intro v
    simp only [BitVec.replaceLow, BitVec.drop]
    bv_decide
  rw [BitVec.ofNat_toNat, e]
  exact toBytes_ofInt_ofBytes 16 w hw

/-- `lea 0(,%r10,8)`. -/
theorem lea8 (a : BitVec 64) (m : Nat) (ha : a.toNat = m) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 a.toNat).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (8 * m) := by
  rw [ofNat_toNat_bv, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero, BitVec.zero_add,
    BitVec.add_zero, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ha, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `shr $3, %r9; add $1, %r9` with `rdi = n - 8` gives `⌊n/8⌋`. -/
theorem words_count (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) (h8 : 8 ≤ n)
    (hx : x.toNat = n - 8) : (1#64 + x.ushiftRight 3).toNat = n / 8 := by
  rw [show x.ushiftRight 3 = x >>> 3 from rfl]
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, hx]
  omega

/-- `mov %r9, %rsi; shr %rsi; shl $4, %rsi`: the end of the 16-byte loop. -/
theorem pairs_end (y : BitVec 64) (n : Nat) (hy : y.toNat = n / 8) :
    y.ushiftRight 1 <<< 4 = BitVec.ofNat 64 (16 * (n / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show y.ushiftRight 1 = y >>> 1 from rfl, BitVec.toNat_ushiftRight,
    hy, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- What every block preserves. -/
abbrev Frame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ SavedRegs t s

/-- Returned, with the source bytes copied to `d`, and `d` in `rax`. -/
def Done (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (d sp : BitVec 64)
    (src : List UInt8) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 0 (Eq (src.At d) ⋆ Eq (src.At sp) ⋆ R) ra t st.data ∧
    st.data.regs.rax.toBitVec = d

section
variable [WellFormedLayout chunk005] {t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
  {d sp : BitVec 64} {src : List UInt8}

/-- `L401b00: mov %r8, %rax; ret`, with every byte copied. -/
theorem ret_spec (s : MachineData) (hf : Frame t s) (hr8 : s.regs.r8.toBitVec = d)
    (hm : s.dmem =⋆ Prefix src d src.length ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 68⟩ := by
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  rw [Prefix.done] at hm
  have hm' : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Eq (src.At d) ⋆ Eq (src.At sp) ⋆ R) := by rw [hrsp]; ecancel
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp]
  · simp only [Owned.zero, emp_sep]
    exact Owned.intro (by rw [← hrsp]; exact hm') (Int.toBytes_length _ _)
  · simpa using hr8

theorem tail6_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i : Nat)
    (hi : i + 7 = src.length)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hm : s.dmem =⋆ Prefix src d (i + 6) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 66⟩ := by
  have hw := src_window hm (i + 6) 1 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, addr_disp _ _ 6 _ (by decide)]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 6 _ (by decide)]
  case h_len => exact hol
  kstep 0
  tactic =>
  refine ret_spec _ hf hr8 ?_
  rw [show src.length = i + 6 + 1 by omega]
  refine Prefix.step hm (by omega) (by omega) ?_ ?_
  · kaddr; rw [hrax, addr_disp _ _ 6 _ (by decide)]
  · exact byte_val _ (by simp; omega)

/-- `movzbl 5(%rcx), %esi; mov %sil, 5(%rax); cmp $1, %rdx; je L401b00`, with `rdx = r - 5`. -/
theorem tail5_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = src.length) (hr : 6 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r - 5)
    (hm : s.dmem =⋆ Prefix src d (i + 5) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 62⟩ := by
  have hw := src_window hm (i + 5) 1 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, addr_disp _ _ 5 _ (by decide)]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 5 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 1#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases h6 : r = 6
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec _ hf hr8 ?_
    rw [show src.length = i + 5 + 1 by omega]
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 5 _ (by decide)])
      (byte_val _ (by simp; omega))
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail6_spec hn _ hf i (by omega) hr8 hrax hrcx ?_
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 5 _ (by decide)])
      (byte_val _ (by simp; omega))

/-- `movzbl 4(%rcx), %esi; mov %sil, 4(%rax); sub $5, %rdx; je L401b00`. -/
theorem tail4_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = src.length) (hr : 5 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix src d (i + 4) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 58⟩ := by
  have hw := src_window hm (i + 4) 1 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, addr_disp _ _ 4 _ (by decide)]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 4 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 5#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases he : r = 5
  · have hc : (s.regs.rdx.toBitVec - 5#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec _ hf hr8 ?_
    rw [show src.length = i + 4 + 1 by omega]
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 4 _ (by decide)])
      (byte_val _ (by simp; omega))
  · have hc : (s.regs.rdx.toBitVec - 5#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail5_spec hn _ hf i r hi (by omega) hr8 hrax hrcx ?_ ?_
    · show (s.regs.rdx.toBitVec - 5#64).toNat = r - 5
      bv_omega
    · exact Prefix.step hm (by omega) (by omega)
        (by (try kaddr); rw [hrax, addr_disp _ _ 4 _ (by decide)])
        (byte_val _ (by simp; omega))

/-- `movzbl 3(%rcx), %esi; mov %sil, 3(%rax); cmp $4, %rdx; je L401b00`. -/
theorem tail3_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = src.length) (hr : 4 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix src d (i + 3) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 54⟩ := by
  have hw := src_window hm (i + 3) 1 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, addr_disp _ _ 3 _ (by decide)]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 3 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 4#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases he : r = 4
  · have hc : (s.regs.rdx.toBitVec - 4#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec _ hf hr8 ?_
    rw [show src.length = i + 3 + 1 by omega]
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 3 _ (by decide)])
      (byte_val _ (by simp; omega))
  · have hc : (s.regs.rdx.toBitVec - 4#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail4_spec hn _ hf i r hi (by omega) hr8 hrax hrcx hrdx ?_
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 3 _ (by decide)])
      (byte_val _ (by simp; omega))

/-- `movzbl 2(%rcx), %esi; mov %sil, 2(%rax); cmp $3, %rdx; je L401b00`. -/
theorem tail2_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = src.length) (hr : 3 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix src d (i + 2) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 50⟩ := by
  have hw := src_window hm (i + 2) 1 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, addr_disp _ _ 2 _ (by decide)]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 2 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 3#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases he : r = 3
  · have hc : (s.regs.rdx.toBitVec - 3#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec _ hf hr8 ?_
    rw [show src.length = i + 2 + 1 by omega]
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 2 _ (by decide)])
      (byte_val _ (by simp; omega))
  · have hc : (s.regs.rdx.toBitVec - 3#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail3_spec hn _ hf i r hi (by omega) hr8 hrax hrcx hrdx ?_
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 2 _ (by decide)])
      (byte_val _ (by simp; omega))

/-- `movzbl 1(%rcx), %esi; mov %sil, 1(%rax); cmp $2, %rdx; je L401b00`. -/
theorem tail1_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = src.length) (hr : 2 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix src d (i + 1) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 46⟩ := by
  have hw := src_window hm (i + 1) 1 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, addr_disp _ _ 1 _ (by decide)]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 1 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 2#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases he : r = 2
  · have hc : (s.regs.rdx.toBitVec - 2#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec _ hf hr8 ?_
    rw [show src.length = i + 1 + 1 by omega]
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 1 _ (by decide)])
      (byte_val _ (by simp; omega))
  · have hc : (s.regs.rdx.toBitVec - 2#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail2_spec hn _ hf i r hi (by omega) hr8 hrax hrcx hrdx ?_
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax, addr_disp _ _ 1 _ (by decide)])
      (byte_val _ (by simp; omega))

/-- `movzbl (%rcx), %esi; mov %sil, (%rax); cmp $1, %rdx; je L401b00`. -/
theorem tail0_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = src.length) (hr : 1 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix src d (i) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 42⟩ := by
  have hw := src_window hm (i) 1 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 1#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases he : r = 1
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec _ hf hr8 ?_
    rw [show src.length = i + 1 by omega]
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax])
      (byte_val _ (by simp; omega))
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail1_spec hn _ hf i r hi (by omega) hr8 hrax hrcx hrdx ?_
    exact Prefix.step hm (by omega) (by omega)
      (by (try kaddr); rw [hrax])
      (byte_val _ (by simp; omega))

/-- `L401aa2: test %rdx, %rdx; je L401b00`: the last `r ≤ 7` bytes from `d + i`. -/
theorem tail_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = src.length) (hr : r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = sp + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix src d i ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 39⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec &&& s.regs.rdx.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v; subst hv
  rw [BitVec.and_self]
  by_cases h0 : r = 0
  · have hc : (s.regs.rdx.toBitVec == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec _ hf hr8 ?_
    rw [show src.length = i by omega]
    exact hm
  · have hc : (s.regs.rdx.toBitVec == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail0_spec hn _ hf i r hi (by omega) hr8 hrax hrcx hrdx hm

/-- `L401a8c`: after the words, `rax = d + 8⌊n/8⌋`, `rcx = sp + 8⌊n/8⌋`, `rdx = n % 8`. -/
theorem mid_spec (hn : src.length < 2 ^ 64) (s : MachineData) (hf : Frame t s)
    (h8 : 8 ≤ src.length)
    (hr8 : s.regs.r8.toBitVec = d) (hrcx : s.regs.rcx.toBitVec = sp)
    (hrdi : s.regs.rdi.toBitVec.toNat = src.length - 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = src.length)
    (hm : s.dmem =⋆ Prefix src d (8 * (src.length / 8)) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 33⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 4
  tactic =>
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  refine tail_spec hn _ (by simp [Frame, SavedRegs, hrsp, hdf, hsaved]) (8 * (src.length / 8))
    (src.length % 8) (by omega) (by omega) hr8 ?_ ?_ ?_ hm
  all_goals kaddr
  · rw [words_end _ _ hn h8 hrdi, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
      BitVec.mul_one, hr8]
  · simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [words_end _ _ hn h8 hrdi, hrcx, BitVec.add_comm]
  · exact and7 _ _ hrdx

/-- `L401b20`: the 8-byte loop, with `j < q = ⌊n/8⌋` words copied. -/
theorem sloop_spec (hn : src.length < 2 ^ 64) (h8 : 8 ≤ src.length) :
    ∀ k j (s : MachineData), src.length / 8 - j = k → j < src.length / 8 → Frame t s →
    s.regs.r8.toBitVec = d → s.regs.rcx.toBitVec = sp →
    s.regs.rax.toBitVec = BitVec.ofNat 64 (8 * j) →
    s.regs.r9.toBitVec = BitVec.ofNat 64 (8 * (src.length / 8)) →
    s.regs.rdi.toBitVec.toNat = src.length - 8 →
    s.regs.rdx.toBitVec.toNat = src.length →
    (s.dmem =⋆ Prefix src d (8 * j) ⋆ (Eq (src.At sp) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) →
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 78⟩ := by
  intro k
  induction k with
  | zero => intro j s hk hj; omega
  | succ k ih =>
  intro j s hk hj hf hr8 hrcx hrax hr9 hrdi hrdx hm
  have hw := src_window hm (8 * j) 8 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 8) hm (by omega) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, hrax, ofInt_one, BitVec.mul_one]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hr8, hrax, ofInt_one, BitVec.mul_one]
  case h_len => exact hol
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 (8 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq, hrax]
    rw [show 8 * (j + 1) = 8 * j + 8 by omega, BitVec.ofNat_add, BitVec.add_comm]
  have hv : v = x - s.regs.r9.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v
  subst hv
  clear_value x
  subst hx
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hlast : j + 1 = src.length / 8
  · have hc : (!(BitVec.ofNat 64 (8 * (j + 1)) - s.regs.r9.toBitVec ==
        BitVec.zero 64)) = false := by
      simp only [hr9, hlast, BitVec.sub_self, BitVec.zero]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine mid_spec hn _ ?_ h8 hr8 hrcx hrdi hrdx ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · rw [← hlast]
      refine Prefix.step hm (by omega) (by omega) ?_ (word_val _ (by simp; omega))
      (try kaddr); (try simp only [ofInt_disp_zero, BitVec.add_zero])
      rw [hr8, hrax, ofInt_one, BitVec.mul_one]
  · have hc : (!(BitVec.ofNat 64 (8 * (j + 1)) - s.regs.r9.toBitVec ==
        BitVec.zero 64)) = true := by
      simp only [hr9, BitVec.zero]
      simp
      bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih (j + 1) _ (by omega) (by omega) ?_ hr8 hrcx rfl hr9 hrdi hrdx ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · refine Prefix.step hm (by omega) (by omega) ?_ (word_val _ (by simp; omega))
      (try kaddr); (try simp only [ofInt_disp_zero, BitVec.add_zero])
      rw [hr8, hrax, ofInt_one, BitVec.mul_one]

/-- `L401b08: mov %rdi, %rax; shr $3, %rax; lea 8(,%rax,8), %r9; xor %eax, %eax`. -/
theorem ssetup_spec (hn : src.length < 2 ^ 64) (h8 : 8 ≤ src.length) (s : MachineData)
    (hf : Frame t s) (hr8 : s.regs.r8.toBitVec = d) (hrcx : s.regs.rcx.toBitVec = sp)
    (hrdi : s.regs.rdi.toBitVec.toNat = src.length - 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = src.length)
    (hm : s.dmem =⋆ Prefix src d 0 ⋆ (Eq (src.At sp) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 72⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 3
  tactic =>
  rename_i x _
  have hx : x = 0#32 := by simp (config := { zetaDelta := true })
  clear_value x; subst hx
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  refine sloop_spec hn h8 _ 0 _ rfl (by omega) ?_ hr8 hrcx (by simp) ?_ hrdi hrdx
    (by rw [show 8 * 0 = 0 from rfl]; exact hm)
  · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
  · kaddr
    exact words_end _ _ hn h8 hrdi

/-- `mov (%rax), %rax; mov %rax, (%rsi)`: the odd word after the 16-byte loop. -/
theorem vodd_spec (hn : src.length < 2 ^ 64) (h32 : 32 ≤ src.length) (s : MachineData)
    (hf : Frame t s) (hodd : src.length / 8 % 2 = 1)
    (hr8 : s.regs.r8.toBitVec = d) (hrcx : s.regs.rcx.toBitVec = sp)
    (hrsi : s.regs.rsi.toBitVec = d + BitVec.ofNat 64 (16 * (src.length / 16)))
    (hrax : s.regs.rax.toBitVec = sp + BitVec.ofNat 64 (16 * (src.length / 16)))
    (hrdi : s.regs.rdi.toBitVec.toNat = src.length - 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = src.length)
    (hm : s.dmem =⋆ Prefix src d (16 * (src.length / 16)) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 31⟩ := by
  have hw := src_window hm (16 * (src.length / 16)) 8 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 8) hm (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrax]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrsi]
  case h_len => exact hol
  kstep 0
  tactic =>
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  refine mid_spec hn _ (by simp [Frame, SavedRegs, hrsp, hdf, hsaved]) (by omega) hr8 hrcx hrdi
    hrdx ?_
  rw [show 8 * (src.length / 8) = 16 * (src.length / 16) + 8 by omega]
  refine Prefix.step hm (by omega) (by omega) ?_ (word_val _ (by simp; omega))
  (try kaddr); (try simp only [ofInt_disp_zero, BitVec.add_zero])
  rw [hrsi]

/-- After the 16-byte loop: `mov %r9, %r10; and $-2, %r10; lea 0(,%r10,8), %rax;
lea (%r8,%rax), %rsi; add %rcx, %rax; cmp %r10, %r9; je L401a8c`, copying one more word when
`⌊n/8⌋` is odd. -/
theorem vexit_spec (hn : src.length < 2 ^ 64) (h32 : 32 ≤ src.length) (s : MachineData)
    (hf : Frame t s) (hr8 : s.regs.r8.toBitVec = d) (hrcx : s.regs.rcx.toBitVec = sp)
    (hr9 : s.regs.r9.toBitVec.toNat = src.length / 8)
    (hrdi : s.regs.rdi.toBitVec.toNat = src.length - 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = src.length)
    (hm : s.dmem =⋆ Prefix src d (16 * (src.length / 16)) ⋆ (Eq (src.At sp) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 24⟩ := by
  sym =>
  kstep 7
  tactic =>
  rename_i a _ b _ v _
  have ha : a = s.regs.r9.toBitVec &&& 18446744073709551614#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  have ha' : a.toNat = 2 * (src.length / 16) := by
    rw [ha, and_neg2, hr9]; omega
  clear_value a; subst ha
  have hb : b = sp + BitVec.ofNat 64 (16 * (src.length / 16)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
    rw [lea8 _ _ ha', hrcx,
      show 8 * (2 * (src.length / 16)) = 16 * (src.length / 16) by omega]
  have hv : v = s.regs.r9.toBitVec - (s.regs.r9.toBitVec &&& 18446744073709551614#64) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v b; subst hv hb
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  have hfr : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = s.df → SavedRegs s s' →
      Frame t s' := by
    intro s' h1 h2 h3
    obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h3
    exact ⟨h1.trans hrsp, h2.trans hdf, h4.trans hsaved.1, h5.trans hsaved.2.1,
      h6.trans hsaved.2.2.1, h7.trans hsaved.2.2.2.1, h8.trans hsaved.2.2.2.2.1,
      h9.trans hsaved.2.2.2.2.2⟩
  by_cases hev : src.length / 8 % 2 = 0
  · have hc : (s.regs.r9.toBitVec - (s.regs.r9.toBitVec &&& 18446744073709551614#64) ==
        BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine mid_spec hn _ (hfr _ rfl rfl (by simp [SavedRegs])) (by omega) hr8 hrcx hrdi hrdx ?_
    rw [show 8 * (src.length / 8) = 16 * (src.length / 16) by omega]
    exact hm
  · have hc : (s.regs.r9.toBitVec - (s.regs.r9.toBitVec &&& 18446744073709551614#64) ==
        BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine vodd_spec hn h32 _ (hfr _ rfl rfl (by simp [SavedRegs])) (by omega) hr8 hrcx ?_ rfl hrdi
      hrdx hm
    kaddr
    rw [ofInt_one, BitVec.mul_one, BitVec.zero_add,
      show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl, hr8]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, ha', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- `L401a58`: the 16-byte loop, with `j < ⌊q/2⌋` pairs of words copied. -/
theorem vloop_spec (hn : src.length < 2 ^ 64) (h32 : 32 ≤ src.length) :
    ∀ k j (s : MachineData), src.length / 16 - j = k → j < src.length / 16 → Frame t s →
    s.regs.r8.toBitVec = d → s.regs.rcx.toBitVec = sp →
    s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) →
    s.regs.rsi.toBitVec = BitVec.ofNat 64 (16 * (src.length / 16)) →
    s.regs.r9.toBitVec.toNat = src.length / 8 →
    s.regs.rdi.toBitVec.toNat = src.length - 8 →
    s.regs.rdx.toBitVec.toNat = src.length →
    (s.dmem =⋆ Prefix src d (16 * j) ⋆ (Eq (src.At sp) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) →
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 18⟩ := by
  intro k
  induction k with
  | zero => intro j s hk hj; omega
  | succ k ih =>
  intro j s hk hj hf hr8 hrcx hrax hrsi hr9 hrdi hrdx hm
  have hw := src_window hm (16 * j) 16 (by omega) (by omega)
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 16) hm (by omega) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hw ?_
    kaddr
    rw [hrcx, hrax, ofInt_one, BitVec.mul_one]
  case h_len => exact (by simp; omega)
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hr8, hrax, ofInt_one, BitVec.mul_one]
  case h_len => exact hol
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq, hrax]
    rw [show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add, BitVec.add_comm]
  have hv : v = s.regs.rsi.toBitVec - x := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v
  subst hv
  clear_value x
  subst hx
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hlast : j + 1 = src.length / 16
  · have hc : (!(s.regs.rsi.toBitVec - BitVec.ofNat 64 (16 * (j + 1)) ==
        BitVec.zero 64)) = false := by
      simp only [hrsi, hlast, BitVec.sub_self, BitVec.zero]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine vexit_spec hn h32 _ ?_ hr8 hrcx hr9 hrdi hrdx ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · rw [← hlast]
      refine Prefix.step hm (by omega) (by omega) ?_ (xmm_val _ _ (by simp; omega))
      (try kaddr); (try simp only [ofInt_disp_zero, BitVec.add_zero])
      rw [hr8, hrax, ofInt_one, BitVec.mul_one]
  · have hc : (!(s.regs.rsi.toBitVec - BitVec.ofNat 64 (16 * (j + 1)) ==
        BitVec.zero 64)) = true := by
      simp only [hrsi, BitVec.zero]
      simp
      bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih (j + 1) _ (by omega) (by omega) ?_ hr8 hrcx rfl hrsi hr9 hrdi hrdx ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · refine Prefix.step hm (by omega) (by omega) ?_ (xmm_val _ _ (by simp; omega))
      (try kaddr); (try simp only [ofInt_disp_zero, BitVec.add_zero])
      rw [hr8, hrax, ofInt_one, BitVec.mul_one]

/-- `mov %rdi, %r9; xor %eax, %eax; shr $3, %r9; add $1, %r9; mov %r9, %rsi; shr %rsi;
shl $4, %rsi`: set up the 16-byte loop. -/
theorem vsetup_spec (hn : src.length < 2 ^ 64) (h32 : 32 ≤ src.length) (s : MachineData)
    (hf : Frame t s) (hr8 : s.regs.r8.toBitVec = d) (hrcx : s.regs.rcx.toBitVec = sp)
    (hrdi : s.regs.rdi.toBitVec.toNat = src.length - 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = src.length)
    (hm : s.dmem =⋆ Prefix src d 0 ⋆ (Eq (src.At sp) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 10⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  refine vloop_spec hn h32 _ 0 _ rfl (by omega) ?_ hr8 hrcx ?_ ?_ ?_ hrdi hrdx
    (by rw [show 16 * 0 = 0 from rfl]; exact hm)
  · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
  all_goals simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
  · simp
  · simp only [ofNat_toNat_shr0']
    exact pairs_end _ _ (words_count _ _ hn (by omega) hrdi)
  · simp only [ofNat_toNat_shr0']
    exact words_count _ _ hn (by omega) hrdi

/-- `cmp $23, %rdi; jbe L401b08`: the 16-byte loop only for `n ≥ 32`. -/
theorem check_spec (hn : src.length < 2 ^ 64) (h8 : 8 ≤ src.length) (s : MachineData)
    (hf : Frame t s) (hr8 : s.regs.r8.toBitVec = d) (hrcx : s.regs.rcx.toBitVec = sp)
    (hrdi : s.regs.rdi.toBitVec.toNat = src.length - 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = src.length)
    (hm : s.dmem =⋆ Prefix src d 0 ⋆ (Eq (src.At sp) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 chunk005.toExecutable) (Done t R ra d sp src)
      ⟨s, chunk005.toExecutable.addrOf 8⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdi.toBitVec - BitVec.ofNat 64 23 := by
    simp (config := { zetaDelta := true })
  clear_value v; subst hv
  rw [jbe_cond _ 23 (by decide), hrdi]
  by_cases hs : src.length - 8 ≤ 23
  · simp only [hs, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ssetup_spec hn h8 _ hf hr8 hrcx hrdi hrdx hm
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact vsetup_spec hn (by omega) _ hf hr8 hrcx hrdi hrdx hm

end

theorem memcpy_spec [WellFormedLayout chunk005] (d sp : BitVec 64) (src : List UInt8) (n : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (Owned n d ⋆ Eq (src.At sp) ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = d) (hrsi : t.regs.rsi.toBitVec = sp)
    (hrdx : t.regs.rdx.toBitVec.toNat = n)
    (hlen : src.length = n) :
    Eventually (step1 chunk005.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 (Eq (src.At d) ⋆ Eq (src.At sp) ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec = d)
      ⟨t, chunk005.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  have hn : src.length < 2 ^ 64 := by have := t.regs.rdx.toBitVec.isLt; omega
  have hm : t.dmem =⋆ Prefix src d 0 ⋆ (Eq (src.At sp) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) := by
    rw [← Prefix.start' d hlen]
    simp only [Reserve, Owned.zero, emp_sep] at hmem
    ecancel
  have hf : Memcpy.Frame t t := ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  subst hlen
  show Eventually _ (Memcpy.Done t R ra d sp src) _
  clear hmem
  sym =>
  kstep 4
  tactic =>
  rename_i v _
  have hv : v = t.regs.rdx.toBitVec - BitVec.ofNat 64 7 := by
    simp (config := { zetaDelta := true })
  clear_value v; subst hv
  rw [jbe_cond _ 7 (by decide), hrdx]
  by_cases hs : src.length ≤ 7
  · simp only [hs, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 3; tactic =>
    exact Memcpy.tail_spec hn _ hf 0 src.length (by omega) hs hrdi (by simp [hrdi])
      (by simp [hrsi]) hrdx hm
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 4; tactic =>
    rename_i v _
    have hv : v = d - (sp + 8#64) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, hrdi, hrsi, ofNat_toNat_bv, ofInt_zero64]
      rw [BitVec.add_zero]; rfl
    clear_value v; subst hv
    have hrdi' : ∀ x : BitVec 64, x = t.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt (-8)) →
        x.toNat = src.length - 8 := by
      rintro x rfl
      rw [show BitVec.ofInt 64 (Int64.toInt (-8)) = -8#64 from rfl]
      bv_omega
    by_cases hd : d = sp + 8#64
    · have hc : (d - (sp + 8#64) == BitVec.zero 64) = true := by
        simp [hd, BitVec.zero]
      simp only [hc, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine Memcpy.ssetup_spec hn (by omega) _ hf hrdi hrsi ?_ hrdx hm
      apply hrdi'
      kaddr
    · have hc : (d - (sp + 8#64) == BitVec.zero 64) = false := by
        simp only [BitVec.zero, beq_eq_false_iff_ne, ne_eq]
        intro h; apply hd
        rw [← BitVec.sub_add_cancel d (sp + 8#64), h]; exact BitVec.zero_add _
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine Memcpy.check_spec hn (by omega) _ hf hrdi hrsi ?_ hrdx hm
      apply hrdi'
      kaddr

/-- `memcpy` between two arrays of `m` cells of `k` bytes: the destination ends up holding the
source's cells. -/
theorem memcpy_cells_spec [WellFormedLayout chunk005] (k m : Nat) (d sp : BitVec 64)
    (vs ws : Nat → Int) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt k d ws m ⋆ CellsAt k sp vs m ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = d) (hrsi : t.regs.rsi.toBitVec = sp)
    (hrdx : t.regs.rdx.toBitVec.toNat = k * m) (hkm : k * m ≤ 2 ^ 64) :
    Eventually (step1 chunk005.toExecutable)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (CellsAt k d vs m ⋆ CellsAt k sp vs m ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec = d)
      ⟨t, chunk005.toExecutable.addrOf 0⟩ := by
  obtain ⟨h1, h2, h3⟩ := hcall
  rw [CellsAt.eq_bytes k sp vs m hkm] at h3
  have h4 : t.dmem =⋆ CellsAt k d ws m ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (Eq ((cellBytes k vs m).At sp) ⋆ R))) := by ecancel
  have h5 := CellsAt.owned_sep hkm h4
  rw [CellsAt.eq_bytes k d vs m hkm, CellsAt.eq_bytes k sp vs m hkm]
  exact memcpy_spec d sp (cellBytes k vs m) (k * m) R ra t ⟨h1, h2, by ecancel⟩ hrdi hrsi hrdx
    (cellBytes_length k vs m)

end Memcpy

/-- `memcpy`'s entry in the sparse image. -/
noncomputable def sparseMemcpy : Int64 := sparseProg.toExecutable.addrOf 697

/-- `memcpy` in the sparse image. It makes no system call and leaves the operating system
alone. -/
theorem sparse_memcpy_spec (d sp : BitVec 64) (src : List UInt8) (n : Nat) (R : Mem 64 → Prop)
    (ra : Int64) :
    ProcSpec sparseImage sparseMemcpy ra
      (fun _ t => SysV.Call 0 (Owned n d ⋆ Eq (src.At sp) ⋆ R) ra t ∧ t.regs.rdi.toBitVec = d ∧
        t.regs.rsi.toBitVec = sp ∧ t.regs.rdx.toBitVec.toNat = n ∧ src.length = n)
      (fun os t os' s => os' = os ∧ SysV.Ret 0 (Eq (src.At d) ⋆ Eq (src.At sp) ⋆ R) ra t s ∧
        s.regs.rax.toBitVec = d) := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5⟩ => ?_
  rw [sparseImage_exe, sparseMemcpy, ← show (letI := chunk005_WF;
    chunk005.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 697 from chunk005_addrOf 0
    (by omega)]
  exact chunk005_eventually (@Memcpy.memcpy_spec chunk005_WF d sp src n R ra t h1 h2 h3 h4 h5)

end Track4.Sp.Fn
