import Track4.Sp.Fn.T3NvReadE.Prog
import Track4.Sp.Fn.T3NvReadE.Defs

/-!
# `t3s_nv_read_e`: the blocks (any layout)

`neProg` (162 directives, see `Prog.lean`). The two copies of the `PARSE` macro share the digit
blocks' shape; the state facts every block keeps are `Keep` (all of `rsp`, `df`, the callee-saved
registers, `dmem`, `rom`, `r8`..`r11`).
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (Hid In Fix cf_sub64 zf_sub64 add8 disp_eq addr_k c_inpos c8)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- What every block keeps. -/
structure Keep (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  df : s'.df = s.df
  saved : SavedRegs s s'
  dmem : s'.dmem = s.dmem
  rom : s'.rom = s.rom
  r8 : s'.regs.r8 = s.regs.r8
  r9 : s'.regs.r9 = s.regs.r9
  r10 : s'.regs.r10 = s.regs.r10
  r11 : s'.regs.r11 = s.regs.r11

theorem Keep.trans {a b c : MachineData} (h1 : Keep a b) (h2 : Keep b c) : Keep a c :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df,
    ⟨h2.saved.1.trans h1.saved.1, h2.saved.2.1.trans h1.saved.2.1, h2.saved.2.2.1.trans h1.saved.2.2.1,
      h2.saved.2.2.2.1.trans h1.saved.2.2.2.1, h2.saved.2.2.2.2.1.trans h1.saved.2.2.2.2.1,
      h2.saved.2.2.2.2.2.trans h1.saved.2.2.2.2.2⟩,
    h2.dmem.trans h1.dmem, h2.rom.trans h1.rom, h2.r8.trans h1.r8, h2.r9.trans h1.r9,
    h2.r10.trans h1.r10, h2.r11.trans h1.r11⟩

theorem Fix.keep {t s s' : MachineData} (h1 : Fix t s) (h2 : Keep s s') : Fix t s' :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df,
    ⟨h2.saved.1.trans h1.saved.1, h2.saved.2.1.trans h1.saved.2.1, h2.saved.2.2.1.trans h1.saved.2.2.1,
      h2.saved.2.2.2.1.trans h1.saved.2.2.2.1, h2.saved.2.2.2.2.1.trans h1.saved.2.2.2.2.1,
      h2.saved.2.2.2.2.2.trans h1.saved.2.2.2.2.2⟩,
    h2.dmem.trans h1.dmem, h2.rom.trans h1.rom⟩

theorem cf_sub32 (x k : BitVec 32) :
    ((x - k).unsigned != x.unsigned - k.unsigned) = decide (x.toNat < k.toNat) := by
  have hx := x.isLt; have hk := k.isLt
  by_cases h : x.toNat < k.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega

theorem zf_sub32 (x k : BitVec 32) :
    (x - k == BitVec.zero 32) = decide (x.toNat = k.toNat) := by
  have hx := x.isLt; have hk := k.isLt
  by_cases h : x.toNat = k.toNat
  · have : x = k := BitVec.eq_of_toNat_eq h
    subst this; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_sub] at this
    omega

section
variable [WellFormedLayout neProg]

set_option maxHeartbeats 4000000 in
/-- `mov inpos, %rcx; mov inlen, %r11; lea 8(%rcx), %rax; cmp %r11, %rax; ja .Lre_old`. -/
theorem ne_entry {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat}
    {buf : List UInt8} (hin : In t ra R pos len eof buf) (Q : MachineState → Prop)
    (KO : Hid <| ∀ s, Fix t s → Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 160⟩)
    (K : Hid <| ∀ s, Fix t s → s.regs.rcx.toBitVec = BitVec.ofNat 64 pos →
      s.regs.r11.toBitVec = BitVec.ofNat 64 len → pos + 8 ≤ len →
      Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 5⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨t, neProg.toExecutable.addrOf 0⟩ := by
  have hm := hin.hm
  have hpl := hin.pl
  have hlc := hin.lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    exact IMem.fpos hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    kaddr
    exact IMem.flen hm
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt_cell8, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, c8, BitVec.ofInt_ofNat,
    cf_sub64, zf_sub64, add8, Nat.shiftRight_zero]
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show pos + 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
  by_cases h : pos + 8 ≤ len
  · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ rfl rfl h
  · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact KO.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `PARSE`'s `c0` with `eax`: `movzbl inbuf(%rcx), %eax; cmp $10; je; cmp $32; je; sub $9;
cmp $4; ja .Lre_old`: whitespace (to `L40ebba`, 13) or the old `nv_read` (160). -/
theorem ne_ws1 {G : Mem 64 → Prop} {q len eof p : Nat} {buf : List UInt8} (s : MachineData)
    (hm : s.dmem =⋆ IMem G q len eof buf) (hbl : buf.length = bufCap) (hlc : len ≤ bufCap)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (h8 : p + 8 ≤ len)
    (Q : MachineState → Prop)
    (KO : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 160⟩)
    (K : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → IsSpace buf[p]! →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 13⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 5⟩ := by
  have hp : p < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte hm hbl p hp
  have hb! : buf[p]! = buf[p]'(by omega) := getElem!_pos buf p (by omega)
  generalize buf[p]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.sep_at_eq hF ?_
    kaddr
    rw [hrcx, disp_eq _ (4276576 + 0) (by decide)]
    exact addr_k p 0
  case h_len => exact rfl
  kstep 2
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
    cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, sw_byte64,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases h10 : b.toNat = 10
  · rw [if_pos (by simp only [h10]; decide)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (by rw [hb!]; exact Or.inr (by omega))
  rw [if_neg (by simp only [h10]; decide)]
  sym => kstep 0; kstep 2; tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    BitVec.ofInt_ofNat, cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, sw_byte64,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases h32 : b.toNat = 32
  · rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (by rw [hb!]; exact Or.inl (UInt8.toNat_inj.1 h32))
  rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
  sym => kstep 3; tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    BitVec.ofInt_ofNat, cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
    BitVec.toNat_setWidth, sw_byte64, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases hws : 9 ≤ b.toNat ∧ b.toNat ≤ 13
  · rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (by rw [hb!]; exact Or.inr hws)
  rw [if_pos (by simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)]
  sym => kstep 0; tactic =>
  exact KO.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

theorem sub48_32 (n : Nat) (h : 48 ≤ n) (h2 : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n - 48#32) = BitVec.ofNat 64 (n - 48) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- `PARSE`'s `c1` with `eax` (13..17): `movzbl inbuf+1(%rcx), %eax; sub $48; cmp $9; ja .Lre_old`. -/
theorem ne_c1a {G : Mem 64 → Prop} {q len eof p : Nat} {buf : List UInt8} (s : MachineData)
    (hm : s.dmem =⋆ IMem G q len eof buf) (hbl : buf.length = bufCap) (hlc : len ≤ bufCap)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (h8 : p + 8 ≤ len)
    (Q : MachineState → Prop)
    (KO : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 160⟩)
    (K : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → IsDigit buf[p + 1]! →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (buf[p + 1]!.toNat - 48) →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 18⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 13⟩ := by
  have hp : p + 1 < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte hm hbl (p + 1) hp
  have hb! : buf[p + 1]! = buf[p + 1]'(by omega) := getElem!_pos buf (p + 1) (by omega)
  generalize buf[p + 1]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  rw [hb!] at K
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.sep_at_eq hF ?_
    kaddr
    rw [hrcx, disp_eq _ (4276576 + 1) (by decide)]
    exact addr_k p 1
  case h_len => exact rfl
  kstep 3
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
    cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
    BitVec.toNat_setWidth, sw_byte64, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases hd : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hd (sub48_32 _ hd.1 (by omega))
  · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact KO.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

/-- The digit reads of both `PARSE`s: `c_k` at `n`, its exit label at `e`. -/
def DigIx (k n e : Nat) : Prop :=
  (k = 2 ∧ n = 18 ∧ e = 55) ∨ (k = 3 ∧ n = 24 ∧ e = 58) ∨ (k = 4 ∧ n = 30 ∧ e = 61) ∨
    (k = 5 ∧ n = 36 ∧ e = 64) ∨ (k = 6 ∧ n = 42 ∧ e = 67) ∨ (k = 7 ∧ n = 48 ∧ e = 70) ∨
  (k = 2 ∧ n = 96 ∧ e = 133) ∨ (k = 3 ∧ n = 102 ∧ e = 136) ∨ (k = 4 ∧ n = 108 ∧ e = 139) ∨
    (k = 5 ∧ n = 114 ∧ e = 142) ∨ (k = 6 ∧ n = 120 ∧ e = 145) ∨ (k = 7 ∧ n = 126 ∧ e = 148)

set_option maxHeartbeats 40000000 in
/-- `movzbl inbuf+k(%rcx), %edx; sub $48, %edx; cmp $9, %edx; ja .Lp_k`. -/
theorem ne_dig {G : Mem 64 → Prop} {q len eof p : Nat} {buf : List UInt8} (k n e : Nat)
    (hk : DigIx k n e) (s : MachineData)
    (hm : s.dmem =⋆ IMem G q len eof buf) (hbl : buf.length = bufCap) (hlc : len ≤ bufCap)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (h8 : p + 8 ≤ len)
    (Q : MachineState → Prop)
    (KE : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rax = s.regs.rax →
      s'.regs.rsi = s.regs.rsi → ¬ IsDigit buf[p + k]! →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf e⟩)
    (KD : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rax = s.regs.rax →
      s'.regs.rsi = s.regs.rsi → IsDigit buf[p + k]! →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (buf[p + k]!.toNat - 48) →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf (n + 4)⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf n⟩ := by
  have hk7 : 2 ≤ k ∧ k ≤ 7 := by unfold DigIx at hk; omega
  have hp : p + k < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte hm hbl (p + k) hp
  have hb! : buf[p + k]! = buf[p + k]'(by omega) := getElem!_pos buf (p + k) (by omega)
  generalize buf[p + k]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  rw [hb!] at KE KD
  rcases hk with ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ |
    ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ |
    ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine Track4.Sp.sep_at_eq hF ?_
      kaddr
      rw [hrcx, disp_eq _ (4276576 + k) (by subst hk1; decide)]
      exact addr_k p k
    case h_len => exact rfl
    kstep 3
    tactic =>
    simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
      BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
      cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
      BitVec.toNat_setWidth, sw_byte64, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
    by_cases hd : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
      sym => kstep 0; tactic =>
      exact KD.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hd (sub48_32 _ hd.1 (by omega))
    · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
      sym => kstep 0; tactic =>
      exact KE.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hd

theorem zs32 (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x)) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem lea10_32 (d V : Nat) (h : 10 * V + d < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 d +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 V + BitVec.ofNat 64 V * 4#64)) * 2#64)) =
    BitVec.ofNat 64 (10 * V + d) := by
  have e1 : BitVec.ofNat 64 V + BitVec.ofNat 64 V * 4#64 = BitVec.ofNat 64 (5 * V) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have e2 : BitVec.ofNat 64 d + BitVec.ofNat 64 (5 * V) * 2#64 = BitVec.ofNat 64 (10 * V + d) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [e1, zs32 _ (by omega), e2, zs32 _ h]

set_option maxHeartbeats 20000000 in
/-- `leal (%rax,%rax,4), %eax; leal (%rdx,%rax,2), %eax`: `V = 10 V + d` (first `PARSE`). -/
theorem ne_lea1 (n : Nat) (hn : n = 22 ∨ n = 28 ∨ n = 34 ∨ n = 40 ∨ n = 46 ∨ n = 52)
    (s : MachineData) (V d : Nat) (hV : 10 * V + d < 2 ^ 32)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rsi = s.regs.rsi →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (10 * V + d) →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf (n + 2)⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf n⟩ := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    sym =>
    kstep 2
    tactic =>
    refine K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hrax, hrdx, BitVec.ofInt_natCast]
    exact lea10_32 d V hV

set_option maxHeartbeats 20000000 in
/-- `leal (%rsi,%rsi,4), %esi; leal (%rdx,%rsi,2), %esi`: `V = 10 V + d` (second `PARSE`). -/
theorem ne_lea2 (n : Nat) (hn : n = 100 ∨ n = 106 ∨ n = 112 ∨ n = 118 ∨ n = 124 ∨ n = 130)
    (s : MachineData) (V d : Nat) (hV : 10 * V + d < 2 ^ 32)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 V) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rax = s.regs.rax →
      s'.regs.rsi.toBitVec = BitVec.ofNat 64 (10 * V + d) →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf (n + 2)⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf n⟩ := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    sym =>
    kstep 2
    tactic =>
    refine K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hrsi, hrdx, BitVec.ofInt_natCast]
    exact lea10_32 d V hV

set_option maxHeartbeats 4000000 in
/-- `PARSE`'s `c0` with `esi` (83..90): `movzbl inbuf(%rcx), %eax; cmp $10; je; cmp $32; je; sub $9;
cmp $4; ja .Lre_old`: whitespace (to 91) or `.Lre_done` (156). -/
theorem ne_ws2 {G : Mem 64 → Prop} {q len eof p : Nat} {buf : List UInt8} (s : MachineData)
    (hm : s.dmem =⋆ IMem G q len eof buf) (hbl : buf.length = bufCap) (hlc : len ≤ bufCap)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (h8 : p + 8 ≤ len)
    (Q : MachineState → Prop)
    (KO : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rax = s.regs.rax →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 156⟩)
    (K : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rax = s.regs.rax → IsSpace buf[p]! →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 91⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 83⟩ := by
  have hp : p < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte hm hbl p hp
  have hb! : buf[p]! = buf[p]'(by omega) := getElem!_pos buf p (by omega)
  generalize buf[p]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.sep_at_eq hF ?_
    kaddr
    rw [hrcx, disp_eq _ (4276576 + 0) (by decide)]
    exact addr_k p 0
  case h_len => exact rfl
  kstep 2
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
    cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, sw_byte64,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases h10 : b.toNat = 10
  · rw [if_pos (by simp only [h10]; decide)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (by rw [hb!]; exact Or.inr (by omega))
  rw [if_neg (by simp only [h10]; decide)]
  sym => kstep 0; kstep 2; tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    BitVec.ofInt_ofNat, cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, sw_byte64,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases h32 : b.toNat = 32
  · rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (by rw [hb!]; exact Or.inl (UInt8.toNat_inj.1 h32))
  rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
  sym => kstep 3; tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    BitVec.ofInt_ofNat, cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
    BitVec.toNat_setWidth, sw_byte64, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases hws : 9 ≤ b.toNat ∧ b.toNat ≤ 13
  · rw [if_neg (by simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (by rw [hb!]; exact Or.inr hws)
  rw [if_pos (by simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)]
  sym => kstep 0; tactic =>
  exact KO.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl


set_option maxHeartbeats 4000000 in
/-- `PARSE`'s `c1` with `eax` (13..17): `movzbl inbuf+1(%rcx), %eax; sub $48; cmp $9; ja .Lre_done`. -/
theorem ne_c1b {G : Mem 64 → Prop} {q len eof p : Nat} {buf : List UInt8} (s : MachineData)
    (hm : s.dmem =⋆ IMem G q len eof buf) (hbl : buf.length = bufCap) (hlc : len ≤ bufCap)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (h8 : p + 8 ≤ len)
    (Q : MachineState → Prop)
    (KO : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rax = s.regs.rax →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 156⟩)
    (K : Hid <| ∀ s', Keep s s' → s'.regs.rcx = s.regs.rcx → s'.regs.rax = s.regs.rax → IsDigit buf[p + 1]! →
      s'.regs.rsi.toBitVec = BitVec.ofNat 64 (buf[p + 1]!.toNat - 48) →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 96⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf 91⟩ := by
  have hp : p + 1 < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte hm hbl (p + 1) hp
  have hb! : buf[p + 1]! = buf[p + 1]'(by omega) := getElem!_pos buf (p + 1) (by omega)
  generalize buf[p + 1]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  rw [hb!] at K
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.sep_at_eq hF ?_
    kaddr
    rw [hrcx, disp_eq _ (4276576 + 1) (by decide)]
    exact addr_k p 1
  case h_len => exact rfl
  kstep 3
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
    cf_sub32, zf_sub32, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
    BitVec.toNat_setWidth, sw_byte64, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
  by_cases hd : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hd (sub48_32 _ hd.1 (by omega))
  · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact KO.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl


/-- The exits `.Lp_k` of both `PARSE`s: label `e`, `add $k, %rcx; jmp` to `tg`. -/
def ExIx (k e tg : Nat) : Prop :=
  (k = 2 ∧ e = 55 ∧ tg = 73) ∨ (k = 3 ∧ e = 58 ∧ tg = 73) ∨ (k = 4 ∧ e = 61 ∧ tg = 73) ∨
    (k = 5 ∧ e = 64 ∧ tg = 73) ∨ (k = 6 ∧ e = 67 ∧ tg = 73) ∨ (k = 7 ∧ e = 70 ∧ tg = 73) ∨
  (k = 2 ∧ e = 133 ∧ tg = 151) ∨ (k = 3 ∧ e = 136 ∧ tg = 151) ∨ (k = 4 ∧ e = 139 ∧ tg = 151) ∨
    (k = 5 ∧ e = 142 ∧ tg = 151) ∨ (k = 6 ∧ e = 145 ∧ tg = 151) ∨ (k = 7 ∧ e = 148 ∧ tg = 151)

set_option maxHeartbeats 20000000 in
/-- `.Lp_k: add $k, %rcx; jmp` (to `L40ec74` or `L40ed6c`). -/
theorem ne_exit (k e tg : Nat) (hk : ExIx k e tg) (s : MachineData) (p : Nat) (hp : p < 2 ^ 32)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Keep s s' → s'.regs.rax = s.regs.rax → s'.regs.rsi = s.regs.rsi →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 (p + k) →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf tg⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf e⟩ := by
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    sym =>
    kstep 0
    kstep 2
    tactic =>
    refine K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
    simp (config := { zetaDelta := true }) only [hrcx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 4000000 in
/-- `jmp .Lre_old` (54) and `jmp .Lre_done` (132) after seven digits. -/
theorem ne_j7 (n tg : Nat) (hn : (n = 54 ∧ tg = 160) ∨ (n = 132 ∧ tg = 156)) (s : MachineData)
    (Q : MachineState → Prop)
    (K : Hid <| Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf tg⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf n⟩ := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sym => kstep 1; tactic =>
    exact K.out

end
end Track3.SpNvReadE
