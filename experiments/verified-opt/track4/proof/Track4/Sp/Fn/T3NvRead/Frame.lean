import Track4.Sp.Fn.T3NvRead.Prog
import Track4.Sp.Fn.T3NvRead.Math

/-!
# `t3s_nv_read`: parameters, exits and the bound test (any layout)

`nrProg` (79 directives, see `Prog.lean`). The memory at entry is
`IMem (RdG ra R t) pos len eof buf` (`In`). Every state before an exit keeps `Fix t`: all of the
entry's state but `rax`, `rcx`, `rdx` and the flags. The blocks: `nr_entry` (the bound test),
`nr_ws` (`c0` whitespace), `nr_c1`, `nr_dig` (`c_k`, `k = 2..7`), `nr_lea` (`V = 10 V + d`),
`nr_exit` (`inpos = pos + k`, `ret`: `ExitPost`), `nr_j46` and `nr_old` (the jump to the old
`nv_read`: `Old`).
-/

namespace Track3.SpNvRead

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.Sp.IO Track4.Sp.Fn

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- A hidden hypothesis (kept out of `kstep`'s way). -/
structure Hid (p : Prop) : Prop where
  out : p

/-- The entry: the input state and the frame `RdG ra R t` (return cell, no reserved stack, `R`). -/
structure In (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (pos len eof : Nat)
    (buf : List UInt8) : Prop where
  df : t.df = false
  hm : t.dmem =⋆ IMem (RdG ra R t) pos len eof buf
  bl : buf.length = bufCap
  pl : pos ≤ len
  lc : len ≤ bufCap

/-- All of the entry's state but `rax`, `rcx`, `rdx` and the flags. -/
structure Fix (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  df : s.df = t.df
  saved : SavedRegs t s
  dmem : s.dmem = t.dmem
  rom : s.rom = t.rom

/-- At the old `nv_read` `tgt`, in the entry's state up to scratch registers. -/
def Old (t : MachineData) (tgt : Int64) (st : MachineState) : Prop :=
  st.pc = tgt ∧ Fix t st.data

theorem cf_sub64 (x k : BitVec 64) :
    ((x - k).unsigned != x.unsigned - k.unsigned) = decide (x.toNat < k.toNat) := by
  have hx := x.isLt; have hk := k.isLt
  by_cases h : x.toNat < k.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega

theorem zf_sub64 (x k : BitVec 64) :
    (x - k == BitVec.zero 64) = decide (x.toNat = k.toNat) := by
  have hx := x.isLt; have hk := k.isLt
  by_cases h : x.toNat = k.toNat
  · have : x = k := BitVec.eq_of_toNat_eq h
    subst this; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_sub] at this
    omega

theorem add8 (pos : Nat) : BitVec.ofNat 64 pos + 8#64 = BitVec.ofNat 64 (pos + 8) := by
  rw [BitVec.ofNat_add]

theorem disp_eq (d : Int64) (n : Nat) (h : d.toInt = n) : BitVec.ofInt 64 d.toInt = BitVec.ofNat 64 n := by
  rw [h]; rfl

theorem addr_k (pos k : Nat) :
    inbufA + BitVec.ofNat 64 (pos + k) = BitVec.ofNat 64 pos + BitVec.ofNat 64 (4276576 + k) := by
  simp only [BitVec.ofNat_add, show inbufA = BitVec.ofNat 64 4276576 from rfl]
  ac_rfl

theorem sub48 (n : Nat) (h : 48 ≤ n) : BitVec.ofNat 64 n - 48#64 = BitVec.ofNat 64 (n - 48) := by
  rw [show BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 48) + 48#64 by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]; congr 1; omega]
  exact BitVec.add_sub_cancel _ _

theorem imem_front {A B : Mem 64 → Prop} {q len eof : Nat} {buf : List UInt8} {m : Mem 64}
    (h : m =⋆ IMem (A ⋆ B) q len eof buf) : m =⋆ A ⋆ IMem B q len eof buf := by
  unfold IMem at h ⊢; ecancel

theorem imem_back {A B : Mem 64 → Prop} {q len eof : Nat} {buf : List UInt8} {m : Mem 64}
    (h : m =⋆ A ⋆ IMem B q len eof buf) : m =⋆ IMem (A ⋆ B) q len eof buf := by
  unfold IMem at h ⊢; ecancel

theorem c_inpos : BitVec.ofInt 64 (Int64.toInt 4276568) = 4276568#64 := by decide

theorem c8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide

theorem fix_refl (t : MachineData) : Fix t t := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

section
variable [WellFormedLayout nrProg]

set_option maxHeartbeats 4000000 in
/-- `mov inpos, %rcx; lea 8(%rcx), %rax; cmp inlen, %rax; ja .Lr_old`. -/
theorem nr_entry {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat}
    {buf : List UInt8} (hin : In t ra R pos len eof buf) (Q : MachineState → Prop)
    (KO : Hid <| ∀ s, Fix t s → Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 77⟩)
    (K : Hid <| ∀ s, Fix t s → s.regs.rcx.toBitVec = BitVec.ofNat 64 pos → pos + 8 ≤ len →
      Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 4⟩) :
    Eventually (step1 nrProg.toExecutable) Q ⟨t, nrProg.toExecutable.addrOf 0⟩ := by
  have hm := hin.hm
  have hpl := hin.pl
  have hlc := hin.lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    exact IMem.fpos hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    kaddr
    exact IMem.flen hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt_cell8, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, c8, BitVec.ofInt_ofNat,
    cf_sub64, zf_sub64, add8]
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show pos + 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega)]
  by_cases h : pos + 8 ≤ len
  · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ rfl h
  · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact KO.out _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `movzbl inbuf(%rcx), %eax; cmp $10, %rax; jne .Lr_ws` and `.Lr_ws`: whitespace or old. -/
theorem nr_ws {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat}
    {buf : List UInt8} (hin : In t ra R pos len eof buf) (s : MachineData) (hfx : Fix t s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos) (h8 : pos + 8 ≤ len)
    (Q : MachineState → Prop)
    (KO : Hid <| ∀ s, Fix t s → Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 77⟩)
    (K : Hid <| ∀ s, Fix t s → s.regs.rcx.toBitVec = BitVec.ofNat 64 pos → IsSpace buf[pos]! →
      Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 7⟩) :
    Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 4⟩ := by
  have hbl := hin.bl
  have hlc := hin.lc
  have hp : pos < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte (hfx.dmem ▸ hin.hm) hbl pos hp
  have hb! : buf[pos]! = buf[pos]'(by omega) := getElem!_pos buf pos (by omega)
  generalize buf[pos]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.sep_at_eq hF ?_
    kaddr
    rw [hrcx, disp_eq _ (4276576 + 0) (by decide)]
    exact addr_k pos 0
  case h_len => exact rfl
  kstep 2
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
    cf_sub64, zf_sub64, sw_byte64, Nat.shiftRight_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]
  by_cases h10 : b.toNat = 10
  · rw [if_neg (by simp only [h10]; decide)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩ hrcx (by rw [hb!]; exact Or.inr (by omega))
  rw [if_pos (by simp only [h10]; decide)]
  sym => kstep 0; kstep 2; tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    BitVec.ofInt_ofNat, cf_sub64, zf_sub64, Nat.shiftRight_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]
  by_cases h32 : b.toNat = 32
  · rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩ hrcx
      (by rw [hb!]; exact Or.inl (UInt8.toNat_inj.1 h32))
  rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
  sym => kstep 3; tactic =>
  simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    BitVec.ofInt_ofNat, cf_sub64, zf_sub64, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]
  by_cases hws : 9 ≤ b.toNat ∧ b.toNat ≤ 13
  · rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩ hrcx (by rw [hb!]; exact Or.inr hws)
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  sym => kstep 0; tactic =>
  exact KO.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩


set_option maxHeartbeats 4000000 in
/-- `.Lr_old: jmp 0x4016c0`. -/
theorem nr_old {t : MachineData} (s : MachineData) (hfx : Fix t s) (tgt : Int64)
    (htgt : nrProg.toExecutable.addrOf 79 + -50491 = tgt) :
    Eventually (step1 nrProg.toExecutable) (Old t tgt) ⟨s, nrProg.toExecutable.addrOf 77⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  rw [htgt]
  exact .done _ ⟨rfl, hfx⟩

set_option maxHeartbeats 4000000 in
/-- `jmp .Lr_old` after seven digits. -/
theorem nr_j46 {t : MachineData} (s : MachineData) (hfx : Fix t s) (Q : MachineState → Prop)
    (KO : Hid <| ∀ s, Fix t s → Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 77⟩) :
    Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 46⟩ := by
  sym => kstep 1; tactic =>
  exact KO.out _ hfx

set_option maxHeartbeats 4000000 in
/-- `.Lr_go: movzbl inbuf+1(%rcx), %eax; sub $48, %rax; cmp $9, %rax; ja .Lr_old`. -/
theorem nr_c1 {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat}
    {buf : List UInt8} (hin : In t ra R pos len eof buf) (s : MachineData) (hfx : Fix t s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos) (h8 : pos + 8 ≤ len)
    (Q : MachineState → Prop)
    (KO : Hid <| ∀ s, Fix t s → Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 77⟩)
    (K : Hid <| ∀ s, Fix t s → s.regs.rcx.toBitVec = BitVec.ofNat 64 pos → IsDigit buf[pos + 1]! →
      s.regs.rax.toBitVec = BitVec.ofNat 64 (buf[pos + 1]!.toNat - 48) →
      Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 12⟩) :
    Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf 7⟩ := by
  have hbl := hin.bl
  have hlc := hin.lc
  have hp : pos + 1 < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte (hfx.dmem ▸ hin.hm) hbl (pos + 1) hp
  have hb! : buf[pos + 1]! = buf[pos + 1]'(by omega) := getElem!_pos buf (pos + 1) (by omega)
  generalize buf[pos + 1]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  rw [hb!] at K
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.sep_at_eq hF ?_
    kaddr
    rw [hrcx, disp_eq _ (4276576 + 1) (by decide)]
    exact addr_k pos 1
  case h_len => exact rfl
  kstep 3
  tactic =>
  simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
    BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
    cf_sub64, zf_sub64, sw_byte64, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]
  by_cases hd : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact K.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩ hrcx hd (sub48 _ hd.1)
  · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
    sym => kstep 0; tactic =>
    exact KO.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩


/-- The digit reads: `c_k` at `n`, its exit `.Lr_ek` at `e`. -/
def DigIx (k n e : Nat) : Prop :=
  (k = 2 ∧ n = 12 ∧ e = 47) ∨ (k = 3 ∧ n = 18 ∧ e = 51) ∨ (k = 4 ∧ n = 24 ∧ e = 55) ∨
    (k = 5 ∧ n = 30 ∧ e = 59) ∨ (k = 6 ∧ n = 36 ∧ e = 63) ∨ (k = 7 ∧ n = 42 ∧ e = 67)

set_option maxHeartbeats 20000000 in
/-- `movzbl inbuf+k(%rcx), %edx; sub $48, %rdx; cmp $9, %rdx; ja .Lr_ek`. -/
theorem nr_dig {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat}
    {buf : List UInt8} (k n e : Nat) (hk : DigIx k n e) (hin : In t ra R pos len eof buf)
    (s : MachineData) (hfx : Fix t s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos) (h8 : pos + 8 ≤ len)
    (Q : MachineState → Prop)
    (KE : Hid <| ∀ s', Fix t s' → s'.regs.rcx.toBitVec = BitVec.ofNat 64 pos →
      s'.regs.rax = s.regs.rax → ¬ IsDigit buf[pos + k]! →
      Eventually (step1 nrProg.toExecutable) Q ⟨s', nrProg.toExecutable.addrOf e⟩)
    (KD : Hid <| ∀ s', Fix t s' → s'.regs.rcx.toBitVec = BitVec.ofNat 64 pos →
      s'.regs.rax = s.regs.rax → IsDigit buf[pos + k]! →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (buf[pos + k]!.toNat - 48) →
      Eventually (step1 nrProg.toExecutable) Q ⟨s', nrProg.toExecutable.addrOf (n + 4)⟩) :
    Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf n⟩ := by
  have hbl := hin.bl
  have hlc := hin.lc
  have hk7 : 2 ≤ k ∧ k ≤ 7 := by unfold DigIx at hk; omega
  have hp : pos + k < bufCap := by omega
  obtain ⟨F, hF⟩ := IMem.byte (hfx.dmem ▸ hin.hm) hbl (pos + k) hp
  have hb! : buf[pos + k]! = buf[pos + k]'(by omega) := getElem!_pos buf (pos + k) (by omega)
  generalize buf[pos + k]'(by omega) = b at hF hb!
  have hb := b.toNat_lt
  rw [hb!] at KE KD
  rcases hk with ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩ |
    ⟨hk1, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine Track4.Sp.sep_at_eq hF ?_
      kaddr
      rw [hrcx, disp_eq _ (4276576 + k) (by subst hk1; decide)]
      exact addr_k pos k
    case h_len => exact rfl
    kstep 3
    tactic =>
    simp (config := { zetaDelta := true }) only [ofInt8_byte, address_size, ofNat_toNat_bv,
      BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
      cf_sub64, zf_sub64, sw_byte64, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]
    by_cases hd : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · rw [if_neg (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
      sym => kstep 0; tactic =>
      exact KD.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩ hrcx rfl hd (sub48 _ hd.1)
    · rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
      sym => kstep 0; tactic =>
      exact KE.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩ hrcx rfl hd


set_option maxHeartbeats 20000000 in
/-- `leaq (%rax,%rax,4), %rax; leaq (%rdx,%rax,2), %rax`: `V = 10 V + d`. -/
theorem nr_lea {t : MachineData} (n : Nat)
    (hn : n = 16 ∨ n = 22 ∨ n = 28 ∨ n = 34 ∨ n = 40) (s : MachineData) (hfx : Fix t s) (V d : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ s', Fix t s' → s'.regs.rcx = s.regs.rcx →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (10 * V + d) →
      Eventually (step1 nrProg.toExecutable) Q ⟨s', nrProg.toExecutable.addrOf (n + 2)⟩) :
    Eventually (step1 nrProg.toExecutable) Q ⟨s, nrProg.toExecutable.addrOf n⟩ := by
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals
    sym =>
    kstep 2
    tactic =>
    refine K.out _ ⟨hfx.rsp, hfx.df, hfx.saved, hfx.dmem, hfx.rom⟩ rfl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hrax, hrdx, BitVec.ofInt_natCast]
    exact lea10 d V


/-- The exits `.Lr_ek` at `e`. -/
def ExIx (k e : Nat) : Prop :=
  (k = 2 ∧ e = 47) ∨ (k = 3 ∧ e = 51) ∨ (k = 4 ∧ e = 55) ∨ (k = 5 ∧ e = 59) ∨ (k = 6 ∧ e = 63) ∨
    (k = 7 ∧ e = 67)

/-- After an exit's `ret`. -/
def ExitPost (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (q len eof : Nat)
    (buf : List UInt8) (V : Nat) (st : MachineState) : Prop :=
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧ st.data.df = false ∧
    SavedRegs t st.data ∧ st.data.rom = t.rom ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 V ∧
    (st.data.dmem =⋆ IMem (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R))
      q len eof buf) ∧ SameKeys t.dmem st.data.dmem

set_option maxHeartbeats 20000000 in
/-- `.Lr_ek: add $k, %rcx; mov %rcx, inpos; ret`. -/
theorem nr_exit {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat}
    {buf : List UInt8} (k e : Nat) (hk : ExIx k e) (hin : In t ra R pos len eof buf)
    (s : MachineData) (hfx : Fix t s) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 pos) (V : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V) :
    Eventually (step1 nrProg.toExecutable) (ExitPost t ra R (pos + k) len eof buf V)
      ⟨s, nrProg.toExecutable.addrOf e⟩ := by
  have hm := hfx.dmem ▸ hin.hm
  obtain ⟨hm', hsk⟩ := IMem.store_pos hm (pos + k)
  have hret : Mem.storeInt s.dmem (4276568#64) 8 (BitVec.ofNat 64 (pos + k)).toInt =⋆
      Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆
        IMem (Owned 0 (t.regs.rsp.toBitVec - 0#64) ⋆ R) (pos + k) len eof buf := by
    exact imem_front hm'
  rcases hk with ⟨hk1, rfl⟩ | ⟨hk1, rfl⟩ | ⟨hk1, rfl⟩ | ⟨hk1, rfl⟩ | ⟨hk1, rfl⟩ | ⟨hk1, rfl⟩
  all_goals
    sym =>
    kstep 0
    kstep 1
    tactic =>
    rename_i v st
    have hv : v = BitVec.ofNat 64 (pos + k) := by
      simp (config := { zetaDelta := true }) only [hrcx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat_toNat_bv]
      subst hk1; rw [BitVec.ofNat_add]; exact BitVec.add_comm _ _
    clear_value v st
    subst hv
    sym =>
    kstep 1
    case h_mem => tactic =>
      kaddr
      exact IMem.fpos hm
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_bv, BitVec.ofInt_toInt,
      ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofInt_ofNat, Nat.shiftRight_zero,
      BitVec.zero_add, c_inpos]
    sym =>
    kstep 1
    case h_mem => tactic =>
      kaddr
      rw [hfx.rsp]
      exact hret
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine .done _ ⟨?_, ?_, hfx.df.trans hin.df, hfx.saved, hfx.rom, hrax, ?_, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hfx.rsp]
    · exact imem_back (Owned.intro hret (Int.toBytes_length _ _))
    · rw [← hfx.dmem]; exact hsk

end
end Track3.SpNvRead
