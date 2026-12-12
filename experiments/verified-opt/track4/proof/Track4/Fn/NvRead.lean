import Track4.Lib.IO
import Track4.Fn.KStep

/-!
# `nv_read` in the dense image

`nv_read` (chunk 3) with `next_char`, `peek_char` and `end_of_input` inlined: skip whitespace,
an optional sign, then decimal digits, refilling `inbuf` with `read(0, inbuf, INCAP)` whenever it
runs out. From `InState stdin I` with `ReadsAs I x rest`, it returns `x` and leaves `rest`
(`dense_nv_read_spec`); `readsAs_lines` gives `ReadsAs` for input in the format `decimalLines`.

The proof runs the blocks `rd_*` (step1 on chunk 3) between the three `read` system calls
(directives 55, 81 and 112, `dense_sys_read`), with the loops `rdp_ws` (whitespace), `rdp_minus`
(after `'-'`) and `rdp_digits` (digits) by induction on the unread input.

Unreached branches, discharged from `ReadsAs` and `InState`:
* `end_of_input` (`L40184a`, its `flush_out`, `write` to fd 2 and `exit(2)`), from
  - `ineof ≠ 0` at `L401788` / `L4017fa`: then the OS input is empty, but the unread input still
    holds the digits of `x` (`rdp_ws`, `rdp_minus`, via `bk.ee`);
  - `read` returning `≤ 0` at `L4017ab` / `L40181b`: `ReadCount` gives at least one byte when
    input remains (`readCount_pos`);
  - a non-digit after the sign or whitespace (`ja L40184a` at `L4016da`): the next byte is the
    first digit of `x` (`start_dig`; `rd_c26`, `rd_s99` take `IsDigit`);
* `'+'` (`L4017d0` with `ecx = '+'`) and other bytes in the whitespace loop: `rd_b16`'s cases;
* the `EINTR` retries (`cmp $-4`): `read` returns at most `INCAP` bytes (`rd_w82`, `rd_r56_*`,
  `rd_s113`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Fn
open Track4.Dense Track4.IO

/-! ## Helpers (candidates for Lib/IO.lean) -/

theorem take1_drop {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    (bs.drop i).take 1 = [bs[i]] := by
  rw [List.drop_eq_getElem_cons hi]; rfl

/-- Byte `i` of a buffer, with a frame. -/
theorem byte_focus {bs : List UInt8} {a : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (i : Nat) (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64) :
    ∃ G, m =⋆ Eq ([bs[i]].At (a + BitVec.ofNat 64 i)) ⋆ G := by
  have := bytes_focus h i 1 (by omega) hl
  rw [take1_drop hi] at this
  exact ⟨_, this⟩

theorem ofInt8_byte (b : UInt8) : BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  have : Int.ofBytes [b] = ((b.toNat : Nat) : Int) := by simp [Int.ofBytes]
  rw [this, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp

theorem toBytes_ofNat (k : Nat) (n : Nat) :
    Int.toBytes k (BitVec.ofNat (8 * k) n).toInt = Int.toBytes k n := by
  rw [← Int.toBytes_emod k (BitVec.ofNat (8 * k) n).toInt, ← Int.toBytes_emod k (n : Int)]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_bmod, show (2 : Int) ^ (8 * k) = ((2 ^ (8 * k) : Nat) : Int) by
    rw [Int.natCast_pow]; rfl, Int.bmod_emod, BitVec.toNat_ofNat, Int.natCast_emod]
  simp

theorem toNat_zero_of {x : UInt64} (h : x.toBitVec = 0#64) : x.toNat = 0 := by
  rw [toNat_of_toBitVec h]; rfl

theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {Q : α → Prop} {a b : α} (hc : ¬c)
    (h : Q b) : Q (if c then a else b) := by rw [if_neg hc]; exact h

theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {Q : α → Prop} {a b : α} (hc : c)
    (h : Q a) : Q (if c then a else b) := by rw [if_pos hc]; exact h

theorem ite_bool_true {α : Sort _} {c : Bool} {Q : α → Prop} {a b : α} (hc : c = true)
    (h : Q a) : Q (if c = true then a else b) := by rw [if_pos hc]; exact h

theorem ite_bool_false {α : Sort _} {c : Bool} {Q : α → Prop} {a b : α} (hc : c = false)
    (h : Q b) : Q (if c = true then a else b) := by rw [if_neg (by simp [hc])]; exact h

/-! ## The input globals in memory -/

/-- The input globals and buffer, with frame `G`. -/
def IMem (G : Mem 64 → Prop) (pos len eof : Nat) (buf : List UInt8) : Mem 64 → Prop :=
  cell 8 inposA pos ⋆ (cell 8 inlenA len ⋆ (cell 4 ineofA eof ⋆ (Eq (buf.At inbufA) ⋆ G)))

section IMem
variable {G : Mem 64 → Prop} {pos len eof : Nat} {buf : List UInt8} {m : Mem 64}

theorem IMem.fpos (h : m =⋆ IMem G pos len eof buf) :
    m =⋆ cell 8 inposA pos ⋆ (cell 8 inlenA len ⋆ (cell 4 ineofA eof ⋆ (Eq (buf.At inbufA) ⋆ G))) := h

theorem IMem.flen (h : m =⋆ IMem G pos len eof buf) :
    m =⋆ cell 8 inlenA len ⋆ (cell 8 inposA pos ⋆ (cell 4 ineofA eof ⋆ (Eq (buf.At inbufA) ⋆ G))) := by
  unfold IMem at h; ecancel

theorem IMem.feof (h : m =⋆ IMem G pos len eof buf) :
    m =⋆ cell 4 ineofA eof ⋆ (cell 8 inposA pos ⋆ (cell 8 inlenA len ⋆ (Eq (buf.At inbufA) ⋆ G))) := by
  unfold IMem at h; ecancel

theorem IMem.fbuf (h : m =⋆ IMem G pos len eof buf) :
    m =⋆ Eq (buf.At inbufA) ⋆ (cell 8 inposA pos ⋆ (cell 8 inlenA len ⋆ (cell 4 ineofA eof ⋆ G))) := by
  unfold IMem at h; ecancel

theorem IMem.byte (h : m =⋆ IMem G pos len eof buf) (hbl : buf.length = bufCap) (i : Nat)
    (hi : i < bufCap) : ∃ F, m =⋆ Eq ([buf[i]'(by omega)].At (inbufA + BitVec.ofNat 64 i)) ⋆ F :=
  byte_focus (IMem.fbuf h) i (by omega) (by rw [hbl]; decide)

theorem cell_store (k : Nat) {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell k a v ⋆ F) (n : Nat) :
    (Mem.storeInt m a k (BitVec.ofNat (8 * k) n).toInt =⋆ cell k a n ⋆ F) ∧
      SameKeys m (Mem.storeInt m a k (BitVec.ofNat (8 * k) n).toInt) := by
  refine ⟨?_, sameKeys_storeBytes h (by simp [Int.toBytes_length])⟩
  have := Mem.storeInt_sep a k _ F m ⟨h, Int.toBytes_length _ _⟩ (BitVec.ofNat (8 * k) n).toInt
  rw [toBytes_ofNat] at this; exact this

theorem IMem.store_pos (h : m =⋆ IMem G pos len eof buf) (n : Nat) :
    (Mem.storeInt m inposA 8 (BitVec.ofNat 64 n).toInt =⋆ IMem G n len eof buf) ∧
      SameKeys m (Mem.storeInt m inposA 8 (BitVec.ofNat 64 n).toInt) :=
  cell_store 8 (IMem.fpos h) n

theorem IMem.store_len (h : m =⋆ IMem G pos len eof buf) (n : Nat) :
    (Mem.storeInt m inlenA 8 (BitVec.ofNat 64 n).toInt =⋆ IMem G pos n eof buf) ∧
      SameKeys m (Mem.storeInt m inlenA 8 (BitVec.ofNat 64 n).toInt) := by
  obtain ⟨h2, h3⟩ := cell_store 8 (IMem.flen h) n
  refine ⟨?_, h3⟩
  simp only [Nat.reduceMul] at h2
  unfold IMem; ecancel

theorem IMem.store_eof (h : m =⋆ IMem G pos len eof buf) (n : Nat) :
    (Mem.storeInt m ineofA 4 (BitVec.ofNat 32 n).toInt =⋆ IMem G pos len n buf) ∧
      SameKeys m (Mem.storeInt m ineofA 4 (BitVec.ofNat 32 n).toInt) := by
  obtain ⟨h2, h3⟩ := cell_store 4 (IMem.feof h) n
  refine ⟨?_, h3⟩
  simp only [Nat.reduceMul] at h2
  unfold IMem; ecancel

/-- `read` storing `cs` (at most a buffer's worth) at `inbuf`. -/
theorem IMem.store_buf (h : m =⋆ IMem G pos len eof buf) (hbl : buf.length = bufCap)
    (cs : List UInt8) (hcs : cs.length ≤ bufCap) :
    (Mem.storeBytes m inbufA cs =⋆ IMem G pos len eof (cs ++ buf.drop cs.length)) ∧
      SameKeys m (Mem.storeBytes m inbufA cs) := by
  have h1 := bytes_store (IMem.fbuf h) 0 cs (by omega) (by rw [hbl]; decide)
  have h2 := bytes_sameKeys (IMem.fbuf h) 0 cs (by omega) (by rw [hbl]; decide)
  simp only [BitVec.add_zero, List.take_zero, List.nil_append, Nat.zero_add] at h1 h2
  refine ⟨?_, h2⟩
  unfold IMem; ecancel

end IMem

/-! ## The basic blocks -/

/-- What every block keeps: the stack pointer, the direction flag, the callee-saved registers and
the read-only memory. -/
structure RFr (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  df : s.df = false
  saved : SavedRegs t s
  rom : s.rom = t.rom

/-- The `read` arguments `rsi = inbuf`, `edi = 0`, `edx = INCAP`. -/
structure RdArgs (s : MachineData) : Prop where
  rsi : s.regs.rsi.toBitVec = inbufA
  rdi : s.regs.rdi.toBitVec = 0#64
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 bufCap

section blocks
attribute [local instance] chunk003_layout

theorem c3a (k : Nat) (a : Int64) (h : chunk003.toExecutable.addrOf k = a := by decide) :
    chunk003.toExecutable.addrOf k = a := h

variable {t : MachineData} {G : Mem 64 → Prop} {pos len eof : Nat} {buf : List UInt8}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Entry: load `inpos` and `inlen`, set up the `read` arguments. -/
theorem rd_entry (hdf : t.df = false) (hm : t.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 6 ∧ RFr t st.data ∧ RdArgs st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 pos ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 len ∧ st.data.dmem = t.dmem)
      ⟨t, chunk003.toExecutable.addrOf 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 1 0x401677]
    exact IMem.fpos hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 2 0x40167e]
    exact IMem.flen hm
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  rename_i v _
  have hv : v = 0 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  exact .done _ ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ofInt_cell8 pos, ofInt_cell8 len, rfl⟩

theorem sub_eq_zero_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_sub] at this
    omega

/-- What a block keeps of the `read` state: the frame, the `read` arguments and memory. -/
def Keep (t s0 s : MachineData) : Prop := RFr t s ∧ RdArgs s ∧ s.dmem = s0.dmem

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401690: cmp %rax, %r8; je L401788; mov %r8, %rcx; add $1, %r8`: whether the buffer is used
up. -/
theorem rd_w (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (hlen : len ≤ bufCap) (hpl : pos ≤ len)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 pos) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 len) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => Keep t s st.data ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 len ∧
        ((pos = len ∧ st.pc = chunk003.toExecutable.addrOf 74) ∨
        (pos < len ∧ st.pc = chunk003.toExecutable.addrOf 11 ∧
          st.data.regs.rcx.toBitVec = BitVec.ofNat 64 pos ∧
          st.data.regs.r8.toBitVec = BitVec.ofNat 64 (pos + 1))))
      ⟨s, chunk003.toExecutable.addrOf 6⟩ := by
  have hcap : bufCap = 65536 := rfl
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 pos - BitVec.ofNat 64 len := by
    simp (config := { zetaDelta := true }) only [hr8, hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value v; subst hv
  have hz := sub_eq_zero_iff (a := pos) (b := len) (by omega) (by omega)
  by_cases h : pos = len
  · have hz1 : (BitVec.ofNat 64 pos - BitVec.ofNat 64 len == BitVec.zero 64) = true := by
      rw [hz]; exact decide_eq_true h
    simp only [hz1, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl⟩, hrax, Or.inl ⟨h, rfl⟩⟩
  · have hz1 : (BitVec.ofNat 64 pos - BitVec.ofNat 64 len == BitVec.zero 64) = false := by
      rw [hz]; exact decide_eq_false h
    simp only [hz1, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 64 (pos + 1) := by
      simp (config := { zetaDelta := true }) only [hr8, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rw [BitVec.ofNat_add]; exact BitVec.add_comm _ _
    clear_value v; subst hv
    exact .done _ ⟨⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl⟩, hrax,
      Or.inr ⟨by omega, rfl, hr8, rfl⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401788`: not at end of input, so on to `read`. -/
theorem rd_w74 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (hm : s.dmem =⋆ IMem G pos len 0 buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => Keep t s st.data ∧ st.data.regs.rax.toNat = 0 ∧
        st.pc = chunk003.toExecutable.addrOf 81)
      ⟨s, chunk003.toExecutable.addrOf 74⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 76 0x40178e]
    exact IMem.feof hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = 0#32 := rfl
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [show (0#32 == BitVec.zero 32) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  sym => kstep 3; tactic =>
  exact .done _ ⟨⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl⟩, toNat_zero_of hrdi, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After a `read` of `c ≥ 1` bytes at `L4017a0`: record `inlen = c` and take byte 0. -/
theorem rd_w82 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (c : Nat) (hc : 1 ≤ c)
    (hc' : c ≤ bufCap) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hm : s.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => RFr t st.data ∧ RdArgs st.data ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 c ∧
        st.pc = chunk003.toExecutable.addrOf 11 ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 0 ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (0 + 1) ∧
        (st.data.dmem =⋆ IMem G pos c eof buf) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk003.toExecutable.addrOf 82⟩ := by
  have hcap : bufCap = 65536 := rfl
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this; omega
  clear_value v
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value v2; subst hv2
  have h1 : (BitVec.ofNat 64 c == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
  have h2 : (BitVec.ofNat 64 c).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h1, h2]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 87 0x4017bb]
    exact IMem.flen hm
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  obtain ⟨hm', hsk⟩ := IMem.store_len hm c
  rw [← hrax] at hm' hsk
  exact .done _ ⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, hrax, rfl, rfl, rfl, hm', hsk⟩

/-- Decide a branch of a conditional jump from the facts in context. -/
macro "kif" : tactic => `(tactic| first
  | refine ite_bool_true (Q := Kraken.Effects.All _) (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]; omega) ?_
  | refine ite_bool_false (Q := Kraken.Effects.All _) (by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega) ?_)

theorem i64_m9 : BitVec.ofInt 64 (Int64.toInt (-9)) = 0xfffffffffffffff7#64 := by decide

/-- The carry flag of `cmp`. -/
theorem cf_sub (x k : BitVec 32) :
    ((x - k).unsigned != x.unsigned - k.unsigned) = decide (x.toNat < k.toNat) := by
  have hx := x.isLt; have hk := k.isLt
  by_cases h : x.toNat < k.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]
    omega

/-- The zero flag of `cmp`. -/
theorem zf_sub (x k : BitVec 32) :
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

theorem sub_toNat_le (n k : Nat) (hn : n < 2 ^ 32) (hk : k ≤ n) :
    (BitVec.ofNat 32 n - BitVec.ofNat 32 k).toNat = n - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk hn)]
  omega

theorem sub_toNat_lt (n k : Nat) (hk' : k < 2 ^ 32) (hk : n < k) :
    (BitVec.ofNat 32 n - BitVec.ofNat 32 k).toNat = 2 ^ 32 + n - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk',
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem reg32 (x : BitVec 64) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = x.setWidth 32 := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem sub_toNat (n k : Nat) (hn : n < 2 ^ 32) (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 n - BitVec.ofNat 32 k).toNat = (4294967296 - k + n) % 4294967296 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hk]

theorem sw32_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n :=
  BitVec.setWidth_ofNat_of_le (by decide) n

theorem status_eq_z (st : StatusFlags) {z : Bool} (hz : st.zf = z) : st = { st with zf := z } := by
  cases st; simp_all

theorem status_eq (st : StatusFlags) {c z : Bool} (hc : st.cf = c) (hz : st.zf = z) :
    st = { st with cf := c, zf := z } := by
  cases st; simp_all

theorem byte_sw (b : UInt8) (w : Nat) : BitVec.setWidth w b.toBitVec = BitVec.ofNat w b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]

theorem sw_byte64 (b : UInt8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 b.toBitVec) = BitVec.ofNat 64 b.toNat := by
  rw [BitVec.setWidth_setWidth (by decide), byte_sw]

theorem sw_r9 (b : UInt8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 b.toBitVec)))) = BitVec.ofNat 32 b.toNat := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_setWidth_of_le _ (by decide), byte_sw, BitVec.setWidth_eq]

theorem c9 : BitVec.setWidth 32 0xfffffffffffffff7#64 = -9#32 := by decide

theorem sw_r10 (b : UInt8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 b.toBitVec) + 0xfffffffffffffff7#64))) = BitVec.ofNat 32 b.toNat - 9#32 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_add _ _ (by decide),
    BitVec.setWidth_setWidth_of_le _ (by decide), byte_sw, BitVec.sub_eq_add_neg, c9]
  simp only [BitVec.setWidth_eq]

/-- What the byte classification needs: the byte in `ecx`, `r9d` and `r10d = ecx - 9`. -/
def PostB1 (t s : MachineData) (G : Mem 64 → Prop) (p len eof : Nat) (buf : List UInt8) (n : Nat)
    (st : MachineState) : Prop :=
  st.pc = chunk003.toExecutable.addrOf 16 ∧ RFr t st.data ∧ RdArgs st.data ∧
    st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rax = s.regs.rax ∧
    st.data.regs.rcx.toBitVec = BitVec.ofNat 64 n ∧
    st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
    st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 n - 9#32 ∧
    (st.data.dmem =⋆ IMem G (p + 1) len eof buf) ∧ SameKeys s.dmem st.data.dmem

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4016a0: movzbl inbuf(%rcx), %ecx; mov %r8, inpos; lea -9(%rcx), %r10d; mov %ecx, %r9d`. -/
theorem rd_b1 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (q p : Nat) (b : UInt8)
    {F : Mem 64 → Prop}
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (p + 1))
    (hF : s.dmem =⋆ Eq ([b].At (inbufA + BitVec.ofNat 64 p)) ⋆ F)
    (hm : s.dmem =⋆ IMem G q len eof buf) :
    Eventually (step1 chunk003.toExecutable) (PostB1 t s G p len eof buf b.toNat)
      ⟨s, chunk003.toExecutable.addrOf 11⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  obtain ⟨hm', hsk⟩ := IMem.store_pos hm (p + 1)
  rw [← hr8] at hm' hsk
  have hb := b.toNat_lt
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrcx]
    exact BitVec.add_comm _ _
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 14 0x4016ae]
    exact IMem.fpos hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl, rfl, ?_, ?_, ?_, hm', hsk⟩
  all_goals
    dsimp only
    simp only [ofInt8_byte, address_size, ofNat_toNat_bv, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, i64_m9, ofInt_zero64, BitVec.add_zero]
  · exact sw_byte64 b
  · exact sw_r9 b
  · exact sw_r10 b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `cmp $4, %r10d; jbe L401690` on whitespace `'\t'` to `'\r'`. -/
theorem rd_b_ws (s : MachineData) (n : Nat) (hn1 : 9 ≤ n) (hn2 : n ≤ 13)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 n - 9#32) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 6 ∧ st.data = { s with status := st.data.status })
      ⟨s, chunk003.toExecutable.addrOf 16⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hx : (s.regs.r10.toBitVec.setWidth 32).toNat = n - 9 := by
    rw [hr10, sub_toNat_le n 9 (by omega) hn1]
  have hc : st.cf = decide (n - 9 < 4) := by
    simp (config := { zetaDelta := true }) only [cf_sub, reg32, hx]; rfl
  have hz : st.zf = decide (n - 9 = 4) := by
    simp (config := { zetaDelta := true }) only [zf_sub, reg32, hx]; rfl
  rw [status_eq st hc hz]
  sym => kstep 1; tactic =>
  kif
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- The registers other than `rcx`, `r9` to `r11` and the flags, and the memory, are unchanged. -/
def Same (s st : MachineData) : Prop :=
  st.regs.rax = s.regs.rax ∧ st.regs.rsi = s.regs.rsi ∧ st.regs.rdi = s.regs.rdi ∧
    st.regs.rdx = s.regs.rdx ∧ st.regs.rsp = s.regs.rsp ∧ st.regs.r8 = s.regs.r8 ∧
    SavedRegs s st ∧ st.dmem = s.dmem ∧ st.rom = s.rom ∧ st.df = s.df

theorem sw64_ofNat {m : Nat} (h : m < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by omega)]

theorem lea10 (d V : Nat) : BitVec.ofNat 64 d + (BitVec.ofNat 64 V + BitVec.ofNat 64 V * 4#64) * 2#64 =
    BitVec.ofNat 64 (10 * V + d) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]
  congr 1
  conv => lhs; arg 1; arg 1; rw [← BitVec.mul_one (BitVec.ofNat 64 V)]
  rw [← BitVec.mul_add, BitVec.mul_assoc, BitVec.mul_comm]
  rfl

theorem msb_ofNat32 {j : Nat} (hj : j < 2 ^ 31) : (BitVec.ofNat 32 j).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega

theorem signExtend_ofNat32 {j : Nat} (hj : j < 2 ^ 31) :
    (BitVec.ofNat 32 j).signExtend 64 = BitVec.ofNat 64 j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (msb_ofNat32 hj)]
  exact sw64_ofNat (by omega)

theorem ofNat32_toNat_lt {n : Nat} (hn : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `cmp $4, %r10d; jbe L401690; cmp $32, %ecx; je L401690; sub $43, %r9d; and $-3, %r9d; je`:
the classification of a byte that is not `'\t'` to `'\r'`. -/
theorem rd_b16 (s : MachineData) (n : Nat) (hcls : n = 32 ∨ n = 45 ∨ (48 ≤ n ∧ n ≤ 57))
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 n - 9#32) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => (n = 32 ∧ st.pc = chunk003.toExecutable.addrOf 6 ∧
          st.data = { s with status := st.data.status }) ∨
        (n = 45 ∧ st.pc = chunk003.toExecutable.addrOf 91 ∧ Same s st.data ∧
          st.data.regs.rcx = s.regs.rcx) ∨
        (48 ≤ n ∧ n ≤ 57 ∧ st.pc = chunk003.toExecutable.addrOf 26 ∧ Same s st.data ∧
          st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (n - 48) ∧
          st.data.regs.r9.toBitVec.setWidth 32 = 0#32))
      ⟨s, chunk003.toExecutable.addrOf 16⟩ := by
  have hn : n < 256 := by omega
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hx : (s.regs.r10.toBitVec.setWidth 32).toNat = (4294967287 + n) % 4294967296 := by
    rw [hr10]; exact sub_toNat n 9 (by omega) (by omega)
  have hc : st.cf = decide ((4294967287 + n) % 4294967296 < 4) := by
    simp (config := { zetaDelta := true }) only [cf_sub, reg32, hx]; rfl
  have hz : st.zf = decide ((4294967287 + n) % 4294967296 = 4) := by
    simp (config := { zetaDelta := true }) only [zf_sub, reg32, hx]; rfl
  rw [status_eq st hc hz]
  sym => kstep 1; tactic =>
  kif
  sym => kstep 1; tactic =>
  rename_i v1 st1
  have hx1 : (s.regs.rcx.toBitVec.setWidth 32).toNat = n := by
    rw [hrcx, sw32_ofNat, ofNat32_toNat_lt (by omega)]
  have hc1 : st1.cf = decide (n < 32) := by
    simp (config := { zetaDelta := true }) only [cf_sub, reg32, hx1]; rfl
  have hz1 : st1.zf = decide (n = 32) := by
    simp (config := { zetaDelta := true }) only [zf_sub, reg32, hx1]; rfl
  rw [status_eq st1 hc1 hz1]
  sym => kstep 1; tactic =>
  by_cases h32 : n = 32
  · kif
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨h32, rfl, rfl⟩)
  kif
  sym => kstep 2; tactic =>
  rename_i _ _ v3 _
  have hz2 : (v3 == BitVec.zero 32) = decide (n = 45) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr9]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    rcases hcls with h | h | h
    · exact absurd h h32
    · subst h; decide
    · have : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨
        n = 57 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  clear_value v3
  simp only [hz2]
  sym => kstep 1; tactic =>
  by_cases h45 : n = 45
  · refine ite_bool_true (Q := Kraken.Effects.All _) (by simp [h45]) ?_
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr (Or.inl ⟨h45, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl⟩, rfl⟩))
  refine ite_bool_false (Q := Kraken.Effects.All _) (by simp [h45]) ?_
  sym => kstep 3; tactic =>
  rename_i v4 _ v5 _
  have hd : 48 ≤ n ∧ n ≤ 57 := by omega
  have hv4 : v4 = BitVec.ofNat 32 (n - 48) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, hrcx,
      BitVec.setWidth_eq, sw32_ofNat]
    apply BitVec.eq_of_toNat_eq
    rw [sub_toNat n 48 (by omega) (by omega), ofNat32_toNat_lt (by omega)]
    omega
  have hv5 : v5 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v4 v5; subst hv4 hv5
  exact .done _ (Or.inr (Or.inr ⟨hd.1, hd.2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, sw64_ofNat (by omega), rfl⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4016d7: cmp $9, %ecx; ja; xor %r8d, %r8d; …; mov inpos, %rax; jmp L40171a` with a digit. -/
theorem rd_c26 (s : MachineData) (hf : RFr t s) (d i : Nat) (hd : d ≤ 9)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 d) (hm : s.dmem =⋆ IMem G i len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 44 ∧ RFr t st.data ∧ RdArgs st.data ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 d ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 i ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.dmem = s.dmem)
      ⟨s, chunk003.toExecutable.addrOf 26⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hx : (s.regs.rcx.toBitVec.setWidth 32).toNat = d := by
    rw [hrcx, sw32_ofNat, ofNat32_toNat_lt (by omega)]
  have hc : st.cf = decide (d < 9) := by
    simp (config := { zetaDelta := true }) only [cf_sub, reg32, hx]; rfl
  have hz : st.zf = decide (d = 9) := by
    simp (config := { zetaDelta := true }) only [zf_sub, reg32, hx]; rfl
  rw [status_eq st hc hz]
  sym => kstep 1; tactic =>
  kif
  sym =>
  kstep 4
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 33 0x4016f6]
    exact IMem.fpos hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i x8 _ x7 _
  have h8 : x8 = 0#32 := by simp (config := { zetaDelta := true })
  have h7 : x7 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value x8 x7; subst h8 h7
  exact .done _ ⟨rfl, ⟨hrsp, hdf, hsv, hrom⟩, ⟨rfl, rfl, rfl⟩, hrcx, rfl, ofInt_cell8 i, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40171a: lea (%r8,%r8,4), %r8; movslq %ecx, %rcx; cmp %rax, inlen; lea (%rcx,%r8,2), %r8;
jne L401700`: add the digit and check for more input. -/
theorem rd_d44 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (d V q : Nat) (hd : d ≤ 9)
    (hq : q ≤ len) (hlen : len ≤ bufCap)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 d) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 V)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q) (hm : s.dmem =⋆ IMem G q len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => ((q ≠ len ∧ st.pc = chunk003.toExecutable.addrOf 35) ∨
          (q = len ∧ st.pc = chunk003.toExecutable.addrOf 49)) ∧ Keep t s st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (10 * V + d) ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r9 = s.regs.r9)
      ⟨s, chunk003.toExecutable.addrOf 44⟩ := by
  have hcap : bufCap = 65536 := rfl
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 47 0x401728]
    exact IMem.flen hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = decide (len = q) := by
    simp (config := { zetaDelta := true }) only [hrax, ofInt_cell8, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact sub_eq_zero_iff (by omega) (by omega)
  clear_value v
  simp only [hv]
  have h8 : ∀ x : UInt64, x.toBitVec =
      BitVec.ofNat 64 (BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rcx.toNat)).toNat +
      BitVec.ofInt 64 ((BitVec.ofNat 64
      (s.regs.r8.toBitVec + BitVec.ofInt 64 (s.regs.r8.toBitVec.toInt * ↑4) +
        BitVec.ofInt 64 (Int64.toInt 0)).toNat).toInt * ↑2) + BitVec.ofInt 64 (Int64.toInt 0) →
      x.toBitVec = BitVec.ofNat 64 (10 * V + d) := by
    intro x hx
    rw [hx]
    simp only [ofNat_toNat_bv, ofInt_toInt_mul, ofInt_disp_zero, BitVec.add_zero, hr8,
      ofNat32_toNat, hrcx, sw32_ofNat, signExtend_ofNat32 (show d < 2 ^ 31 by omega)]
    exact lea10 d V
  by_cases hql : q = len
  · refine ite_bool_false (Q := Kraken.Effects.All _) (by simp [hql]) ?_
    sym => kstep 0; tactic =>
    refine .done _ ⟨Or.inr ⟨hql, rfl⟩, ⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl⟩, h8 _ ?_,
      rfl, rfl⟩
    rfl
  · refine ite_bool_true (Q := Kraken.Effects.All _) (by simp; omega) ?_
    sym => kstep 0; tactic =>
    refine .done _ ⟨Or.inl ⟨hql, rfl⟩, ⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl⟩, h8 _ ?_,
      rfl, rfl⟩
    rfl

theorem sw3264 (z : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 z) = z := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem sub48 {n : Nat} (h1 : 48 ≤ n) (h2 : n < 256) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n - 48#32) = BitVec.ofNat 64 (n - 48) := by
  have : BitVec.ofNat 32 n - 48#32 = BitVec.ofNat 32 (n - 48) := by
    apply BitVec.eq_of_toNat_eq
    rw [sub_toNat n 48 (by omega) (by omega), ofNat32_toNat_lt (by omega)]
    omega
  rw [this, sw64_ofNat (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401700: movzbl inbuf(%rax), %ecx; sub $48, %ecx; cmp $9, %ecx; ja L401773`: peek at byte `q`. -/
theorem rd_d35 (s : MachineData) (q : Nat) (b : UInt8) {F : Mem 64 → Prop}
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q)
    (hF : s.dmem =⋆ Eq ([b].At (inbufA + BitVec.ofNat 64 q)) ⋆ F) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => ((IsDigit b ∧ st.pc = chunk003.toExecutable.addrOf 40 ∧
          st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (b.toNat - 48)) ∨
          (¬ IsDigit b ∧ st.pc = chunk003.toExecutable.addrOf 67)) ∧ Same s st.data ∧
        st.data.regs.r9 = s.regs.r9)
      ⟨s, chunk003.toExecutable.addrOf 35⟩ := by
  have hb := b.toNat_lt
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax]
    exact BitVec.add_comm _ _
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v st
  have hy := sub_toNat b.toNat 48 (by omega) (by omega)
  have hc : st.cf = decide ((4294967248 + b.toNat) % 4294967296 < 9) := by
    simp (config := { zetaDelta := true }) only [cf_sub, ofInt8_byte, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, sw3264, byte_sw, hy]; rfl
  have hz : st.zf = decide ((4294967248 + b.toNat) % 4294967296 = 9) := by
    simp (config := { zetaDelta := true }) only [zf_sub, ofInt8_byte, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, sw3264, byte_sw, hy]; rfl
  rw [status_eq st hc hz]
  sym => kstep 1; tactic =>
  by_cases hd : IsDigit b
  · have hd' := hd; unfold IsDigit at hd'
    kif
    sym => kstep 0; tactic =>
    refine .done _ ⟨Or.inl ⟨hd, rfl, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl⟩, rfl⟩
    simp (config := { zetaDelta := true }) only [ofInt8_byte, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw3264, byte_sw]
    exact sub48 hd'.1 hb
  · have hd' := hd; unfold IsDigit at hd'
    kif
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inr ⟨hd, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl⟩, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40170f: add $1, %rax; mov %rax, inpos`: take the digit. -/
theorem rd_d40 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (q : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q) (hm : s.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 44 ∧ RFr t st.data ∧ RdArgs st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (q + 1) ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        (st.data.dmem =⋆ IMem G (q + 1) len eof buf) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk003.toExecutable.addrOf 40⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  obtain ⟨hm', hsk⟩ := IMem.store_pos hm (q + 1)
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (q + 1) := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [BitVec.ofNat_add]; exact BitVec.add_comm _ _
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 43 0x40171a]
    exact IMem.fpos hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [ofNat_toNat_bv]
  exact .done _ ⟨rfl, ⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl, rfl, rfl, rfl, hm', hsk⟩

/-- What survives to the end of `nv_read`: the frame, the `read` arguments, the value and sign
being read, and memory. -/
def KeepV (t s0 s : MachineData) : Prop :=
  RFr t s ∧ RdArgs s ∧ s.regs.r8 = s0.regs.r8 ∧ s.regs.r9 = s0.regs.r9 ∧ s.dmem = s0.dmem

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `mov ineof, %eax; test %eax, %eax; jne L401773; …; mov %rdi, %rax`: at the end of the buffer,
read more unless at end of input. -/
theorem rd_d49 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (he : eof ≤ 1)
    (hm : s.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => ((eof = 0 ∧ st.pc = chunk003.toExecutable.addrOf 55 ∧ st.data.regs.rax.toNat = 0) ∨
          (eof = 1 ∧ st.pc = chunk003.toExecutable.addrOf 67)) ∧ KeepV t s st.data)
      ⟨s, chunk003.toExecutable.addrOf 49⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  have he' : eof = 0 ∨ eof = 1 := by omega
  rcases he' with rfl | rfl
  · sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c3a 50 0x401734]
      exact IMem.feof hm
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    rename_i v _
    have hv : v = 0#32 := rfl
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    simp only [show (0#32 == BitVec.zero 32) = true from rfl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    sym => kstep 3; tactic =>
    exact .done _ ⟨Or.inl ⟨trivial, rfl, toNat_zero_of hrdi⟩, ⟨hrsp, hdf, hsv, hrom⟩,
      ⟨hrsi, hrdi, hrdx⟩, rfl, rfl, rfl⟩
  · sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c3a 50 0x401734]
      exact IMem.feof hm
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    rename_i v _
    have hv : v = 1#32 := rfl
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    simp only [show (1#32 == BitVec.zero 32) = false from rfl, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inr ⟨trivial, rfl⟩, ⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After a `read` at `L401740` that returned 0: record end of input. -/
theorem rd_r56_zero (s : MachineData) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 0)
    (hm : s.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 67 ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.rsp = s.regs.rsp ∧
        SavedRegs s st.data ∧ st.data.rom = s.rom ∧ st.data.df = s.df ∧
        (st.data.dmem =⋆ IMem G pos len 1 buf) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk003.toExecutable.addrOf 56⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rfl
  clear_value v
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 64 0 := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value v2; subst hv2
  simp only [show (BitVec.ofNat 64 0 == BitVec.zero 64) = true from rfl,
    show (BitVec.ofNat 64 0).msb = false from rfl]
  sym => kstep 1; tactic =>
  simp only [ite_True']
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 123 0x40183b]
    exact IMem.feof hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  obtain ⟨hm', hsk⟩ := IMem.store_eof hm 1
  rw [show (BitVec.ofNat 32 1).toInt = 1 from rfl] at hm' hsk
  exact .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hm', hsk⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After a `read` at `L401740` of `c ≥ 1` bytes: record `inlen = c`, `inpos = 0` and peek at
byte 0. -/
theorem rd_r56_pos (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (c : Nat) (hc : 1 ≤ c)
    (hc' : c ≤ bufCap) (hbl : buf.length = bufCap) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hm : s.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => ((IsDigit (buf[0]'(by omega)) ∧ st.pc = chunk003.toExecutable.addrOf 40 ∧
          st.data.regs.rcx.toBitVec = BitVec.ofNat 64 ((buf[0]'(by omega)).toNat - 48)) ∨
          (¬ IsDigit (buf[0]'(by omega)) ∧ st.pc = chunk003.toExecutable.addrOf 67)) ∧
        RFr t st.data ∧ RdArgs st.data ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 0 ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        (st.data.dmem =⋆ IMem G 0 c eof buf) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk003.toExecutable.addrOf 56⟩ := by
  have hcap : bufCap = 65536 := rfl
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  obtain ⟨hm1, hsk1⟩ := IMem.store_len hm c
  rw [← hrax] at hm1 hsk1
  obtain ⟨hm2, hsk2⟩ := IMem.store_pos hm1 0
  rw [show BitVec.ofNat 64 0 = s.regs.rdi.toBitVec from hrdi.symm] at hm2 hsk2
  obtain ⟨F, hF⟩ := IMem.byte hm1 hbl 0 (by omega)
  generalize hb : buf[0]'(by omega) = b at hF
  have hbn := b.toNat_lt
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this; omega
  clear_value v
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value v2; subst hv2
  have h1 : (BitVec.ofNat 64 c == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
  have h2 : (BitVec.ofNat 64 c).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h1, h2]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 61 0x40175b]
    exact IMem.flen hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i x0 _
  have hx0 : x0 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value x0; subst hx0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rfl
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 64 0x40176b]
    exact IMem.fpos hm1
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i v st
  have hy := sub_toNat b.toNat 48 (by omega) (by omega)
  have hc : st.cf = decide ((4294967248 + b.toNat) % 4294967296 < 9) := by
    simp (config := { zetaDelta := true }) only [cf_sub, ofInt8_byte, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, sw3264, byte_sw, hy]; rfl
  have hz : st.zf = decide ((4294967248 + b.toNat) % 4294967296 = 9) := by
    simp (config := { zetaDelta := true }) only [zf_sub, ofInt8_byte, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, sw3264, byte_sw, hy]; rfl
  rw [status_eq st hc hz]
  sym => kstep 1; tactic =>
  by_cases hd : IsDigit b
  · have hd' := hd; unfold IsDigit at hd'
    kif
    sym => kstep 0; tactic =>
    refine .done _ ⟨Or.inl ⟨hd, rfl, ?_⟩, ⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl, rfl, rfl,
      hm2, sameKeys_trans hsk1 hsk2⟩
    simp (config := { zetaDelta := true }) only [ofInt8_byte, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw3264, byte_sw]
    exact sub48 hd'.1 hbn
  · have hd' := hd; unfold IsDigit at hd'
    kif
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inr ⟨hd, rfl⟩, ⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl, rfl, rfl,
      hm2, sameKeys_trans hsk1 hsk2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401773: mov %r8, %rax; neg %rax; test %r9d, %r9d; cmove %r8, %rax; ret`. -/
theorem rd_done (s : MachineData) (hf : RFr t s) (R' : Mem 64 → Prop) (ra : Int64) (N : Nat)
    (neg : Bool) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 N)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = if neg then 1#32 else 0#32)
    (hm : s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R')) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 R' ra t st.data ∧
        st.data.regs.rax.toBitVec = (if neg then -BitVec.ofNat 64 N else BitVec.ofNat 64 N) ∧
        st.data.rom = t.rom ∧ st.data.dmem = s.dmem)
      ⟨s, chunk003.toExecutable.addrOf 67⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  have hm' : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ R') := by rw [hrsp]; exact hm
  sym =>
  kstep 4
  tactic =>
  rename_i x _ y _
  have hx : x = -BitVec.ofNat 64 N := by
    simp (config := { zetaDelta := true }) only [hr8, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hy : y = s.regs.r9.toBitVec.setWidth 32 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.and_self, BitVec.setWidth_eq, reg32]
  clear_value x y; subst hx hy
  rw [hr9]
  cases neg
  · simp only [show ((0#32 : BitVec 32) == BitVec.zero 32) = true from rfl, Bool.false_eq_true,
      ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, hsv, ?_⟩, ?_, hrom, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · exact Owned.intro hm (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr8, ↓reduceIte, Bool.false_eq_true]
  · simp only [show ((1#32 : BitVec 32) == BitVec.zero 32) = false from rfl, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, hsv, ?_⟩, ?_, hrom, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · exact Owned.intro hm (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr8, ↓reduceIte, Bool.false_eq_true]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4017d0: xor %r9d, %r9d; cmp $45, %ecx; sete %r9b; cmp %rax, %r8; je L4017fa`: after `'-'`. -/
theorem rd_s91 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (p : Nat) (hp : p + 1 ≤ len)
    (hlen : len ≤ bufCap)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 45)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (p + 1))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 len) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => Keep t s st.data ∧ st.data.regs.r9.toBitVec.setWidth 32 = 1#32 ∧
        ((p + 1 = len ∧ st.pc = chunk003.toExecutable.addrOf 103) ∨
         (p + 1 < len ∧ st.pc = chunk003.toExecutable.addrOf 99 ∧
          st.data.regs.r8.toBitVec = BitVec.ofNat 64 (p + 1) ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 (p + 1 + 1))))
      ⟨s, chunk003.toExecutable.addrOf 91⟩ := by
  have hcap : bufCap = 65536 := rfl
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  sym =>
  kstep 3
  tactic =>
  rename_i x _ v st
  have hx : x = 0#32 := by simp (config := { zetaDelta := true })
  have hz : st.zf = true := by
    simp (config := { zetaDelta := true }) only [zf_sub, reg32, hrcx, sw32_ofNat]; rfl
  clear_value x; subst hx
  rw [status_eq_z st hz]
  sym => kstep 2; tactic =>
  rename_i v2 st2
  have hz2 : st2.zf = decide (p + 1 = len) := by
    simp (config := { zetaDelta := true }) only [hr8, hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact sub_eq_zero_iff (by omega) (by omega)
  rw [status_eq_z st2 hz2]
  sym => kstep 1; tactic =>
  by_cases h : p + 1 = len
  · refine ite_bool_true (Q := Kraken.Effects.All _) (by simp [h]) ?_
    sym => kstep 0; tactic =>
    exact .done _ ⟨⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl⟩, rfl, Or.inl ⟨h, rfl⟩⟩
  · refine ite_bool_false (Q := Kraken.Effects.All _) (by simp [h]) ?_
    sym => kstep 2; tactic =>
    refine .done _ ⟨⟨⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, rfl⟩, rfl,
      Or.inr ⟨by omega, rfl, hr8, ?_⟩⟩
    show BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.r8.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = _
    simp only [ofNat_toNat_bv, BitVec.ofInt_toInt, BitVec.setWidth_eq, hr8]
    rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero, BitVec.ofNat_add (p + 1) 1, ← hr8]
    congr 1; exact BitVec.eq_of_toNat_eq (by simp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4017e3: movzbl inbuf(%r8), %ecx; mov %rax, inpos; sub $48, %ecx; jmp L4016d7`: the digit
after `'-'`. -/
theorem rd_s99 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (q : Nat) (b : UInt8)
    {F : Mem 64 → Prop} (hd : IsDigit b)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 q) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (q + 1))
    (hF : s.dmem =⋆ Eq ([b].At (inbufA + BitVec.ofNat 64 q)) ⋆ F)
    (hm : s.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 26 ∧ RFr t st.data ∧ RdArgs st.data ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (b.toNat - 48) ∧
        st.data.regs.r9 = s.regs.r9 ∧
        (st.data.dmem =⋆ IMem G (q + 1) len eof buf) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk003.toExecutable.addrOf 99⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  obtain ⟨hm', hsk⟩ := IMem.store_pos hm (q + 1)
  rw [← hrax] at hm' hsk
  have hb := b.toNat_lt
  have hd' := hd; unfold IsDigit at hd'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hr8]
    exact BitVec.add_comm _ _
  case h_len => exact rfl
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 101 0x4017f2]
    exact IMem.fpos hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, ?_, rfl, hm', hsk⟩
  simp (config := { zetaDelta := true }) only [ofInt8_byte, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, sw3264, byte_sw]
  exact sub48 hd'.1 hb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4017fa`: after `'-'` at the end of the buffer and not at end of input, on to `read`. -/
theorem rd_s103 (s : MachineData) (hf : RFr t s) (hm : s.dmem =⋆ IMem G pos len 0 buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 112 ∧ RFr t st.data ∧ RdArgs st.data ∧
        st.data.regs.rax.toNat = 0 ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.dmem = s.dmem)
      ⟨s, chunk003.toExecutable.addrOf 103⟩ := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 105 0x401800]
    exact IMem.feof hm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = 0#32 := rfl
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [show (0#32 == BitVec.zero 32) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  sym => kstep 5; tactic =>
  rename_i x _
  have hx : x = 0#32 := by simp (config := { zetaDelta := true })
  clear_value x; subst hx
  exact .done _ ⟨rfl, ⟨hrsp, hdf, hsv, hrom⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After a `read` of `c ≥ 1` bytes at `L401810`: record `inlen = c` and take byte 0. -/
theorem rd_s113 (s : MachineData) (hf : RFr t s) (ha : RdArgs s) (c : Nat) (hc : 1 ≤ c)
    (hc' : c ≤ bufCap) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hm : s.dmem =⋆ IMem G pos len eof buf) :
    Eventually (step1 chunk003.toExecutable)
      (fun st => st.pc = chunk003.toExecutable.addrOf 99 ∧ RFr t st.data ∧ RdArgs st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (0 + 1) ∧ st.data.regs.r9 = s.regs.r9 ∧
        (st.data.dmem =⋆ IMem G pos c eof buf) ∧ SameKeys s.dmem st.data.dmem)
      ⟨s, chunk003.toExecutable.addrOf 113⟩ := by
  have hcap : bufCap = 65536 := rfl
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this; omega
  clear_value v
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value v2; subst hv2
  have h1 : (BitVec.ofNat 64 c == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
  have h2 : (BitVec.ofNat 64 c).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h1, h2]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c3a 118 0x401827]
    exact IMem.flen hm
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  obtain ⟨hm', hsk⟩ := IMem.store_len hm c
  rw [← hrax] at hm' hsk
  refine .done _ ⟨rfl, ⟨hrsp, hdf, hsv, hrom⟩, ⟨hrsi, hrdi, hrdx⟩, ?_, ?_, rfl, hm', hsk⟩
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

end blocks

/-! ## Decimal numerals -/

/-- The value of decimal digits `ds` read after the value `V`. -/
def digVal (V : Nat) (ds : List UInt8) : Nat := ds.foldl (fun V b => 10 * V + (b.toNat - 48)) V

/-- The digits of `n`, as bytes. -/
def digitsOf (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map (fun c => c.toNat.toUInt8)

theorem decimal_eq (x : Int) : decimal x = (if x < 0 then [45] else []) ++ digitsOf x.natAbs := rfl

theorem digitChar_byte : ∀ d, d < 10 → ((Nat.digitChar d).toNat.toUInt8).toNat = 48 + d := by
  decide

theorem digitsOf_spec (n : Nat) :
    digitsOf n ≠ [] ∧ (∀ b ∈ digitsOf n, IsDigit b) ∧ digVal 0 (digitsOf n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  by_cases hn : n < 10
  · have h := digitChar_byte n hn
    simp only [digitsOf, Nat.toDigits_of_lt_base hn, List.map_cons, List.map_nil]
    refine ⟨by simp, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; unfold IsDigit; omega
    · simp only [digVal, List.foldl_cons, List.foldl_nil]; omega
  · have h := digitChar_byte (n % 10) (Nat.mod_lt _ (by decide))
    obtain ⟨_, ih2, ih3⟩ := ih (n / 10) (by omega)
    simp only [digitsOf, Nat.toDigits_of_base_le (by decide : 1 < 10) (by omega : 10 ≤ n),
      List.map_append, List.map_cons, List.map_nil] at ih2 ih3 ⊢
    refine ⟨by simp, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact ih2 b hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; unfold IsDigit; omega
    · simp only [digVal, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih3 ⊢
      rw [ih3, h]; omega

theorem digVal_cons (V : Nat) (b : UInt8) (ds : List UInt8) :
    digVal V (b :: ds) = digVal (10 * V + (b.toNat - 48)) ds := by
  simp only [digVal, List.foldl_cons]

theorem not_digit_45 : ¬ IsDigit 45 := by unfold IsDigit; decide
theorem not_space_45 : ¬ IsSpace 45 := by unfold IsSpace; decide
theorem not_space_of_digit {b : UInt8} (h : IsDigit b) : ¬ IsSpace b := by
  unfold IsDigit at h; unfold IsSpace; intro h'
  rcases h' with h' | h'
  · subst h'; simp at h
  · omega

/-- The result register: `-N` or `N` as `x`. -/
theorem neg_result (x : Int) :
    (if decide (x < 0) = true then -BitVec.ofNat 64 x.natAbs else BitVec.ofNat 64 x.natAbs) =
      BitVec.ofInt 64 x := by
  by_cases h : x < 0
  · simp only [h, decide_true, ↓reduceIte]
    have : x = -((x.natAbs : Nat) : Int) := by omega
    conv => rhs; rw [this]
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have : x = ((x.natAbs : Nat) : Int) := by omega
    conv => rhs; rw [this]
    rw [BitVec.ofInt_natCast]

/-! ## The unread input -/

theorem view_cons {buf : List UInt8} {q len : Nat} (hq : q < len) (hl : len ≤ buf.length)
    (st : List UInt8) :
    (buf.drop q).take (len - q) ++ st =
      buf[q]'(by omega) :: ((buf.drop (q + 1)).take (len - (q + 1)) ++ st) := by
  rw [List.drop_eq_getElem_cons (by omega), show len - q = (len - (q + 1)) + 1 by omega,
    List.take_succ_cons]; rfl

theorem view_end (buf : List UInt8) (q : Nat) (st : List UInt8) :
    (buf.drop q).take (q - q) ++ st = st := by simp

theorem view_read (buf st : List UInt8) (c : Nat) (hc : c ≤ st.length) :
    ((st.take c ++ buf.drop (st.take c).length).drop 0).take (c - 0) ++ st.drop c = st := by
  have : (st.take c).length = c := by simp; omega
  rw [List.drop_zero, Nat.sub_zero, List.take_append_of_le_length (by omega), List.take_of_length_le
    (by omega), List.take_append_drop]

theorem read_len (buf st : List UInt8) (c : Nat) (hc : c ≤ st.length) (hbl : buf.length = bufCap)
    (hc' : c ≤ bufCap) : (st.take c ++ buf.drop (st.take c).length).length = bufCap := by
  simp; omega

/-! ## Running chunk 3 in the process -/

section proc
attribute [local instance] chunk003_layout

theorem run003 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (hk : k ≤ 185)
    (h : Eventually (step1 chunk003.toExecutable) Q ⟨s, chunk003.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step denseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, denseProg.toExecutable.addrOf (431 + k)⟩, os, none⟩ := by
  rw [← chunk003_addrOf' k hk]
  exact lift (by rw [denseImage_exe]; exact chunk003_eventually' h) hQ

theorem pc003 {k : Nat} (hk : k ≤ 185) {m : MachineState} (h : m.pc = chunk003.toExecutable.addrOf k) :
    m = ⟨m.data, denseProg.toExecutable.addrOf (431 + k)⟩ := by
  rw [← chunk003_addrOf' k hk, ← h]

set_option maxRecDepth 100000 in
theorem rdC_sys (k : Nat) (hk : k = 55 ∨ k = 81 ∨ k = 112) : denseProg[431 + k]? = some syscallD := by
  have h3 := chunk003_off
  rcases hk with rfl | rfl | rfl
  · have := denseProg_getElem? 3 (by decide) 55 (by decide)
    rw [h3] at this; rw [this]; decide
  · have := denseProg_getElem? 3 (by decide) 81 (by decide)
    rw [h3] at this; rw [this]; decide
  · have := denseProg_getElem? 3 (by decide) 112 (by decide)
    rw [h3] at this; rw [this]; decide

end proc

/-- The state after a `read`. -/
abbrev afterRead (s : MachineData) (rcx r11 : BitVec 64) (c : Nat) (st : List UInt8) : MachineData :=
  { s with regs := sysRegs s.regs rcx r11 (BitVec.ofNat 64 c), dmem := s.dmem.storeBytes inbufA (st.take c) }

theorem afterRead_rfr {t s : MachineData} (hf : RFr t s) (rcx r11 : BitVec 64) (c : Nat)
    (st : List UInt8) : RFr t (afterRead s rcx r11 c st) := by
  obtain ⟨hrsp, hdf, hsv, hrom⟩ := hf
  exact ⟨by simp [sysRegs, Reg64s.set64, hrsp], hdf, hsv, hrom⟩

theorem afterRead_args {s : MachineData} (ha : RdArgs s) (rcx r11 : BitVec 64) (c : Nat)
    (st : List UInt8) : RdArgs (afterRead s rcx r11 c st) := by
  obtain ⟨hrsi, hrdi, hrdx⟩ := ha
  exact ⟨by simpa [sysRegs, Reg64s.set64] using hrsi, by simpa [sysRegs, Reg64s.set64] using hrdi,
    by simpa [sysRegs, Reg64s.set64] using hrdx⟩

theorem afterRead_regs (s : MachineData) (rcx r11 : BitVec 64) (c : Nat) (st : List UInt8) :
    (afterRead s rcx r11 c st).regs.r8 = s.regs.r8 ∧ (afterRead s rcx r11 c st).regs.r9 = s.regs.r9 ∧
      (afterRead s rcx r11 c st).regs.rax.toBitVec = BitVec.ofNat 64 c := by
  simp [sysRegs, Reg64s.set64]

/-- How many bytes a `read(0, inbuf, INCAP)` returns, when there is input left. -/
theorem readCount_pos {st : List UInt8} {c : Nat} (h : ReadCount st.length bufCap c) (hst : st ≠ []) :
    1 ≤ c ∧ c ≤ bufCap ∧ c ≤ st.length := by
  have : st.length ≠ 0 := by simpa using hst
  have hcap : bufCap = 65536 := rfl
  unfold ReadCount at h
  split at h <;> omega

theorem readCount_le {st : List UInt8} {c : Nat} (h : ReadCount st.length bufCap c) :
    c ≤ bufCap ∧ c ≤ st.length ∧ (c = 0 → st = []) := by
  have hcap : bufCap = 65536 := rfl
  unfold ReadCount at h
  split at h
  · exact ⟨by omega, by omega, fun _ => List.eq_nil_of_length_eq_zero (by omega)⟩
  · exact ⟨by omega, by omega, fun _ => List.eq_nil_of_length_eq_zero (by omega)⟩

/-! ## The contract's conclusion -/

/-- `nv_read`'s frame: the return address and the caller's memory `R`. -/
abbrev RdG (ra : Int64) (R : Mem 64 → Prop) (t : MachineData) : Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R)

/-- What `nv_read` guarantees when it returns: no output, the rest of the input `rest` unread,
the number `x` in `rax`, the read-only memory and the addresses of memory unchanged. -/
def NvReadPost (R : Mem 64 → Prop) (rest : List UInt8) (x : Int) (ra : Int64) (os : OS)
    (t : MachineData) (os' : OS) (s : MachineData) : Prop :=
  os'.out = os.out ∧ SysV.Ret 0 (InState os'.stdin rest ⋆ R) ra t s ∧
    s.regs.rax.toBitVec = BitVec.ofInt 64 x ∧ s.rom = t.rom ∧ SameKeys t.dmem s.dmem

/-- The goal of every block of the proof. -/
def RdGoal (R : Mem 64 → Prop) (rest : List UInt8) (x : Int) (ra : Int64) (os0 : OS)
    (t : MachineData) : Proc → Prop :=
  fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ NvReadPost R rest x ra os0 t σ.os σ.m.data

/-- The bookkeeping every state of `nv_read` keeps. -/
structure Bk (t : MachineData) (os0 os : OS) (s : MachineData) (len eof : Nat) (buf : List UInt8) :
    Prop where
  rf : RFr t s
  bl : buf.length = bufCap
  lc : len ≤ bufCap
  e1 : eof ≤ 1
  ee : eof ≠ 0 → os.stdin = []
  keys : SameKeys t.dmem s.dmem
  out : os.out = os0.out

section proc
attribute [local instance] chunk003_layout
variable {R : Mem 64 → Prop} {rest : List UInt8} {x : Int} {ra : Int64} {os0 : OS} {t : MachineData}

/-- `L401773` to the `ret`. -/
theorem rdp_done {s : MachineData} {os : OS} {q len eof : Nat} {buf : List UInt8}
    (bk : Bk t os0 os s len eof buf) (hq : q ≤ len) (hm : s.dmem =⋆ IMem (RdG ra R t) q len eof buf)
    (hv : (buf.drop q).take (len - q) ++ os.stdin = rest)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 x.natAbs)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = if decide (x < 0) then 1#32 else 0#32) :
    Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
      ⟨⟨s, denseProg.toExecutable.addrOf (431 + 67)⟩, os, none⟩ := by
  have h1 : s.dmem =⋆ cell 8 inposA q ⋆ cell 8 inlenA len ⋆ cell 4 ineofA eof ⋆
      Eq (buf.At inbufA) ⋆ RdG ra R t := by unfold IMem at hm; ecancel
  have h2 := InState.intro q len eof buf bk.bl hq bk.lc bk.e1 bk.ee hv h1
  have h3 : s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (InState os.stdin rest ⋆ R)) := by
    simp only [RdG] at h2; ecancel
  refine run003 (by omega) (rd_done s bk.rf _ ra x.natAbs (decide (x < 0)) hr8 hr9 h3) ?_
  rintro m ⟨hpc, hret, hrax, hrom, hdm⟩
  refine .done _ ⟨rfl, hpc, bk.out, hret, ?_, hrom, ?_⟩
  · rw [hrax, neg_result]
  · rw [hdm]; exact bk.keys

end proc

/-! ## Reading the digits -/

/-- The unread input `L`, with `W` the value of the digits read so far: more digits `ds`, then
`rest`, and the digits make `|x|`. -/
def DigInv (rest : List UInt8) (x : Int) (L : List UInt8) (W : Nat) : Prop :=
  ∃ ds, L = ds ++ rest ∧ (∀ b ∈ ds, IsDigit b) ∧ digVal W ds = x.natAbs

section dig
variable {rest L L' : List UInt8} {x : Int} {W : Nat} {b : UInt8}

theorem dig_cons (hrest : ∀ c ∈ rest.head?, ¬ IsDigit c) (h : DigInv rest x L W) (hL : L = b :: L')
    (hb : IsDigit b) : DigInv rest x L' (10 * W + (b.toNat - 48)) := by
  obtain ⟨ds, h1, h2, h3⟩ := h
  subst hL
  cases ds with
  | nil => exact absurd hb (hrest b (by rw [List.nil_append] at h1; rw [← h1]; rfl))
  | cons d ds =>
    simp only [List.cons_append, List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨ds, rfl, fun c hc => h2 c (List.mem_cons_of_mem _ hc), by rw [← digVal_cons]; exact h3⟩

theorem dig_stop (h : DigInv rest x L W) (hL : L = b :: L') (hb : ¬ IsDigit b) :
    rest = L ∧ W = x.natAbs := by
  obtain ⟨ds, h1, h2, h3⟩ := h
  subst hL
  cases ds with
  | nil => exact ⟨h1.symm, h3⟩
  | cons d ds =>
    simp only [List.cons_append, List.cons.injEq] at h1
    exact absurd (h1.1 ▸ h2 d (List.mem_cons_self ..)) hb

theorem dig_nil (h : DigInv rest x [] W) : rest = [] ∧ W = x.natAbs := by
  obtain ⟨ds, h1, h2, h3⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h1.symm
  exact ⟨rfl, h3⟩

end dig

theorem saved_trans {a b c : MachineData} (h1 : SavedRegs a b) (h2 : SavedRegs b c) :
    SavedRegs a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h2
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6⟩

theorem rfr_same {t s st : MachineData} (hf : RFr t s) (h : Same s st) : RFr t st :=
  ⟨h.2.2.2.2.1.trans hf.rsp, h.2.2.2.2.2.2.2.2.2.trans hf.df, saved_trans hf.saved h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1.trans hf.rom⟩

theorem args_same {s st : MachineData} (ha : RdArgs s) (h : Same s st) : RdArgs st :=
  ⟨by rw [h.2.1]; exact ha.rsi, by rw [h.2.2.1]; exact ha.rdi, by rw [h.2.2.2.1]; exact ha.rdx⟩

theorem keys_eq {m0 m : Mem 64} (h : m = m0) : SameKeys m0 m := by rw [h]; exact sameKeys_refl _

theorem bk_mv {t : MachineData} {os0 os : OS} {s st : MachineData} {len eof : Nat} {buf : List UInt8}
    (bk : Bk t os0 os s len eof buf) (hf : RFr t st) (hk : SameKeys s.dmem st.dmem) :
    Bk t os0 os st len eof buf :=
  ⟨hf, bk.bl, bk.lc, bk.e1, bk.ee, sameKeys_trans bk.keys hk, bk.out⟩

section proc
attribute [local instance] chunk003_layout
variable {R : Mem 64 → Prop} {rest : List UInt8} {x : Int} {ra : Int64} {os0 : OS} {t : MachineData}

/-- The sign register. -/
abbrev SignR (x : Int) (s : MachineData) : Prop :=
  s.regs.r9.toBitVec.setWidth 32 = if decide (x < 0) then 1#32 else 0#32

theorem signR_of {x : Int} {s s' : MachineData} (h : s'.regs.r9 = s.regs.r9) (hs : SignR x s) :
    SignR x s' := by
  unfold SignR; rw [h]; exact hs

/-- `L40170f` with the digit `b` at `q` peeked: take it and go on. -/
theorem rdp_take {W : Nat}
    {L' : List UInt8}
    (ih : ∀ (V d q len eof : Nat) (buf : List UInt8) (s : MachineData) (os : OS),
      Bk t os0 os s len eof buf → RdArgs s → q ≤ len → d ≤ 9 →
      (s.dmem =⋆ IMem (RdG ra R t) q len eof buf) →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 d → s.regs.r8.toBitVec = BitVec.ofNat 64 V →
      s.regs.rax.toBitVec = BitVec.ofNat 64 q → SignR x s →
      (buf.drop q).take (len - q) ++ os.stdin = L' → DigInv rest x L' (10 * V + d) →
      Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
        ⟨⟨s, denseProg.toExecutable.addrOf (431 + 44)⟩, os, none⟩)
    {s : MachineData} {os : OS} {q len eof : Nat} {buf : List UInt8} {b : UInt8}
    (bk : Bk t os0 os s len eof buf) (ha : RdArgs s) (hq : q < len)
    (hm : s.dmem =⋆ IMem (RdG ra R t) q len eof buf)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (b.toNat - 48))
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 W) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q)
    (hr9 : SignR x s) (hv : (buf.drop (q + 1)).take (len - (q + 1)) ++ os.stdin = L')
    (hb : IsDigit b) (hdi : DigInv rest x L' (10 * W + (b.toNat - 48))) :
    Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
      ⟨⟨s, denseProg.toExecutable.addrOf (431 + 40)⟩, os, none⟩ := by
  refine run003 (by omega) (rd_d40 s bk.rf ha q hrax hm) ?_
  rintro m ⟨hpc, hf', ha', hrax', hrcx', hr8', hr9', hm', hsk⟩
  rw [pc003 (by omega) hpc]
  have hb' := hb; unfold IsDigit at hb'
  exact ih W (b.toNat - 48) (q + 1) len eof buf m.data os (bk_mv bk hf' hsk) ha' (by omega)
    (by omega) hm' (hrcx' ▸ hrcx) (hr8' ▸ hr8) hrax' (signR_of hr9' hr9) hv hdi

end proc

section proc
attribute [local instance] chunk003_layout
variable {R : Mem 64 → Prop} {rest : List UInt8} {x : Int} {ra : Int64} {os0 : OS} {t : MachineData}

/-- The digit loop from `L40171a`, with the digit `d` in `ecx` and the value `V` before it in
`r8`: it reads the remaining digits (refilling the buffer as needed) and returns `x`. -/
theorem rdp_digits (hrest : ∀ c ∈ rest.head?, ¬ IsDigit c) (n : Nat) :
    ∀ (L : List UInt8) (V d q len eof : Nat) (buf : List UInt8) (s : MachineData) (os : OS),
      L.length = n → Bk t os0 os s len eof buf → RdArgs s → q ≤ len → d ≤ 9 →
      (s.dmem =⋆ IMem (RdG ra R t) q len eof buf) →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 d → s.regs.r8.toBitVec = BitVec.ofNat 64 V →
      s.regs.rax.toBitVec = BitVec.ofNat 64 q → SignR x s →
      (buf.drop q).take (len - q) ++ os.stdin = L → DigInv rest x L (10 * V + d) →
      Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
        ⟨⟨s, denseProg.toExecutable.addrOf (431 + 44)⟩, os, none⟩ := by
  have hcap : bufCap = 65536 := rfl
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro L V d q len eof buf s os hn bk ha hq hd hm hrcx hr8 hrax hr9 hv hdi
  -- the loop from `L40171a` for the rest `L'` of the input after one more digit
  have ih' : ∀ (L' : List UInt8), L'.length < n → ∀ (V d q len eof : Nat) (buf : List UInt8)
      (s : MachineData) (os : OS),
      Bk t os0 os s len eof buf → RdArgs s → q ≤ len → d ≤ 9 →
      (s.dmem =⋆ IMem (RdG ra R t) q len eof buf) →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 d → s.regs.r8.toBitVec = BitVec.ofNat 64 V →
      s.regs.rax.toBitVec = BitVec.ofNat 64 q → SignR x s →
      (buf.drop q).take (len - q) ++ os.stdin = L' → DigInv rest x L' (10 * V + d) →
      Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
        ⟨⟨s, denseProg.toExecutable.addrOf (431 + 44)⟩, os, none⟩ :=
    fun L' hL' V d q len eof buf s os => ih L'.length (hn ▸ hL') L' V d q len eof buf s os rfl
  refine run003 (by omega) (rd_d44 s bk.rf ha d V q hd hq bk.lc hrcx hr8 hrax hm) ?_
  rintro m ⟨hbr, ⟨hf1, ha1, hdm1⟩, hr81, hrax1, hr91⟩
  have hm1 : m.data.dmem =⋆ IMem (RdG ra R t) q len eof buf := hdm1 ▸ hm
  have bk1 := bk_mv bk hf1 (keys_eq hdm1)
  have hr91' : SignR x m.data := signR_of hr91 hr9
  rcases hbr with ⟨hne, hpc⟩ | ⟨heq, hpc⟩
  · -- a byte is buffered: peek at it
    rw [pc003 (by omega) hpc]
    have hql : q < len := by omega
    obtain ⟨F, hF⟩ := IMem.byte hm1 bk.bl q (by have := bk.lc; omega)
    have hL := view_cons hql (by rw [bk.bl]; exact bk.lc) os.stdin
    rw [hv] at hL
    refine run003 (by omega) (rd_d35 m.data q _ (hrax1 ▸ hrax) hF) ?_
    rintro m2 ⟨hbr2, hsame, hr92⟩
    have hf2 := rfr_same hf1 hsame
    have bk2 := bk_mv bk1 hf2 (keys_eq hsame.2.2.2.2.2.2.2.1)
    have hm2 : m2.data.dmem =⋆ IMem (RdG ra R t) q len eof buf := hsame.2.2.2.2.2.2.2.1 ▸ hm1
    have hr82 : m2.data.regs.r8.toBitVec = BitVec.ofNat 64 (10 * V + d) := by
      rw [hsame.2.2.2.2.2.1]; exact hr81
    have hr92' : SignR x m2.data := signR_of hr92 hr91'
    rcases hbr2 with ⟨hdig, hpc2, hrcx2⟩ | ⟨hnd, hpc2⟩
    · rw [pc003 (by omega) hpc2]
      exact rdp_take (ih' _ (by rw [← hn, hL]; simp)) bk2 (args_same ha1 hsame) hql hm2 hrcx2 hr82
        (by rw [hsame.1, hrax1]; exact hrax) hr92' rfl hdig (dig_cons hrest hdi hL hdig)
    · rw [pc003 (by omega) hpc2]
      obtain ⟨hre, hW⟩ := dig_stop hdi hL hnd
      exact rdp_done bk2 hq hm2 (hv.trans hre.symm) (hW ▸ hr82) hr92'
  · -- the buffer is used up
    subst heq
    rw [pc003 (by omega) hpc]
    have hL : L = os.stdin := by rw [← hv, view_end]
    refine run003 (by omega) (rd_d49 m.data hf1 ha1 bk.e1 hm1) ?_
    rintro m2 ⟨hbr2, hf2, ha2, hr82, hr92, hdm2⟩
    have hm2 : m2.data.dmem =⋆ IMem (RdG ra R t) q q eof buf := hdm2 ▸ hm1
    have bk2 := bk_mv bk1 hf2 (keys_eq hdm2)
    have hr82' : m2.data.regs.r8.toBitVec = BitVec.ofNat 64 (10 * V + d) := by rw [hr82]; exact hr81
    have hr92' : SignR x m2.data := signR_of hr92 hr91'
    rcases hbr2 with ⟨he0, hpc2, hrax2⟩ | ⟨he1, hpc2⟩
    · -- `read` more
      rw [pc003 (by omega) hpc2]
      refine dense_sys_read (rdC_sys 55 (by omega)) (IMem.fbuf hm2) bk.bl hrax2
        (toNat_zero_of ha2.rdi) ha2.rsi (by rw [toNat_of_toBitVec ha2.rdx]; rfl) fun rcx r11 c hc => ?_
      obtain ⟨hcc, hcl, hc0⟩ := readCount_le hc
      obtain ⟨hm3, hsk3⟩ := IMem.store_buf hm2 bk.bl (os.stdin.take c) (by simp; omega)
      have hbl3 := read_len buf os.stdin c hcl bk.bl hcc
      have hv3 := view_read buf os.stdin c hcl
      generalize (os.stdin.take c ++ buf.drop (os.stdin.take c).length) = buf3 at hm3 hbl3 hv3
      obtain ⟨hr83, hr93, hrax3⟩ := afterRead_regs m2.data rcx r11 c os.stdin
      by_cases hcz : c = 0
      · -- end of input
        subst hcz
        have hst := hc0 rfl
        obtain ⟨hre, hW⟩ := dig_nil (hst ▸ hL ▸ hdi)
        refine run003 (k := 56) (by omega) (rd_r56_zero _ hrax3 hm3) ?_
        rintro m4 ⟨hpc4, hr84, hr94, hrsp4, hsv4, hrom4, hdf4, hm4, hsk4⟩
        rw [pc003 (by omega) hpc4]
        have hf4 : RFr t m4.data := by
          have := afterRead_rfr hf2 rcx r11 0 os.stdin
          exact ⟨hrsp4.trans this.rsp, hdf4.trans this.df, saved_trans this.saved hsv4,
            hrom4.trans this.rom⟩
        refine rdp_done ⟨hf4, hbl3, bk.lc, Nat.le_refl _, fun _ => by simp [hst],
          sameKeys_trans bk2.keys (sameKeys_trans hsk3 hsk4), bk.out⟩ (Nat.le_refl q) hm4
          (by simp [hst, hre]) (by rw [hr84, hr83, ← hW]; exact hr82')
          (signR_of (hr94.trans hr93) hr92')
      · -- `c` more bytes
        have hc1 : 1 ≤ c := by omega
        have hbl3' : 0 < buf3.length := by omega
        have hL3 := hL.trans (hv3.symm.trans
          (view_cons (buf := buf3) (q := 0) (len := c) (by omega) (by omega) (os.stdin.drop c)))
        refine run003 (k := 56) (by omega)
          (rd_r56_pos _ (afterRead_rfr hf2 rcx r11 c os.stdin) (afterRead_args ha2 rcx r11 c os.stdin)
            c hc1 hcc hbl3 hrax3 hm3) ?_
        rintro m4 ⟨hbr4, hf4, ha4, hrax4, hr84, hr94, hm4, hsk4⟩
        have bk4 : Bk t os0 { os with stdin := os.stdin.drop c } m4.data c eof buf3 :=
          ⟨hf4, hbl3, hcc, bk.e1, fun h => absurd he0 h,
            sameKeys_trans bk2.keys (sameKeys_trans hsk3 hsk4), bk.out⟩
        have hr84' : m4.data.regs.r8.toBitVec = BitVec.ofNat 64 (10 * V + d) := by
          rw [hr84, hr83]; exact hr82'
        have hr94' : SignR x m4.data := signR_of (hr94.trans hr93) hr92'
        rcases hbr4 with ⟨hdig, hpc4, hrcx4⟩ | ⟨hnd, hpc4⟩
        · rw [pc003 (by omega) hpc4]
          exact rdp_take (ih' _ (by rw [← hn, hL3]; simp)) bk4 ha4 hc1 hm4 hrcx4 hr84' hrax4
            hr94' rfl hdig (dig_cons hrest hdi hL3 hdig)
        · rw [pc003 (by omega) hpc4]
          obtain ⟨hre, hW⟩ := dig_stop hdi hL3 hnd
          exact rdp_done bk4 (Nat.zero_le _) hm4 (by rw [hre, hL]; exact hv3) (hW ▸ hr84') hr94'
    · -- at end of input
      rw [pc003 (by omega) hpc2]
      have hst := bk.ee (by omega)
      obtain ⟨hre, hW⟩ := dig_nil (hst ▸ hL ▸ hdi)
      exact rdp_done bk2 (Nat.le_refl q) hm2 (by simp [hst, hre]) (hW ▸ hr82') hr92'

end proc

/-- The first digit of `|x|`. -/
theorem start_dig {x : Int} {rest L' : List UInt8} {b : UInt8}
    (h : b :: L' = digitsOf x.natAbs ++ rest) : IsDigit b ∧ DigInv rest x L' (b.toNat - 48) := by
  obtain ⟨hne, hall, hval⟩ := digitsOf_spec x.natAbs
  revert hne hall hval h
  cases digitsOf x.natAbs with
  | nil => intro _ hne _ _; exact absurd rfl hne
  | cons d ds =>
    intro h _ hall hval
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hall b (List.mem_cons_self ..), ds, rfl, fun c hc => hall c (List.mem_cons_of_mem _ hc), ?_⟩
    have := digVal_cons 0 b ds
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [← this]; exact hval

theorem digitsOf_ne_nil (n : Nat) : digitsOf n ≠ [] := (digitsOf_spec n).1

section proc
attribute [local instance] chunk003_layout
variable {R : Mem 64 → Prop} {rest : List UInt8} {x : Int} {ra : Int64} {os0 : OS} {t : MachineData}

/-- `L4016d7` with the first digit `d` in `ecx`. -/
theorem rdp_first (hrest : ∀ c ∈ rest.head?, ¬ IsDigit c) {s : MachineData} {os : OS}
    {i len eof d : Nat} {buf L : List UInt8} (bk : Bk t os0 os s len eof buf) (hi : i ≤ len)
    (hd : d ≤ 9) (hm : s.dmem =⋆ IMem (RdG ra R t) i len eof buf)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 d) (hr9 : SignR x s)
    (hv : (buf.drop i).take (len - i) ++ os.stdin = L) (hdi : DigInv rest x L d) :
    Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
      ⟨⟨s, denseProg.toExecutable.addrOf (431 + 26)⟩, os, none⟩ := by
  refine run003 (by omega) (rd_c26 s bk.rf d i hd hrcx hm) ?_
  rintro m ⟨hpc, hf, ha, hrcx', hr8', hrax', hr9', hdm⟩
  rw [pc003 (by omega) hpc]
  exact rdp_digits hrest L.length L 0 d i len eof buf m.data os rfl (bk_mv bk hf (keys_eq hdm)) ha hi
    hd (hdm ▸ hm) hrcx' hr8' hrax' (signR_of hr9' hr9) hv (by rw [Nat.mul_zero, Nat.zero_add]; exact hdi)

/-- `L4017e3`: the first digit after `'-'`, at `q`. -/
theorem rdp_s99 (hrest : ∀ c ∈ rest.head?, ¬ IsDigit c) {s : MachineData} {os : OS}
    {q ip len eof : Nat} {buf : List UInt8} (bk : Bk t os0 os s len eof buf) (ha : RdArgs s)
    (hq : q < len) (hm : s.dmem =⋆ IMem (RdG ra R t) ip len eof buf)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 q) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (q + 1))
    (hr9 : SignR x s) (hv : (buf.drop q).take (len - q) ++ os.stdin = digitsOf x.natAbs ++ rest) :
    Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
      ⟨⟨s, denseProg.toExecutable.addrOf (431 + 99)⟩, os, none⟩ := by
  obtain ⟨F, hF⟩ := IMem.byte hm bk.bl q (by have := bk.lc; omega)
  have hL := view_cons hq (by rw [bk.bl]; exact bk.lc) os.stdin
  rw [hv] at hL
  obtain ⟨hdig, hdi⟩ := start_dig hL.symm
  refine run003 (by omega) (rd_s99 s bk.rf ha q _ hdig hr8 hrax hF hm) ?_
  rintro m ⟨hpc, hf, ha', hrcx, hr9', hm', hsk⟩
  rw [pc003 (by omega) hpc]
  have hdig' := hdig; unfold IsDigit at hdig'
  exact rdp_first hrest (bk_mv bk hf hsk) (by omega) (by omega) hm' hrcx (signR_of hr9' hr9) rfl hdi

/-- `L4017d0`: after `'-'` at `p`. -/
theorem rdp_minus (hrest : ∀ c ∈ rest.head?, ¬ IsDigit c) (hneg : x < 0) {s : MachineData} {os : OS}
    {p len eof : Nat} {buf : List UInt8} (bk : Bk t os0 os s len eof buf) (ha : RdArgs s)
    (hp : p < len) (hm : s.dmem =⋆ IMem (RdG ra R t) (p + 1) len eof buf)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 45) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (p + 1))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 len)
    (hv : (buf.drop (p + 1)).take (len - (p + 1)) ++ os.stdin = digitsOf x.natAbs ++ rest) :
    Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
      ⟨⟨s, denseProg.toExecutable.addrOf (431 + 91)⟩, os, none⟩ := by
  have hcap : bufCap = 65536 := rfl
  refine run003 (by omega) (rd_s91 s bk.rf ha p (by omega) bk.lc hrcx hr8 hrax) ?_
  rintro m ⟨⟨hf, ha', hdm⟩, hr9', hbr⟩
  have hm1 : m.data.dmem =⋆ IMem (RdG ra R t) (p + 1) len eof buf := hdm ▸ hm
  have bk1 := bk_mv bk hf (keys_eq hdm)
  have hs1 : SignR x m.data := by unfold SignR; rw [hr9']; simp [hneg]
  rcases hbr with ⟨heq, hpc⟩ | ⟨hlt, hpc, hr81, hrax1⟩
  · -- `'-'` ended the buffer: `read` more
    rw [pc003 (by omega) hpc]
    subst heq
    have hst : os.stdin = digitsOf x.natAbs ++ rest := by rw [← hv, view_end]
    have hne : os.stdin ≠ [] := by
      rw [hst]; intro h; exact digitsOf_ne_nil _ (List.append_eq_nil_iff.1 h).1
    have he0 : eof = 0 := by
      cases h : eof with
      | zero => rfl
      | succ k => exact absurd (bk.ee (by omega)) hne
    subst he0
    refine run003 (by omega) (rd_s103 m.data hf hm1) ?_
    rintro m2 ⟨hpc2, hf2, ha2, hrax2, hr82, hr92, hdm2⟩
    rw [pc003 (by omega) hpc2]
    have hm2 : m2.data.dmem =⋆ IMem (RdG ra R t) (p + 1) (p + 1) 0 buf := hdm2 ▸ hm1
    refine dense_sys_read (rdC_sys 112 (by omega)) (IMem.fbuf hm2) bk.bl hrax2
      (toNat_zero_of ha2.rdi) ha2.rsi (by rw [toNat_of_toBitVec ha2.rdx]; rfl) fun rcx r11 c hc => ?_
    obtain ⟨hc1, hcc, hcl⟩ := readCount_pos hc hne
    obtain ⟨hm3, hsk3⟩ := IMem.store_buf hm2 bk.bl (os.stdin.take c) (by simp; omega)
    have hbl3 := read_len buf os.stdin c hcl bk.bl hcc
    have hv3 := view_read buf os.stdin c hcl
    generalize (os.stdin.take c ++ buf.drop (os.stdin.take c).length) = buf3 at hm3 hbl3 hv3
    obtain ⟨hr83, hr93, hrax3⟩ := afterRead_regs m2.data rcx r11 c os.stdin
    refine run003 (k := 113) (by omega)
      (rd_s113 _ (afterRead_rfr hf2 rcx r11 c os.stdin) (afterRead_args ha2 rcx r11 c os.stdin)
        c hc1 hcc hrax3 hm3) ?_
    rintro m4 ⟨hpc4, hf4, ha4, hr84, hrax4, hr94, hm4, hsk4⟩
    rw [pc003 (by omega) hpc4]
    exact rdp_s99 hrest ⟨hf4, hbl3, hcc, Nat.zero_le _, fun h => absurd rfl h,
        sameKeys_trans bk1.keys (keys_eq hdm2 |> fun h => sameKeys_trans h (sameKeys_trans hsk3 hsk4)),
        bk.out⟩ ha4 hc1 hm4 hr84 hrax4 (signR_of (hr94.trans (hr93.trans hr92)) hs1)
      (by rw [hv3, hst])
  · rw [pc003 (by omega) hpc]
    exact rdp_s99 hrest bk1 ha' hlt hm1 hr81 hrax1 hs1 hv

end proc

theorem status_facts {s st : MachineData} {z : StatusFlags} (h : st = { s with status := z }) :
    st.regs = s.regs ∧ st.dmem = s.dmem ∧ st.rom = s.rom ∧ st.df = s.df := by
  rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem rfr_regs {t s st : MachineData} (hf : RFr t s) (hr : st.regs = s.regs) (hrom : st.rom = s.rom)
    (hdf : st.df = s.df) : RFr t st := by
  obtain ⟨a, b, c, d⟩ := hf
  refine ⟨by rw [hr]; exact a, by rw [hdf]; exact b, ?_, by rw [hrom]; exact d⟩
  unfold SavedRegs; rw [hr]; exact c

theorem args_regs {s st : MachineData} (ha : RdArgs s) (hr : st.regs = s.regs) : RdArgs st := by
  obtain ⟨a, b, c⟩ := ha
  exact ⟨by rw [hr]; exact a, by rw [hr]; exact b, by rw [hr]; exact c⟩

theorem decimal_ne_nil (x : Int) : decimal x ≠ [] := by
  rw [decimal_eq]; intro h; exact digitsOf_ne_nil _ (List.append_eq_nil_iff.1 h).2

section proc
attribute [local instance] chunk003_layout
variable {R : Mem 64 → Prop} {rest : List UInt8} {x : Int} {ra : Int64} {os0 : OS} {t : MachineData}

set_option maxHeartbeats 1000000 in
/-- The whitespace loop from `L401690`, with whitespace `ws` before `x`. -/
theorem rdp_ws (hrest : ∀ c ∈ rest.head?, ¬ IsDigit c) (n : Nat) :
    ∀ (ws : List UInt8) (pos len eof : Nat) (buf : List UInt8) (s : MachineData) (os : OS),
      ws.length = n → Bk t os0 os s len eof buf → RdArgs s → pos ≤ len →
      (s.dmem =⋆ IMem (RdG ra R t) pos len eof buf) →
      s.regs.r8.toBitVec = BitVec.ofNat 64 pos → s.regs.rax.toBitVec = BitVec.ofNat 64 len →
      (∀ c ∈ ws, IsSpace c) →
      (buf.drop pos).take (len - pos) ++ os.stdin = ws ++ decimal x ++ rest →
      Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
        ⟨⟨s, denseProg.toExecutable.addrOf (431 + 6)⟩, os, none⟩ := by
  have hcap : bufCap = 65536 := rfl
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro ws pos len eof buf s os hn bk ha hpl hm hr8 hrax hws hv
  -- `L4016a0`: take the byte at `p`
  have byte : ∀ (s2 : MachineData) (os2 : OS) (p ip len2 eof2 : Nat) (buf2 : List UInt8),
      Bk t os0 os2 s2 len2 eof2 buf2 → RdArgs s2 → p < len2 →
      (s2.dmem =⋆ IMem (RdG ra R t) ip len2 eof2 buf2) →
      s2.regs.rcx.toBitVec = BitVec.ofNat 64 p → s2.regs.r8.toBitVec = BitVec.ofNat 64 (p + 1) →
      s2.regs.rax.toBitVec = BitVec.ofNat 64 len2 →
      (buf2.drop p).take (len2 - p) ++ os2.stdin = ws ++ decimal x ++ rest →
      Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t)
        ⟨⟨s2, denseProg.toExecutable.addrOf (431 + 11)⟩, os2, none⟩ := by
    intro s2 os2 p ip len2 eof2 buf2 bk2 ha2 hp hm2 hrcx hr8 hrax hv2
    have hlc := bk2.lc
    obtain ⟨F, hF⟩ := IMem.byte hm2 bk2.bl p (by omega)
    have hL := view_cons hp (by rw [bk2.bl]; exact bk2.lc) os2.stdin
    rw [hv2] at hL
    generalize buf2[p]'(by rw [bk2.bl]; omega) = b at hF hL
    have hb := b.toNat_lt
    refine run003 (by omega) (rd_b1 s2 bk2.rf ha2 ip p b hrcx hr8 hF hm2) ?_
    rintro m ⟨hpc, hf, ha, hr8', hrax', hrcx', hr9', hr10', hm', hsk⟩
    rw [pc003 (by omega) hpc]
    have bk' := bk_mv bk2 hf hsk
    cases ws with
    | cons c ws' =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      have hsp := hws c (List.mem_cons_self ..)
      have hws' : ∀ c ∈ ws', IsSpace c := fun c h => hws c (List.mem_cons_of_mem _ h)
      -- back to `L401690` with the registers unchanged
      have back : ∀ m2 : MachineState, m2.pc = chunk003.toExecutable.addrOf 6 →
          m2.data = { m.data with status := m2.data.status } →
          Eventually (Proc.step denseImage) (RdGoal R rest x ra os0 t) ⟨m2, os2, none⟩ := by
        intro m2 hpc2 heq
        obtain ⟨hr, hd, hro, hdf⟩ := status_facts heq
        rw [pc003 (by omega) hpc2]
        exact ih ws'.length (by rw [← hn]; simp) ws' (p + 1) len2 eof2 buf2 m2.data os2 rfl
          (bk_mv bk' (rfr_regs hf hr hro hdf) (keys_eq hd)) (args_regs ha hr) (by omega)
          (hd ▸ hm') (by rw [hr, hr8']; exact hr8) (by rw [hr, hrax']; exact hrax) hws'
          hL.symm
      rcases hsp with hsp | hsp
      · subst hsp
        refine run003 (by omega) (rd_b16 m.data _ (Or.inl rfl) hrcx' hr9' hr10') ?_
        rintro m2 (⟨_, hpc2, heq⟩ | ⟨h45, _⟩ | ⟨h48, _⟩)
        · exact back m2 hpc2 heq
        · exact absurd h45 (by decide)
        · exact absurd h48 (by decide)
      · exact run003 (by omega) (rd_b_ws m.data _ hsp.1 hsp.2 hr10')
          fun m2 ⟨hpc2, heq⟩ => back m2 hpc2 heq
    | nil =>
      rw [List.nil_append, decimal_eq, List.append_assoc] at hL
      by_cases hneg : x < 0
      · simp only [hneg, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at hL
        obtain ⟨rfl, hL⟩ := hL
        refine run003 (by omega) (rd_b16 m.data _ (Or.inr (Or.inl rfl)) hrcx' hr9' hr10') ?_
        rintro m2 (⟨h32, _⟩ | ⟨_, hpc2, hsame, hrcx2⟩ | ⟨h48, _⟩)
        · exact absurd h32 (by decide)
        · rw [pc003 (by omega) hpc2]
          exact rdp_minus hrest hneg (bk_mv bk' (rfr_same hf hsame) (keys_eq hsame.2.2.2.2.2.2.2.1))
            (args_same ha hsame) hp (hsame.2.2.2.2.2.2.2.1 ▸ hm') (by rw [hrcx2]; exact hrcx')
            (by rw [hsame.2.2.2.2.2.1, hr8']; exact hr8) (by rw [hsame.1, hrax']; exact hrax) hL.symm
        · exact absurd h48 (by decide)
      · simp only [hneg, ↓reduceIte, List.nil_append] at hL
        obtain ⟨hdig, hdi⟩ := start_dig hL.symm
        have hdig' := hdig; unfold IsDigit at hdig'
        refine run003 (by omega) (rd_b16 m.data _ (Or.inr (Or.inr hdig')) hrcx' hr9' hr10') ?_
        rintro m2 (⟨h32, _⟩ | ⟨h45, _⟩ | ⟨_, _, hpc2, hsame, hrcx2, hr92⟩)
        · omega
        · omega
        · rw [pc003 (by omega) hpc2]
          exact rdp_first hrest (bk_mv bk' (rfr_same hf hsame) (keys_eq hsame.2.2.2.2.2.2.2.1))
            (by omega) (by omega) (hsame.2.2.2.2.2.2.2.1 ▸ hm') hrcx2 (by unfold SignR; rw [hr92]; simp [hneg])
            rfl hdi
  refine run003 (by omega) (rd_w s bk.rf ha bk.lc hpl hr8 hrax) ?_
  rintro m ⟨⟨hf, ha', hdm⟩, hrax', hbr⟩
  have hm1 : m.data.dmem =⋆ IMem (RdG ra R t) pos len eof buf := hdm ▸ hm
  have bk1 := bk_mv bk hf (keys_eq hdm)
  rcases hbr with ⟨heq, hpc⟩ | ⟨hlt, hpc, hrcx', hr8'⟩
  · -- the buffer is used up: `read` more
    subst heq
    rw [pc003 (by omega) hpc]
    have hst : os.stdin = ws ++ decimal x ++ rest := by rw [← hv, view_end]
    have hne : os.stdin ≠ [] := by
      rw [hst]; intro h
      exact decimal_ne_nil x (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).2
    have he0 : eof = 0 := by
      cases h : eof with
      | zero => rfl
      | succ k => exact absurd (bk.ee (by omega)) hne
    subst he0
    refine run003 (by omega) (rd_w74 m.data hf ha' hm1) ?_
    rintro m2 ⟨⟨hf2, ha2, hdm2⟩, hrax2, hpc2⟩
    rw [pc003 (by omega) hpc2]
    have hm2 : m2.data.dmem =⋆ IMem (RdG ra R t) pos pos 0 buf := hdm2 ▸ hm1
    refine dense_sys_read (rdC_sys 81 (by omega)) (IMem.fbuf hm2) bk.bl hrax2
      (toNat_zero_of ha2.rdi) ha2.rsi (by rw [toNat_of_toBitVec ha2.rdx]; rfl) fun rcx r11 c hc => ?_
    obtain ⟨hc1, hcc, hcl⟩ := readCount_pos hc hne
    obtain ⟨hm3, hsk3⟩ := IMem.store_buf hm2 bk.bl (os.stdin.take c) (by simp; omega)
    have hbl3 := read_len buf os.stdin c hcl bk.bl hcc
    have hv3 := view_read buf os.stdin c hcl
    generalize (os.stdin.take c ++ buf.drop (os.stdin.take c).length) = buf3 at hm3 hbl3 hv3
    obtain ⟨_, _, hrax3⟩ := afterRead_regs m2.data rcx r11 c os.stdin
    refine run003 (k := 82) (by omega)
      (rd_w82 _ (afterRead_rfr hf2 rcx r11 c os.stdin) (afterRead_args ha2 rcx r11 c os.stdin)
        c hc1 hcc hrax3 hm3) ?_
    rintro m4 ⟨hf4, ha4, hrax4, hpc4, hrcx4, hr84, hm4, hsk4⟩
    rw [pc003 (by omega) hpc4]
    exact byte m4.data _ 0 pos c 0 buf3 ⟨hf4, hbl3, hcc, Nat.zero_le _, fun h => absurd rfl h,
        sameKeys_trans bk1.keys (sameKeys_trans (keys_eq hdm2) (sameKeys_trans hsk3 hsk4)), bk.out⟩
      ha4 hc1 hm4 hrcx4 hr84 hrax4 (by rw [hv3, hst])
  · rw [pc003 (by omega) hpc]
    exact byte m.data os pos pos len eof buf bk1 ha' hlt hm1 hrcx' hr8' hrax' hv

end proc

/-- `nv_read`'s entry in the dense image. -/
noncomputable def denseNvRead : Int64 := denseProg.toExecutable.addrOf 431

section proc
attribute [local instance] chunk003_layout

/-- **`nv_read()`** in the dense image: from `InState os.stdin I` with `I` holding the number `x`
(after whitespace) and then `rest`, every execution returns `x` in `rax` with `InState os'.stdin rest`,
having written nothing. -/
theorem dense_nv_read_spec (I rest : List UInt8) (x : Int) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseNvRead ra
      (fun os t => SysV.Call 0 (InState os.stdin I ⋆ R) ra t ∧ ReadsAs I x rest)
      (NvReadPost R rest x ra) := by
  rintro os t ⟨⟨_, hdf, hm⟩, ws, hws, hI, hrest, _, _⟩
  have h1 : t.dmem =⋆ InState os.stdin I ⋆ RdG ra R t := by unfold RdG; ecancel
  obtain ⟨pos, len, eof, buf, hbl, hpl, hlc, he1, hee, hview, h2⟩ := InState.elim h1
  have h3 : t.dmem =⋆ IMem (RdG ra R t) pos len eof buf := by unfold IMem; ecancel
  unfold denseNvRead
  refine run003 (k := 0) (by omega) (rd_entry hdf h3) ?_
  rintro m ⟨hpc, hf, ha, hr8, hrax, hdm⟩
  rw [pc003 (by omega) hpc]
  exact rdp_ws hrest ws.length ws pos len eof buf m.data os rfl
    ⟨hf, hbl, hlc, he1, hee, keys_eq hdm, rfl⟩ ha hpl (hdm ▸ h3) hr8 hrax hws (hview.trans hI)

end proc

/-- Reading the next number of an input in the format `decimalLines`. -/
theorem readsAs_lines {x : Int} {xs : List Int} {I : List UInt8} (h : LinesLeft (x :: xs) I)
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) :
    ReadsAs I x (10 :: decimalLines xs) ∧ LinesLeft xs (10 :: decimalLines xs) := by
  have hd : decimalLines (x :: xs) = decimal x ++ (10 :: decimalLines xs) := by
    simp [decimalLines, List.flatMap_cons]
  have hnd : ∀ c ∈ (10 :: decimalLines xs).head?, ¬ IsDigit c := by
    intro c hc; simp at hc; subst hc; unfold IsDigit; decide
  refine ⟨?_, Or.inr rfl⟩
  rcases h with h | h
  · exact ⟨[], by simp, by rw [h, hd]; rfl, hnd, hx1, hx2⟩
  · refine ⟨[10], ?_, by rw [h, hd]; rfl, hnd, hx1, hx2⟩
    intro c hc; simp at hc; subst hc; right; decide

end Track4.Fn
