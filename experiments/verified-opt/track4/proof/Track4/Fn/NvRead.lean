import Track4.Lib.IO
import Track4.Fn.KStep

/-!
# `nv_read` in the dense image

`nv_read` (chunk 3) with `next_char`, `peek_char` and `end_of_input` inlined: skip whitespace,
an optional sign, then decimal digits, refilling `inbuf` with `read(0, inbuf, INCAP)` whenever it
runs out. From `InState stdin I` with `ReadsAs I x rest`, it returns `x` and leaves `rest`.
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
          (¬ IsDigit b ∧ st.pc = chunk003.toExecutable.addrOf 67)) ∧ Same s st.data)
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
    refine .done _ ⟨Or.inl ⟨hd, rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl⟩
    simp (config := { zetaDelta := true }) only [ofInt8_byte, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw3264, byte_sw]
    exact sub48 hd'.1 hb
  · have hd' := hd; unfold IsDigit at hd'
    kif
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inr ⟨hd, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl⟩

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

end blocks

end Track4.Fn
