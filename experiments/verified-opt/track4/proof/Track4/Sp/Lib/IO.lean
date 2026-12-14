import Track4.Sparse.All
import Track4.Contract
import Track4.Syscall
import Track4.Lib.Cells
import Track4.Mem
import Kraken.Tactics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# The harness's I/O state

The runtime (`freestanding.c`) buffers standard input and standard output in static
buffers in `.bss`:

* input: `inbuf` (64 KiB at `0x414160`), `inpos` (`0x414158`), `inlen` (`0x414150`) and
  `ineof` (`0x414148`, an `int`);
* output: `outbuf` (64 KiB at `0x424180`) and `outlen` (`0x424160`).

`InState stdin I` owns the input globals and buffer and says that the logical unread input is
`I`: the buffered bytes `inbuf[inpos, inlen)` followed by what the operating system still holds
(`stdin`). Once `ineof` is set the operating system holds nothing more.

`OutState out O` owns the output globals and buffer and says that the logical output so far is
`O`: every `write` so far (`out`, all to file descriptor 1) followed by `outbuf[0, outlen)`.

The contracts of `nv_read`, `nv_write` and `exit` (in `Track4/Fn/`) are stated over these.
-/

namespace Track4.Sp.IO

open Std Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-! ## Addresses -/

abbrev ineofA : BitVec 64 := 0x414148#64
abbrev inlenA : BitVec 64 := 0x414150#64
abbrev inposA : BitVec 64 := 0x414158#64
abbrev inbufA : BitVec 64 := 0x414160#64
abbrev outlenA : BitVec 64 := 0x424160#64
abbrev outbufA : BitVec 64 := 0x424180#64

/-- The size of each buffer (`INCAP`, `OUTCAP`). -/
abbrev bufCap : Nat := 65536

/-! ## The representation predicates -/

/-- The output globals and buffer, with logical output `O` given the writes `out` so far. -/
def OutState (out : List (Nat × List UInt8)) (O : List UInt8) : Mem 64 → Prop := fun m =>
  ∃ (len : Nat) (buf : List UInt8), buf.length = bufCap ∧ len ≤ bufCap ∧ (∀ w ∈ out, w.1 = 1) ∧
    out.flatMap (·.2) ++ buf.take len = O ∧
    (cell 8 outlenA len ⋆ Eq (buf.At outbufA)) m

/-- The input globals and buffer, with logical unread input `I` given the operating system's
remaining standard input `stdin`. -/
def InState (stdin : List UInt8) (I : List UInt8) : Mem 64 → Prop := fun m =>
  ∃ (pos len eof : Nat) (buf : List UInt8), buf.length = bufCap ∧ pos ≤ len ∧ len ≤ bufCap ∧
    eof ≤ 1 ∧ (eof ≠ 0 → stdin = []) ∧ (buf.drop pos).take (len - pos) ++ stdin = I ∧
    (cell 8 inposA pos ⋆ cell 8 inlenA len ⋆ cell 4 ineofA eof ⋆ Eq (buf.At inbufA)) m

/-- The address of the read-only 16-byte mask `nv_write`'s `pshufb` reverses digits with. -/
abbrev revMaskA : BitVec 64 := 0x411020#64

/-- The bytes of that mask (`.rodata` at `0x411020`): byte `i` is `15 - i`. -/
def revMaskBytes : List UInt8 := [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- What `nv_write` needs of the read-only data: the mask is in read-only memory and not in
writable memory (which would shadow it). This holds initially (`Track4.Sp.Fn.sparse_initial_io`)
and every contract here keeps `rom` and the addresses of `dmem`. -/
def RomOk (s : MachineData) : Prop :=
  Mem.loadBytes s.rom revMaskA 16 = some revMaskBytes ∧ revMaskA ∉ s.dmem

/-- `nv_read`'s whitespace (`' '` and `'\t'` to `'\r'`). -/
def IsSpace (c : UInt8) : Prop := c = 32 ∨ (9 ≤ c.toNat ∧ c.toNat ≤ 13)

/-- A decimal digit. -/
def IsDigit (c : UInt8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

/-- The input `I` holds the number `x` (in `long` range) after some whitespace, followed by
`rest`, which does not start with a digit. `nv_read` returns `x` and leaves `rest`. -/
def ReadsAs (I : List UInt8) (x : Int) (rest : List UInt8) : Prop :=
  ∃ ws : List UInt8, (∀ c ∈ ws, IsSpace c) ∧ I = ws ++ decimal x ++ rest ∧
    (∀ c ∈ rest.head?, ¬ IsDigit c) ∧ -2 ^ 63 ≤ x ∧ x < 2 ^ 63

/-- What is left of an input in the format `decimalLines`, from which the numbers `xs` are still
to be read: either all of `decimalLines xs`, or (after a read) the newline that ended the
previous number, then `decimalLines xs`. -/
def LinesLeft (xs : List Int) (I : List UInt8) : Prop :=
  I = decimalLines xs ∨ I = 10 :: decimalLines xs

/-- The memory `m` has the same addresses as `m0`. -/
def SameKeys (m0 m : Mem 64) : Prop := ∀ k, k ∈ m ↔ k ∈ m0

/-! ## Separation-logic plumbing -/

theorem sep_ex {α : Sort _} {P : α → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ (fun m' => ∃ x, P x m') ⋆ R) ↔ ∃ x, m =⋆ P x ⋆ R := by
  constructor
  · rintro ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩
    exact ⟨x, a, b, hu, hd, hx, hb⟩
  · rintro ⟨x, a, b, hu, hd, hx, hb⟩
    exact ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩

theorem sep_pure {p : Prop} {P R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ (fun m' => p ∧ P m') ⋆ R) ↔ p ∧ (m =⋆ P ⋆ R) := by
  constructor
  · rintro ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩
    exact ⟨hp, a, b, hu, hd, hx, hb⟩
  · rintro ⟨hp, a, b, hu, hd, hx, hb⟩
    exact ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩

theorem OutState.elim {out : List (Nat × List UInt8)} {O : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ OutState out O ⋆ R) :
    ∃ (len : Nat) (buf : List UInt8), buf.length = bufCap ∧ len ≤ bufCap ∧ (∀ w ∈ out, w.1 = 1) ∧
      out.flatMap (·.2) ++ buf.take len = O ∧
      (m =⋆ cell 8 outlenA len ⋆ Eq (buf.At outbufA) ⋆ R) := by
  obtain ⟨a, b, hu, hd, ⟨len, buf, h1, h2, h3, h4, h5⟩, hb⟩ := h
  exact ⟨len, buf, h1, h2, h3, h4, a, b, hu, hd, h5, hb⟩

theorem OutState.intro {out : List (Nat × List UInt8)} {O : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (len : Nat) (buf : List UInt8) (h1 : buf.length = bufCap) (h2 : len ≤ bufCap)
    (h3 : ∀ w ∈ out, w.1 = 1) (h4 : out.flatMap (·.2) ++ buf.take len = O)
    (h : m =⋆ cell 8 outlenA len ⋆ Eq (buf.At outbufA) ⋆ R) : m =⋆ OutState out O ⋆ R := by
  obtain ⟨a, b, hu, hd, h5, hb⟩ := h
  exact ⟨a, b, hu, hd, ⟨len, buf, h1, h2, h3, h4, h5⟩, hb⟩

theorem InState.elim {stdin I : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ InState stdin I ⋆ R) :
    ∃ (pos len eof : Nat) (buf : List UInt8), buf.length = bufCap ∧ pos ≤ len ∧ len ≤ bufCap ∧
      eof ≤ 1 ∧ (eof ≠ 0 → stdin = []) ∧ (buf.drop pos).take (len - pos) ++ stdin = I ∧
      (m =⋆ cell 8 inposA pos ⋆ cell 8 inlenA len ⋆ cell 4 ineofA eof ⋆ Eq (buf.At inbufA) ⋆ R) := by
  obtain ⟨a, b, hu, hd, ⟨pos, len, eof, buf, h1, h2, h3, h4, h5, h6, h7⟩, hb⟩ := h
  exact ⟨pos, len, eof, buf, h1, h2, h3, h4, h5, h6, a, b, hu, hd, h7, hb⟩

theorem InState.intro {stdin I : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (pos len eof : Nat) (buf : List UInt8) (h1 : buf.length = bufCap) (h2 : pos ≤ len)
    (h3 : len ≤ bufCap) (h4 : eof ≤ 1) (h5 : eof ≠ 0 → stdin = [])
    (h6 : (buf.drop pos).take (len - pos) ++ stdin = I)
    (h : m =⋆ cell 8 inposA pos ⋆ cell 8 inlenA len ⋆ cell 4 ineofA eof ⋆ Eq (buf.At inbufA) ⋆ R) :
    m =⋆ InState stdin I ⋆ R := by
  obtain ⟨a, b, hu, hd, h7, hb⟩ := h
  exact ⟨a, b, hu, hd, ⟨pos, len, eof, buf, h1, h2, h3, h4, h5, h6, h7⟩, hb⟩

/-! ## Byte buffers -/

theorem bytes_split (bs : List UInt8) (i : Nat) (a : BitVec 64) (hi : i ≤ bs.length)
    (hl : bs.length ≤ 2 ^ 64) :
    Eq (bs.At a) = Eq ((bs.take i).At a) ⋆ Eq ((bs.drop i).At (a + BitVec.ofNat 64 i)) := by
  have h := Mem.At_append_sep (bs.take i) (bs.drop i) a (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hi] at h
  exact h

/-- Bytes `[i, i + n)` of a buffer, with a frame. -/
theorem bytes_focus {bs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (i n : Nat) (hin : i + n ≤ bs.length) (hl : bs.length ≤ 2 ^ 64) :
    m =⋆ Eq (((bs.drop i).take n).At (a + BitVec.ofNat 64 i)) ⋆
      (Eq ((bs.take i).At a) ⋆ Eq ((bs.drop (i + n)).At (a + BitVec.ofNat 64 (i + n))) ⋆ R) := by
  rw [bytes_split bs i a (by omega) hl,
    bytes_split (bs.drop i) n (a + BitVec.ofNat 64 i) (by simp; omega) (by simp; omega)] at h
  rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  ecancel

theorem bytes_load {bs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (i n : Nat) (hin : i + n ≤ bs.length) (hl : bs.length ≤ 2 ^ 64) :
    m.loadBytes (a + BitVec.ofNat 64 i) n = some ((bs.drop i).take n) :=
  Mem.loadBytes_sep _ _ n _ m (bytes_focus h i n hin hl) (by simp; omega) (by omega)

theorem bytes_join (bs cs : List UInt8) (i : Nat) (a : BitVec 64) (hi : i + cs.length ≤ bs.length)
    (hl : bs.length ≤ 2 ^ 64) :
    Eq ((bs.take i ++ cs ++ bs.drop (i + cs.length)).At a) =
      Eq (cs.At (a + BitVec.ofNat 64 i)) ⋆
        (Eq ((bs.take i).At a) ⋆ Eq ((bs.drop (i + cs.length)).At
          (a + BitVec.ofNat 64 (i + cs.length)))) := by
  rw [Mem.At_append_sep _ _ _ (by simp; omega), Mem.At_append_sep _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_take, Nat.min_eq_left (show i ≤ bs.length by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add]
  ac_rfl

/-- Storing `cs` at bytes `[i, i + |cs|)` of a buffer. -/
theorem bytes_store {bs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (i : Nat) (cs : List UInt8) (hin : i + cs.length ≤ bs.length)
    (hl : bs.length ≤ 2 ^ 64) :
    m.storeBytes (a + BitVec.ofNat 64 i) cs =⋆
      Eq ((bs.take i ++ cs ++ bs.drop (i + cs.length)).At a) ⋆ R := by
  have h1 := Mem.storeBytes_sep _ cs.length _ cs _ m ⟨bytes_focus h i cs.length hin hl, by simp; omega, rfl⟩
  rw [bytes_join bs cs i a hin hl, sep_assoc]
  exact h1

theorem bytes_store_length (bs cs : List UInt8) (i : Nat) (hin : i + cs.length ≤ bs.length) :
    (bs.take i ++ cs ++ bs.drop (i + cs.length)).length = bs.length := by
  simp; omega

/-- Storing into memory that already holds the addresses keeps the addresses. -/
theorem sameKeys_storeBytes {bs cs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (hl : cs.length = bs.length) : SameKeys m (m.storeBytes a cs) := by
  intro k
  obtain ⟨x, y, hu, _, rfl, _⟩ := h
  simp only [Mem.storeBytes, union_eq, mem_union_iff]
  constructor
  · rintro (hk | hk)
    · exact hk
    · rw [← hu, union_eq, mem_union_iff]; left
      rw [mem_At_iff] at hk ⊢; obtain ⟨j, hj, rfl⟩ := hk; exact ⟨j, by omega, rfl⟩
  · exact fun hk => Or.inl hk

theorem sameKeys_trans {m0 m1 m2 : Mem 64} (h1 : SameKeys m0 m1) (h2 : SameKeys m1 m2) :
    SameKeys m0 m2 := fun k => (h2 k).trans (h1 k)

theorem sameKeys_refl (m : Mem 64) : SameKeys m m := fun _ => Iff.rfl

theorem bytes_sameKeys {bs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (i : Nat) (cs : List UInt8) (hin : i + cs.length ≤ bs.length)
    (hl : bs.length ≤ 2 ^ 64) : SameKeys m (m.storeBytes (a + BitVec.ofNat 64 i) cs) :=
  sameKeys_storeBytes (bytes_focus h i cs.length hin hl) (by simp; omega)

/-! ## Cells -/

theorem ofInt_cell8 (n : Nat) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (n : Int))) =
    BitVec.ofNat 64 n := by
  rw [ofBytes_toBytes, Int.take, show ((n : Int) % 2 ^ (8 * 8)) = ((n % 2 ^ 64 : Nat) : Int) by
    rw [Int.natCast_emod]; rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

theorem ofInt_cell4 (n : Nat) : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (n : Int))) =
    BitVec.ofNat 32 n := by
  rw [ofBytes_toBytes, Int.take, show ((n : Int) % 2 ^ (8 * 4)) = ((n % 2 ^ 32 : Nat) : Int) by
    rw [Int.natCast_emod]; rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## Facts for stepping through the code -/

theorem rip_addr (A d : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 A.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 d.toInt) =
      (A + d).toBitVec := by
  simp

theorem ite_True' {α : Sort _} {h : Decidable True} (a b : α) : @ite α True h a b = a :=
  match h with | isTrue _ => rfl | isFalse h => (h trivial).elim

theorem ite_False' {α : Sort _} {h : Decidable False} (a b : α) : @ite α False h a b = b :=
  match h with | isFalse _ => rfl | isTrue h => h.elim

theorem ofNat32_toNat (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem toNat_of_toBitVec {x : UInt64} {v : BitVec 64} (h : x.toBitVec = v) : x.toNat = v.toNat := by
  rw [← UInt64.toNat_toBitVec, h]

theorem signExtend_setWidth8 (x : BitVec 64) :
    (BitVec.signExtend 64 (x.setWidth 32)).setWidth 8 = x.setWidth 8 := by
  ext i hi
  simp only [BitVec.getElem_setWidth]
  rw [BitVec.getLsbD_signExtend]
  simp [show i < 64 by omega, show i < 32 by omega]

/-- `movslq` keeps the low byte, so the exit status. -/
theorem sext_mod256 (x y : BitVec 64) (h : y.setWidth 32 = x.setWidth 32) :
    (BitVec.signExtend 64 (y.setWidth 32)).toNat % 256 = x.toNat % 256 := by
  rw [h]
  have h1 := congrArg BitVec.toNat (signExtend_setWidth8 x)
  simpa using h1

theorem bv_ne_zero {x : BitVec 64} (h : x.toNat ≠ 0) : (x == BitVec.zero 64) = false := by
  simp only [beq_eq_false_iff_ne]; intro h'; exact h (by rw [h']; rfl)

/-- The registers at the head of a `write_all(1, outbuf, len)` loop (`flush_out`) after `w` of the
`len` bytes are written; `r8d` holds the exit status `st`. -/
structure FlushInv (st : BitVec 32) (len w : Nat) (s : MachineData) (m0 : Mem 64) : Prop where
  rdi : s.regs.rdi.toBitVec = 1#64
  rsi : s.regs.rsi.toBitVec = outbufA + BitVec.ofNat 64 w
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (len - w)
  r8 : s.regs.r8.toBitVec.setWidth 32 = st
  dmem : s.dmem = m0

/-- The writes after one more `write` of `c` bytes from `w`. -/
theorem out_snoc {out : List (Nat × List UInt8)} {O0 buf : List UInt8} {w c : Nat}
    (hout : out.flatMap (·.2) = O0 ++ buf.take w) (hfd : ∀ x ∈ out, x.1 = 1) :
    (out ++ [(1, (buf.drop w).take c)]).flatMap (fun x : Nat × List UInt8 => x.2) =
      O0 ++ buf.take (w + c) ∧ ∀ x ∈ out ++ [(1, (buf.drop w).take c)], x.1 = 1 := by
  refine ⟨by simp [List.flatMap_append, hout, List.take_add], fun x hx => ?_⟩
  rcases List.mem_append.1 hx with h | h
  · exact hfd x h
  · simp at h; simp [h]

/-! ## System calls in the sparse image -/

open Track4.Sparse
open Track4.Dense (getElem?_catAll)

/-- Directive `off + j` of the sparse program is directive `j` of its chunk. -/
theorem sparseProg_getElem? (i : Nat) (h : i < sparseProgs.length) (j : Nat)
    (hj : j < sparseProgs[i].length) :
    sparseProg[((sparseProgs.take i).map List.length).sum + j]? = some sparseProgs[i][j] := by
  rw [sparseProg_eq]; exact getElem?_catAll sparseProgs i h j hj

/-- The `syscall` directive. -/
abbrev syscallD : Directive := .instr (.regular .W64 .W64 .syscall)

/-- The registers after a system call: `rcx` and `r11` as the `syscall` instruction leaves
them and `rax` the result. -/
abbrev sysRegs (r : Reg64s) (rcx r11 v : BitVec 64) : Reg64s :=
  ((r.set64 .rcx rcx).set64 .r11 r11).set64 .rax v

/-- The registers at `exit`: `rcx` and `r11` as the `syscall` instruction leaves them. -/
abbrev exitRegs (r : Reg64s) (rcx r11 : BitVec 64) : Reg64s := (r.set64 .rcx rcx).set64 .r11 r11

theorem sys_exit_core {img : Image} {os : OS} {s : MachineData} {R : OS → MachineData → Prop}
    {E : Nat → Prop} (rcx r11 : BitVec 64) (hrax : s.regs.rax.toNat = 60)
    (h : E (s.regs.rdi.toNat % 256)) :
    Syscall img os { s with regs := exitRegs s.regs rcx r11 } R E := by
  unfold Syscall
  simp only [exitRegs, Reg64s.set64, hrax]
  exact h

/-- `exit(rdi)`: the process ends with status `rdi mod 256`. -/
theorem sparse_sys_exit {k : Nat} (hk : sparseProg[k]? = some syscallD) {P : Proc → Prop} {os : OS}
    {s : MachineData} (hrax : s.regs.rax.toNat = 60)
    (h : ∀ rcx r11 : BitVec 64,
      P ⟨⟨{ s with regs := exitRegs s.regs rcx r11 }, 0⟩, os, some (s.regs.rdi.toNat % 256)⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf k⟩, os, none⟩ :=
  eventually_syscall sparseImage_exe hk fun r11 => sys_exit_core _ r11 hrax (h _ r11)

theorem sys_write_core {img : Image} {os : OS} {s : MachineData} {R : OS → MachineData → Prop}
    {E : Nat → Prop} {bs : List UInt8} {a : BitVec 64} {F : Mem 64 → Prop}
    (hm : s.dmem =⋆ Eq (bs.At a) ⋆ F) (hl : bs.length ≤ 2 ^ 64) (w n : Nat)
    (hwn : w + n ≤ bs.length) (hn : 0 < n) (rcx r11 : BitVec 64)
    (hrax : s.regs.rax.toNat = 1) (hrdi : s.regs.rdi.toNat = 1)
    (hrsi : s.regs.rsi.toBitVec = a + BitVec.ofNat 64 w) (hrdx : s.regs.rdx.toNat = n)
    (h : ∀ c : Nat, 1 ≤ c → c ≤ n →
      R { os with out := os.out ++ [(1, (bs.drop w).take c)] }
        { s with regs := (sysRegs s.regs rcx r11 (BitVec.ofNat 64 c)) }) :
    Syscall img os { s with regs := exitRegs s.regs rcx r11 } R E := by
  unfold Syscall
  simp only [exitRegs, Reg64s.set64, hrax]
  refine ⟨Or.inl hrdi, (bs.drop w).take n, ?_, fun c hc => ?_⟩
  · rw [hrsi, hrdx]; exact bytes_load hm w n hwn hl
  · simp only [WriteCount, hrdx, Nat.ne_of_gt hn, ite_false] at hc
    have := h c hc.1 hc.2
    rw [List.take_take, Nat.min_eq_left hc.2]
    simp only [sysRegs, Reg64s.set64] at this
    rw [hrdi]
    exact this

/-- `write(1, a + w, n)` with `0 < n`, where `a` holds `bs`: any `c` bytes from 1 to `n` are
written. -/
theorem sparse_sys_write {k : Nat} (hk : sparseProg[k]? = some syscallD) {P : Proc → Prop}
    {os : OS} {s : MachineData} {bs : List UInt8} {a : BitVec 64} {F : Mem 64 → Prop}
    (hm : s.dmem =⋆ Eq (bs.At a) ⋆ F) (hl : bs.length ≤ 2 ^ 64) (w n : Nat)
    (hwn : w + n ≤ bs.length) (hn : 0 < n)
    (hrax : s.regs.rax.toNat = 1) (hrdi : s.regs.rdi.toNat = 1)
    (hrsi : s.regs.rsi.toBitVec = a + BitVec.ofNat 64 w) (hrdx : s.regs.rdx.toNat = n)
    (h : ∀ (rcx r11 : BitVec 64) (c : Nat), 1 ≤ c → c ≤ n →
      Eventually (Proc.step sparseImage) P
        ⟨⟨{ s with regs := (sysRegs s.regs rcx r11 (BitVec.ofNat 64 c)) },
          sparseProg.toExecutable.addrOf (k + 1)⟩,
          { os with out := os.out ++ [(1, (bs.drop w).take c)] }, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf k⟩, os, none⟩ :=
  eventually_syscall sparseImage_exe hk fun r11 =>
    sys_write_core hm hl w n hwn hn _ r11 hrax hrdi hrsi hrdx fun c h1 h2 => h _ r11 c h1 h2

theorem sys_read_core {img : Image} {os : OS} {s : MachineData} {R : OS → MachineData → Prop}
    {E : Nat → Prop} {bs : List UInt8} {F : Mem 64 → Prop}
    (hm : s.dmem =⋆ Eq (bs.At inbufA) ⋆ F) (hbl : bs.length = bufCap) (rcx r11 : BitVec 64)
    (hrax : s.regs.rax.toNat = 0) (hrdi : s.regs.rdi.toNat = 0)
    (hrsi : s.regs.rsi.toBitVec = inbufA) (hrdx : s.regs.rdx.toNat = bufCap)
    (h : ∀ c : Nat, ReadCount os.stdin.length bufCap c →
      R { os with stdin := os.stdin.drop c }
        { s with regs := (sysRegs s.regs rcx r11 (BitVec.ofNat 64 c)),
                 dmem := s.dmem.storeBytes inbufA (os.stdin.take c) }) :
    Syscall img os { s with regs := exitRegs s.regs rcx r11 } R E := by
  unfold Syscall
  simp only [exitRegs, Reg64s.set64, hrax]
  refine ⟨hrdi, ?_, fun c hc => ?_⟩
  · unfold Mapped
    rw [hrsi, hrdx]
    have := bytes_load hm 0 bufCap (by rw [hbl]; decide) (by rw [hbl]; decide)
    simp only [BitVec.add_zero] at this
    rw [this]; rfl
  · rw [hrdx] at hc
    have := h c hc
    simp only [sysRegs, Reg64s.set64] at this
    rw [hrsi]
    exact this

/-- `read(0, inbuf, INCAP)`: any `c` bytes the operating system may return are stored at
`inbuf`. -/
theorem sparse_sys_read {k : Nat} (hk : sparseProg[k]? = some syscallD) {P : Proc → Prop}
    {os : OS} {s : MachineData} {bs : List UInt8} {F : Mem 64 → Prop}
    (hm : s.dmem =⋆ Eq (bs.At inbufA) ⋆ F) (hbl : bs.length = bufCap)
    (hrax : s.regs.rax.toNat = 0) (hrdi : s.regs.rdi.toNat = 0)
    (hrsi : s.regs.rsi.toBitVec = inbufA) (hrdx : s.regs.rdx.toNat = bufCap)
    (h : ∀ (rcx r11 : BitVec 64) (c : Nat), ReadCount os.stdin.length bufCap c →
      Eventually (Proc.step sparseImage) P
        ⟨⟨{ s with regs := (sysRegs s.regs rcx r11 (BitVec.ofNat 64 c)),
                   dmem := s.dmem.storeBytes inbufA (os.stdin.take c) },
          sparseProg.toExecutable.addrOf (k + 1)⟩,
          { os with stdin := os.stdin.drop c }, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf k⟩, os, none⟩ :=
  eventually_syscall sparseImage_exe hk fun r11 =>
    sys_read_core hm hbl _ r11 hrax hrdi hrsi hrdx fun c hc => h _ r11 c hc

end Track4.Sp.IO
