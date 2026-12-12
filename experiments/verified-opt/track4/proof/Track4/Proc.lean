import Kraken.X64.OmniSemantics

/-!
# A Linux process running a static executable: the operating-system model

This file is part of track 4's trusted base, together with Kraken's x86-64 semantics, the
decoder (`Track4/Decode.lean`) and the ELF loader (`Track4/Elf.lean`).

A process (`Proc`) is a Kraken machine state, what the operating system holds for it (`OS`: the
unread standard input and every `write` so far), and its exit status once it has exited. A step
(`Proc.step`) is one Kraken step of the image's code. Kraken hands a `syscall` instruction to the
environment (`Effects.syscall`), and `Syscall` is that environment. It models the four calls the
track-4 runtime makes:

* `read(0, buf, len)` returns any number of bytes from 1 to the smaller of `len` and what is left
  of standard input, and 0 at end of input or when `len` is 0;
* `write(fd, buf, len)` for `fd` 1 or 2 writes any number of bytes from 1 to `len` (0 when `len` is
  0) and records them;
* `mmap(0, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0)` returns any
  page-aligned address whose `len` bytes, rounded up to whole pages, are unmapped, lie in user
  space and are outside the code. Those bytes become mapped and zero;
* `exit` and `exit_group` end the process with status `rdi mod 256`.

Every result the kernel may choose is quantified universally: a theorem of the form
`Eventually (Proc.step img) Q σ` covers every partial read and write and every address `mmap`
may return. The model is otherwise conservative, because whatever it does not describe has no
successor (`False`). That covers any other system call or argument, a buffer that is not entirely
mapped (or not writable, for `read`), a write to a read-only segment, and every Kraken fault.
A proof must therefore show that none of these happens.

**Named environment assumptions.** There are no signals (so no `EINTR`), and the kernel does not
run out of memory: `mmap` succeeds. The stack is the one `EntryState` describes. Kraken itself does
not model page permissions, so `Proc.step` enforces the read-only segments by checking every
write's span (`Kraken.Effects.require_write_access`). Code is not in Kraken's data memory, so reading or
writing it is a fault.
-/

namespace Track4

open Kraken (AddressBound)

/-- A loaded executable: its code, the initial contents of its data segments, which of their
address ranges are read-only, and its entry point. Built by `Track4.load` from the ELF's bytes. -/
structure Image where
  /-- The decoded code, placed at its addresses. -/
  exe : Executable
  /-- The first address after the code. -/
  codeEnd : Nat
  /-- The data segments: each start address and the bytes it holds (file bytes, then zeros). -/
  segments : List (Nat × List UInt8)
  /-- The address ranges `[lo, hi)` that may not be written. -/
  readOnly : List (Nat × Nat)
  /-- The entry point. -/
  entry : Int64

/-- The initial data memory: every data segment's bytes at its addresses. -/
def Image.dataMem (img : Image) : DataMem :=
  img.segments.foldl (fun m seg => Mem.storeBytes m (BitVec.ofNat 64 seg.1) seg.2) ∅

/-- The code occupies `[codeStart, codeEnd)`. -/
def Image.codeStart (img : Image) : Nat := img.exe.startAddr.toUInt64.toNat

/-- `[lo, lo + n)` and `[lo', hi')` do not meet. -/
def Apart (lo n lo' hi' : Nat) : Prop := lo + n ≤ lo' ∨ hi' ≤ lo

/-- A write to `span` misses every read-only range of the image. -/
def Image.Writable (img : Image) (span : Std.Rco AddressBound) : Prop :=
  ∀ r ∈ img.readOnly, span.upper.val ≤ r.1 ∨ r.2 ≤ span.lower.val

/-- What the operating system holds for the process: the standard input not yet read, and each
`write` so far, in order, as its file descriptor and the bytes written. -/
structure OS where
  stdin : List UInt8
  out : List (Nat × List UInt8)

/-- A process: the machine, the operating system's part, and the exit status once it has exited. -/
structure Proc where
  m : MachineState
  os : OS
  exit : Option Nat

/-- The page size. -/
def pageSize : Nat := 4096

/-- The end of the user half of the address space (47-bit user addresses). -/
def userTop : Nat := 2 ^ 47

/-- `n` rounded up to whole pages. -/
def pageRound (n : Nat) : Nat := (n + pageSize - 1) / pageSize * pageSize

/-- `mmap` may return `a` for `n` bytes: `a` is page aligned and nonzero, and the `n` bytes,
rounded up to whole pages, are in user space, outside the code, and not mapped. -/
def Image.Fresh (img : Image) (mem : DataMem) (a n : Nat) : Prop :=
  a % pageSize = 0 ∧ 0 < a ∧ a + pageRound n ≤ userTop ∧
  Apart a (pageRound n) img.codeStart img.codeEnd ∧
  ∀ i < pageRound n, mem.get? (BitVec.ofNat 64 (a + i)) = none

/-- How many bytes `read` may return when `avail` bytes of input are left and `len` are asked
for: 0 at end of input or for an empty request, and otherwise from 1 to the smaller of the two. -/
def ReadCount (avail len n : Nat) : Prop :=
  if avail = 0 ∨ len = 0 then n = 0 else 1 ≤ n ∧ n ≤ min avail len

/-- How many bytes `write` may write when `len` are asked for. -/
def WriteCount (len n : Nat) : Prop :=
  if len = 0 then n = 0 else 1 ≤ n ∧ n ≤ len

/-- `len` bytes from `a` are mapped. -/
def Mapped (mem : DataMem) (a : BitVec 64) (len : Nat) : Prop :=
  (Mem.loadBytes mem a len).isSome

/-- The system call `s` asks for, as the kernel carries it out. The number is in `rax` and the
arguments in `rdi`, `rsi`, `rdx`, `r10`, `r8` and `r9`. The result goes in `rax`, and every other
register is preserved (`rcx` and `r11` were already replaced by the `syscall` instruction itself).
`resume os' s'` continues the process after the call, and `exit c` ends it with status `c`. -/
def Syscall (img : Image) (os : OS) (s : MachineData) (resume : OS → MachineData → Prop)
    (exit : Nat → Prop) : Prop :=
  let r := s.regs
  let result (v : Nat) (s : MachineData) : MachineData :=
    { s with regs := s.regs.set64 .rax (BitVec.ofNat 64 v) }
  match r.rax.toNat with
  | 0 => -- read
    r.rdi.toNat = 0 ∧ Mapped s.dmem r.rsi.toBitVec r.rdx.toNat ∧
    img.Writable ⟨r.rsi.toBitVec.toFin.castSucc, ⟨min (r.rsi.toNat + r.rdx.toNat) (2 ^ 64), by
      simp only [UInt64.size]; omega⟩⟩ ∧
    ∀ n, ReadCount os.stdin.length r.rdx.toNat n →
      resume { os with stdin := os.stdin.drop n }
        (result n { s with dmem := Mem.storeBytes s.dmem r.rsi.toBitVec (os.stdin.take n) })
  | 1 => -- write
    (r.rdi.toNat = 1 ∨ r.rdi.toNat = 2) ∧
    ∃ bs, Mem.loadBytes s.dmem r.rsi.toBitVec r.rdx.toNat = some bs ∧
      ∀ n, WriteCount r.rdx.toNat n →
        resume { os with out := os.out ++ [(r.rdi.toNat, bs.take n)] } (result n s)
  | 9 => -- mmap
    r.rdi.toNat = 0 ∧ 0 < r.rsi.toNat ∧ r.rdx.toNat = 3 ∧ r.r10.toNat = 0x22 ∧
    r.r8.toNat = 2 ^ 64 - 1 ∧ r.r9.toNat = 0 ∧
    ∀ a, img.Fresh s.dmem a r.rsi.toNat →
      resume os (result a { s with
        dmem := (Mem.storeBytes s.dmem (BitVec.ofNat 64 a) (List.replicate (pageRound r.rsi.toNat) 0)) })
  | 60 | 231 => exit (r.rdi.toNat % 256) -- exit, exit_group
  | _ => False

/-- Every outcome of the effects `e` of one step satisfies `post`, with the system calls carried
out by `Syscall`, and nothing faults. -/
def Sys (img : Image) (post : Proc → Prop) : OS → Effects → Prop
  | os, .done ms => post ⟨ms, os, none⟩
  | _, .unimplemented _ => False
  | _, .gp_unaligned .. => False
  | _, .divide_error => False
  | _, .unaligned_sp .. => False
  | _, .nonmem_load .. => False
  | _, .nonmem_store .. => False
  | os, @Kraken.Effects.undefined _ α _ cont => ∀ v : α, Sys img post os (cont v)
  | os, .require_read_access _ ok => Sys img post os (ok ())
  | os, .require_write_access span ok => img.Writable span ∧ Sys img post os (ok ())
  | os, .require_exec_access _ ok => Sys img post os (ok ())
  | os, .syscall s k =>
    Syscall img os s (fun os' s' => Sys img post os' (k s'))
      (fun c => post ⟨⟨s, 0⟩, os, some c⟩)

/-- One step of a running process: every outcome satisfies `Q`. An exited process takes no
step. -/
def Proc.step (img : Image) (σ : Proc) (Q : Proc → Prop) : Prop :=
  σ.exit = none ∧ Sys img Q σ.os (img.exe.step σ.m .done)

/-- The process `σ` as Linux starts the image with `stdin` on standard input and a stack of
`stackBytes` bytes. `rsp` is 16-byte aligned, and the stack is the `stackBytes` bytes below it,
with any contents. They lie in user space, apart from the code and the data segments, and are
the only memory besides the segments. The direction flag is clear. Every other register, flag and
vector register may hold anything. -/
structure EntryState (img : Image) (stdin : List UInt8) (stackBytes : Nat) (σ : Proc) : Prop where
  pc : σ.m.pc = img.entry
  os : σ.os = ⟨stdin, []⟩
  running : σ.exit = none
  df : σ.m.data.df = false
  aligned : σ.m.data.regs.rsp.toNat % 16 = 0
  stackLow : stackBytes ≤ σ.m.data.regs.rsp.toNat
  stackHigh : σ.m.data.regs.rsp.toNat ≤ userTop
  stackApartCode : Apart (σ.m.data.regs.rsp.toNat - stackBytes) stackBytes img.codeStart img.codeEnd
  stackApartData : ∀ seg ∈ img.segments,
    Apart (σ.m.data.regs.rsp.toNat - stackBytes) stackBytes seg.1 (seg.1 + seg.2.length)
  mem : ∃ stack : List UInt8, stack.length = stackBytes ∧
    σ.m.data.dmem = Mem.storeBytes img.dataMem
      (σ.m.data.regs.rsp.toBitVec - BitVec.ofNat 64 stackBytes) stack

/-! ## The text format of the harness's input and output -/

/-- A number in decimal, with a leading `-` when it is negative. -/
def decimal (x : Int) : List UInt8 :=
  (if x < 0 then [45] else []) ++ (Nat.toDigits 10 x.natAbs).map (fun c => c.toNat.toUInt8)

/-- Numbers in the text format of the harness's input and output (`io_stdio.c`, and
`freestanding.c` in track 4): each in decimal, followed by a newline. -/
def decimalLines (xs : List Int) : List UInt8 :=
  xs.flatMap fun x => decimal x ++ [10]

/-- Everything the process wrote went to standard output, and it was `bytes`. -/
def WroteExactly (os : OS) (bytes : List UInt8) : Prop :=
  (∀ w ∈ os.out, w.1 = 1) ∧ (os.out.flatMap (·.2)) = bytes

end Track4
