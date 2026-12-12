import Track4.Proc
import Track4.Decode

/-!
# The ELF loader model

`load elf` is what Linux's ELF loader does with a static, non-PIE x86-64 executable (ELF64,
little-endian, `ET_EXEC`, machine `EM_X86_64`), in as far as track 4 depends on it. It is part
of track 4's trusted base.

* There must be exactly one executable `PT_LOAD` segment, mapped readable and executable, with no
  zero fill. Its file bytes are decoded (`Track4.decodeText`) and placed at its virtual address.
  They are not in Kraken's data memory, so reading or writing code is a fault.
* The code is decoded in pieces that start at the given split addresses (one piece per function
  in practice: the kernel cannot decode the whole segment in one go). The split addresses are a
  parameter, not something read from the file, and every choice that loads gives a sound model:
  each piece is decoded from its first byte, an instruction may not run past the end of its
  piece, and the decoded instructions are exactly what the processor executes when it reaches
  their addresses. Execution that reaches an address where no decoded instruction starts makes
  no progress in Kraken (the process stays where it is and never exits).
* Every other `PT_LOAD` segment is data: its file bytes at its virtual address, followed by zeros
  up to its memory size. A segment without `PF_W` is read-only memory (`MachineData.rom`).
* The entry point is `e_entry`.

The model maps exactly the bytes of each segment. Linux maps whole pages, so it maps more, and
the extra bytes only allow behaviour that the model treats as a fault. Program headers other than
`PT_LOAD` (note, `GNU_STACK`, `GNU_PROPERTY`) are ignored.
-/

namespace Track4

/-- The `n`-byte little-endian number at offset `off`. -/
def leNat (bs : List UInt8) (off n : Nat) : Nat :=
  ((bs.drop off).take n).foldr (fun b acc => acc * 256 + b.toNat) 0

/-- A program header's fields that the loader reads. -/
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat

/-- The program header at offset `off`. -/
def phdrAt (elf : List UInt8) (off : Nat) : Phdr where
  type := leNat elf off 4
  flags := leNat elf (off + 4) 4
  offset := leNat elf (off + 8) 8
  vaddr := leNat elf (off + 16) 8
  filesz := leNat elf (off + 32) 8
  memsz := leNat elf (off + 40) 8

/-- The file bytes of a segment. -/
def Phdr.bytes (h : Phdr) (elf : List UInt8) : List UInt8 := (elf.drop h.offset).take h.filesz

/-- A data segment's start address and bytes: its file bytes, then zeros up to its size. -/
def contents (elf : List UInt8) (h : Phdr) : Nat × List UInt8 :=
  (h.vaddr, h.bytes elf ++ List.replicate (h.memsz - h.filesz) 0)

/-- Decode the code `bytes` starting at address `base`, in pieces that start at `base` and at each
of the `splits`, which must increase and lie strictly inside the code. -/
def decodePieces : List UInt8 → Nat → List Nat → Except String (List (Directive × Nat))
  | bytes, base, [] => decodeText bytes base
  | bytes, base, s :: ss =>
    if base < s ∧ s - base < bytes.length then do
      let first ← decodeText (bytes.take (s - base)) base
      let rest ← decodePieces (bytes.drop (s - base)) s ss
      return first ++ rest
    else throw "bad split address"

/-- Load the executable `elf`, decoding its code in pieces split at `splits`, or fail. -/
def load (elf : List UInt8) (splits : List Nat) : Except String Image := do
  unless elf.take 4 = [0x7f, 0x45, 0x4c, 0x46] do throw "not an ELF file"
  unless leNat elf 4 1 = 2 ∧ leNat elf 5 1 = 1 do throw "not ELF64 little-endian"
  unless leNat elf 16 2 = 2 ∧ leNat elf 18 2 = 0x3e do throw "not an x86-64 ET_EXEC executable"
  let phoff := leNat elf 32 8
  let phentsize := leNat elf 54 2
  let phnum := leNat elf 56 2
  unless phentsize = 56 do throw "unexpected program header size"
  let loads := ((List.range phnum).map fun i => phdrAt elf (phoff + i * phentsize)).filter
    (·.type = 1)
  let (codeSegs, dataSegs) := loads.partition (fun h => h.flags % 2 = 1)
  let [code] := codeSegs | throw "expected exactly one executable segment"
  unless code.flags = 5 ∧ code.memsz = code.filesz ∧ code.offset + code.filesz ≤ elf.length do
    throw "unexpected code segment"
  unless dataSegs.all (fun h => h.flags % 2 = 0 ∧ h.filesz ≤ h.memsz ∧
      h.offset + h.filesz ≤ elf.length) do
    throw "unexpected data segment"
  let program ← decodePieces (code.bytes elf) code.vaddr splits
  -- All segments, code included, must be disjoint and below the end of user space.
  let ranges := (code.vaddr, code.vaddr + code.memsz) ::
    dataSegs.map fun h => (h.vaddr, h.vaddr + h.memsz)
  unless ranges.all (fun r => r.2 ≤ userTop) ∧
      ranges.Pairwise (fun r r' => r.2 ≤ r'.1 ∨ r'.2 ≤ r.1) do
    throw "overlapping segments"
  return {
    exe := { startAddr := Int64.ofNat code.vaddr,
             program := program.map fun (d, n) => ⟨d, n⟩ }
    codeEnd := code.vaddr + code.memsz
    segments := (dataSegs.filter (fun h => h.flags / 2 % 2 = 1)).map (contents elf)
    romSegments := (dataSegs.filter (fun h => h.flags / 2 % 2 = 0)).map (contents elf)
    entry := Int64.ofNat (leNat elf 24 8) }

end Track4
