import Track4.Decode

/-!
# Testing `Track4.decodeText` against objdump

Usage: `decodercheck ELF OBJDUMP.tsv`, where the `.tsv` file is produced by
`python3 -I check/objdump_boundaries.py ELF`. The test

1. reads the ELF and extracts `.text` (its file bytes and address) with a small ELF64 section
   header reader;
2. decodes all of it with `Track4.decodeText` (no external labels);
3. walks the decoded directives and objdump's lines in parallel, checking for every instruction
   that its address and length agree with objdump's boundaries and that its rendering (`render`)
   equals objdump's normalised text;
4. checks that every label sits immediately before the instruction at its address and that the
   labels are exactly objdump's targets of direct `jcc`/`jmp` instructions inside the region;
   numeric `jmp`/`call` displacements are checked through the rendering, which prints their
   absolute target as objdump does.

With a third argument (a file of `start end` hexadecimal pairs tiling `.text`, as written by
`gen_chunks.py --regions`), each region is decoded separately.

`render` is this file's own AT&T printer, written to match objdump's conventions (width suffixes
only when no register operand fixes the width, `movzbl`-style extension mnemonics, `$imm` as the
unsigned pattern, signed displacements, `movabs` for the 10-byte form, and so on). It is
independent of Kraken's printers. Once `Kraken.X64.PrintATT` prints the new constructors, a
second renderer `fun d => Kraken.X64.ATT.directive d` with its own normaliser can be plugged in
at `Renderer` below.
-/

open Track4

/-! ## Rendering -/

def hexN (n : Nat) : String := "0x" ++ Track4.hex n

def reg64Name : Reg64 → String
  | .rax => "rax" | .rbx => "rbx" | .rcx => "rcx" | .rdx => "rdx"
  | .rsi => "rsi" | .rdi => "rdi" | .rsp => "rsp" | .rbp => "rbp"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

def isNumbered : Reg64 → Bool
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- The name of a 64-bit register at width `w`. -/
def lowName (r : Reg64) : Width → String
  | .W64 => reg64Name r
  | .W32 => if isNumbered r then reg64Name r ++ "d" else "e" ++ (reg64Name r).drop 1
  | .W16 => if isNumbered r then reg64Name r ++ "w" else ((reg64Name r).drop 1).copy
  | .W8 =>
    if isNumbered r then reg64Name r ++ "b" else
    match r with
    | .rax => "al" | .rbx => "bl" | .rcx => "cl" | .rdx => "dl"
    | .rsi => "sil" | .rdi => "dil" | .rsp => "spl" | .rbp => "bpl"
    | _ => "?"

def regS {w : Width} (r : Reg w) : String :=
  "%" ++ match r with
  | .low r w => lowName r w
  | .ah => "ah" | .bh => "bh" | .ch => "ch" | .dh => "dh"

def mmIdx : RegMm → Nat
  | .mm0 => 0 | .mm1 => 1 | .mm2 => 2 | .mm3 => 3 | .mm4 => 4 | .mm5 => 5 | .mm6 => 6
  | .mm7 => 7 | .mm8 => 8 | .mm9 => 9 | .mm10 => 10 | .mm11 => 11 | .mm12 => 12
  | .mm13 => 13 | .mm14 => 14 | .mm15 => 15 | _ => 99

def avxS {w : AvxWidth} (r : AvxReg w) : String :=
  match r with
  | .xmm m => s!"%xmm{mmIdx m}" | .ymm m => s!"%ymm{mmIdx m}" | .zmm m => s!"%zmm{mmIdx m}"

/-- An immediate: the stored `Int64` as an unsigned 64-bit number. -/
def immS : ConstExpr → String
  | .int64 i => "$" ++ hexN i.toUInt64.toNat
  | _ => "$?"

def dispS : ConstExpr → String
  | .int64 i => if i.toInt < 0 then "-" ++ hexN (-i.toInt).toNat
    else if i.toInt == 0 then "" else hexN i.toInt.toNat
  | _ => "?"

def scaleN : Width → Nat | .W8 => 1 | .W16 => 2 | .W32 => 4 | .W64 => 8

def addrS (a : AddrExpr) : String :=
  let base := match a.base with
    | some (.reg r) => "%" ++ reg64Name r | some .rip => "%rip" | none => ""
  let idx := match a.idx with
    | some ⟨r, s⟩ => s!",%{reg64Name r},{scaleN s}" | none => ""
  if a.base.isNone && a.idx.isNone then (match a.disp with
    | .int64 i => hexN i.toUInt64.toNat | _ => "?")
  else s!"{dispS a.disp}({base}{idx})"

def rmS {w : Width} : RegOrMem w → String
  | .reg r => regS r
  | .mem a => addrS a

def isMem {w : Width} : RegOrMem w → Bool
  | .mem _ => true | .reg _ => false

def opS {w : Width} : Operand w → String
  | .regOrMem x => rmS x
  | .imm e => immS e

def isImm {w : Width} : Operand w → Bool
  | .imm _ => true | _ => false

def avxRmS {w : AvxWidth} : AvxRegOrMem w → String
  | .avx r => avxS r
  | .mem a => addrS a

def ccS : CondCode → String
  | .o => "o" | .no => "no" | .c => "b" | .nc => "ae" | .z => "e" | .nz => "ne"
  | .be => "be" | .a => "a" | .s => "s" | .ns => "ns" | .p => "p" | .np => "np"
  | .l => "l" | .ge => "ge" | .le => "le" | .g => "g"

def sfx : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "l" | .W64 => "q"

/-- A label `L<hex>` as objdump prints a direct branch target. -/
def labelS (l : String) : String := (l.drop 1).copy

def countS : ShiftCountExpr → String
  | .cl => "%cl"
  | .imm8 e => immS e

/-- The absolute target of a numeric relative branch at `addr` of length `len`. -/
def relTarget (addr len : Nat) (d : Int64) : String :=
  Track4.hex ((addr + len + d.toUInt64.toNat) % 2 ^ 64)

/-- objdump's text for a general-purpose operation at `addr` of length `len`. -/
def operationS {w : Width} (addr len : Nat) (op : Operation w) : String :=
  -- a binary operation: suffixed when the destination is memory and the source an immediate
  let bin (mn : String) (d : RegOrMem w) (x : Operand w) :=
    let mn := if isMem d && isImm x then mn ++ sfx w else mn
    s!"{mn} {opS x},{rmS d}"
  let un (mn : String) (d : RegOrMem w) := s!"{if isMem d then mn ++ sfx w else mn} {rmS d}"
  let sh (mn : String) (d : RegOrMem w) (c : ShiftCountExpr) :=
    s!"{if isMem d then mn ++ sfx w else mn} {countS c},{rmS d}"
  match op with
  | .mov d x =>
    if len == 10 && !isMem d then s!"movabs {opS x},{rmS d}" else bin "mov" d x
  | .movsx (w' := w') d x =>
    if w' == .W32 then s!"movslq {rmS x},{rmS d}" else s!"movs{sfx w'}{sfx w} {rmS x},{rmS d}"
  | .movzx (w' := w') d x => s!"movz{sfx w'}{sfx w} {rmS x},{rmS d}"
  | .cbw => match w with | .W16 => "cbtw" | .W32 => "cwtl" | .W64 => "cltq" | .W8 => "?"
  | .cwd => match w with | .W16 => "cwtd" | .W32 => "cltd" | .W64 => "cqto" | .W8 => "?"
  | .push x => s!"push {opS x}"
  | .pop d => s!"pop {rmS d}"
  | .setcc cc d => s!"set{ccS cc} {rmS d}"
  | .cmovcc cc d x => s!"cmov{ccS cc} {rmS x},{regS d}"
  | .lea d a => s!"lea {addrS a},{regS d}"
  | .add d x => bin "add" d x | .adc d x => bin "adc" d x | .sub d x => bin "sub" d x
  | .sbb d x => bin "sbb" d x | .and d x => bin "and" d x | .or d x => bin "or" d x
  | .xor d x => bin "xor" d x
  | .cmp a b => bin "cmp" a b
  | .test a b => bin "test" a b
  | .inc d => un "inc" d | .dec d => un "dec" d | .neg d => un "neg" d | .not d => un "not" d
  | .mul x => un "mul" x | .imul1 x => un "imul" x | .div x => un "div" x | .idiv x => un "idiv" x
  | .imul none a b => s!"imul {opS b},{rmS a}"
  | .imul (some d) a b => s!"imul {opS b},{rmS a},{rmS d}"
  | .shl d c => sh "shl" d c | .shr d c => sh "shr" d c | .sar d c => sh "sar" d c
  | .rol d c => sh "rol" d c | .ror d c => sh "ror" d c | .rcl d c => sh "rcl" d c
  | .rcr d c => sh "rcr" d c
  | .bsr d x => s!"bsr {rmS x},{regS d}"
  | .popcnt d x => s!"popcnt {rmS x},{regS d}"
  | .bts d x => bin "bts" d x
  | .btc d x => bin "btc" d x
  | .jcc cc l => s!"j{ccS cc} {labelS l}"
  | .jmp (.rel (.sub (.label l) .after_current_instruction)) => s!"jmp {labelS l}"
  | .jmp (.rel (.int64 d)) => s!"jmp {relTarget addr len d}"
  | .call (.rel (.int64 d)) => s!"call {relTarget addr len d}"
  | .jmp (.reg r) => s!"jmp *{regS r}" | .jmp (.mem a) => s!"jmp *{addrS a}"
  | .call (.reg r) => s!"call *{regS r}" | .call (.mem a) => s!"call *{addrS a}"
  | .ret => "ret"
  | .syscall => "syscall"
  | .nop n => s!"nop {n}"
  | _ => "<unrendered>"

def avxOperationS {w : AvxWidth} (op : AvxOperation w) : String :=
  let two (mn : String) (d x : AvxRegOrMem w) := s!"{mn} {avxRmS x},{avxRmS d}"
  let twoR (mn : String) (d : AvxReg w) (x : AvxRegOrMem w) := s!"{mn} {avxRmS x},{avxS d}"
  let mv (n : Width) := if n == .W64 then "movq" else "movd"
  match op with
  | .movups d x => two "movups" d x | .movaps d x => two "movaps" d x
  | .movdqu d x => two "movdqu" d x | .movdqa d x => two "movdqa" d x
  | .movsd d x => two "movsd" d x
  | .paddd d x => two "paddd" d x | .paddq d x => two "paddq" d x
  | .psubd d x => two "psubd" d x | .psubq d x => two "psubq" d x
  | .pxor d x => two "pxor" d x | .por d x => two "por" d x | .pand d x => two "pand" d x
  | .pandn d x => two "pandn" d x | .pcmpeqd d x => two "pcmpeqd" d x
  | .pcmpgtq d x => two "pcmpgtq" d x | .pminsd d x => two "pminsd" d x
  | .pabsd d x => two "pabsd" d x | .pshufb d x => two "pshufb" d x
  | .pblendvb d x => s!"pblendvb %xmm0,{avxRmS x},{avxRmS d}"
  | .pshufd d x i => s!"pshufd {immS i},{avxRmS x},{avxRmS d}"
  | .palignr d x i => s!"palignr {immS i},{avxRmS x},{avxRmS d}"
  | .pmovsxdq d x => twoR "pmovsxdq" d x
  | .movddup d x => twoR "movddup" d x
  | .psrldq d i => s!"psrldq {immS i},{avxS d}"
  | .pinsrq d x i => s!"pinsrq {immS i},{rmS x},{avxS d}"
  | .movIn n d x => s!"{mv n} {rmS x},{avxS d}"
  | .movOut n d x => s!"{mv n} {avxS x},{rmS d}"
  | .addsd d x => twoR "addsd" d x | .subsd d x => twoR "subsd" d x
  | .mulsd d x => twoR "mulsd" d x | .divsd d x => twoR "divsd" d x
  | .comisd a b => twoR "comisd" a b
  | .cvtsi2sd n d x =>
    let mn := if isMem x then "cvtsi2sd" ++ sfx n else "cvtsi2sd"
    s!"{mn} {rmS x},{avxS d}"
  | .cvttsd2si _ d x => s!"cvttsd2si {avxRmS x},{regS d}"
  | _ => "<unrendered>"

/-- A renderer turns a decoded directive and its length into the text it is compared with. -/
abbrev Renderer := (addr : Nat) → Directive → (len : Nat) → String

def render : Renderer := fun addr d len =>
  match d with
  | .instr (.regular _ _ op) => operationS addr len op
  | .instr (.avx _ _ op) => avxOperationS op
  | .byteArray b => if b.toList == [0xf4] then "hlt" else "<bytes>"
  | .label l => l ++ ":"
  | .word .. => "<word>"

/-- objdump's spellings of the no-ops, after normalisation. -/
def isNopText (t : String) : Bool :=
  t == "nop" || t.startsWith "nopl " || t.startsWith "nopw " || t.startsWith "cs nopw " ||
    t.startsWith "data16 cs nopw " || t == "xchg %ax,%ax"

/-! ## ELF -/

def le (b : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (b.get! (off + i)).toNat) 0

/-- The file bytes and address of the section called `name` of an ELF64 file. -/
def section? (elf : ByteArray) (name : String) : Option (List UInt8 × Nat) := Id.run do
  let shoff := le elf 0x28 8
  let shentsize := le elf 0x3a 2
  let shnum := le elf 0x3c 2
  let shstrndx := le elf 0x3e 2
  let hdr (i : Nat) := shoff + i * shentsize
  let strOff := le elf (hdr shstrndx + 0x18) 8
  for i in [0:shnum] do
    let h := hdr i
    let nm := le elf h 4
    let s := String.ofList ((List.range 32).map (fun k => Char.ofNat (elf.get! (strOff + nm + k)).toNat)
      |>.takeWhile (· != '\x00'))
    if s == name then
      let addr := le elf (h + 0x10) 8
      let off := le elf (h + 0x18) 8
      let size := le elf (h + 0x20) 8
      return some ((elf.extract off (off + size)).toList, addr)
  return none

/-! ## The check -/

structure Line where
  addr : Nat
  len : Nat
  text : String

def parseHex (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def parseLine (l : String) : Option Line :=
  match l.splitOn "\t" with
  | [a, n, t] => some ⟨parseHex a, n.toNat!, t⟩
  | _ => none

/-- Objdump's direct `j*` branch targets (the hexadecimal operand), in the region `[lo, hi)`;
these are exactly the branches the decoder must put in label form. -/
def objdumpLabelTarget? (lo hi : Nat) (t : String) : Option Nat :=
  match t.splitOn " " with
  | [mn, arg] =>
    if mn.startsWith "j" && !arg.startsWith "*" && arg.all Char.isHexDigit then
      let t := parseHex arg
      if lo ≤ t && t < hi then some t else none
    else none
  | _ => none

/-- Region boundaries: one `start end` pair of hexadecimal addresses per line. -/
def parseRegion (l : String) : Option (Nat × Nat) :=
  match l.splitOn " " with
  | [a, b] => some (parseHex a, parseHex b)
  | _ => none

/-- Decode `[lo, hi)` (the bytes `bs`) and compare it with objdump's lines for that range.
Returns the number of instructions checked, of labels, and of disagreements. -/
def checkRegion (bs : List UInt8) (lo hi : Nat) (lines : List Line) (quiet : Bool) :
    IO (Nat × Nat × Nat) := do
  let decoded ← match decodeText bs lo with
    | .ok ds => pure ds
    | .error e => IO.println s!"region {hexN lo}-{hexN hi}: decode error: {e}"; return (0, 0, 1)
  let mut addr := lo
  let mut pending : List String := []   -- labels waiting for their instruction
  let mut labels : List Nat := []
  let mut rest := lines
  let mut checked := 0
  let mut bad := 0
  for (d, size) in decoded do
    if let .label l := d then
      if size != 0 then IO.println s!"label {l} with size {size}"; bad := bad + 1
      pending := l :: pending
      continue
    for l in pending do
      if l != addrLabel addr then
        IO.println s!"label {l} placed before the instruction at {hexN addr}"; bad := bad + 1
    if !pending.isEmpty then labels := addr :: labels
    pending := []
    match rest with
    | [] => IO.println s!"{hexN addr}: decoded beyond objdump's last instruction"; bad := bad + 1
    | o :: os =>
      rest := os
      checked := checked + 1
      let mine := render addr d size
      let textOk := match d with
        | .instr (.regular _ _ (.nop n)) => n == size && isNopText o.text
        | _ => mine == o.text
      if o.addr != addr || o.len != size || !textOk then
        bad := bad + 1
        if !quiet || bad ≤ 50 then
          IO.println s!"{hexN addr} len {size} `{mine}`  vs objdump {hexN o.addr} len {o.len} `{o.text}`"
    addr := addr + size
  if !rest.isEmpty then IO.println s!"{rest.length} objdump lines left over"; bad := bad + 1
  if addr != hi then IO.println s!"region {hexN lo}: decoded length differs"; bad := bad + 1
  let expected := sortDedup (lines.filterMap (fun o => objdumpLabelTarget? lo hi o.text))
  let got := sortDedup labels
  if expected != got then
    IO.println s!"region {hexN lo}: labels differ from objdump's in-region jump targets: {expected.length} vs {got.length}"
    bad := bad + 1
  return (checked, got.length, bad)

/-- A decoded directive and its size as a Lean term (for `gen_chunks.py`): the derived `Repr`,
except for byte arrays, whose `Repr` is opaque. -/
def termOf (d : Directive × Nat) : String :=
  match d.1 with
  | .byteArray b => s!"(Kraken.Directive.byteArray (ByteArray.mk #{b.toList}), {d.2})"
  -- the derived `Repr` omits the implicit source width of `movsx`/`movzx`
  | .instr (.regular aw w (.movsx (w' := w') x y)) => ext "movsx" aw w w' x y
  | .instr (.regular aw w (.movzx (w' := w') x y)) => ext "movzx" aw w w' x y
  | _ => (repr d).pretty 1000000
where
  r {α : Type} [Repr α] (a : α) : String := (reprArg a).pretty 1000000
  ext {w w' : Width} (mn : String) (aw : Width) (w0 : Width) (w1 : Width) (x : RegOrMem w)
      (y : RegOrMem w') : String :=
    s!"(Kraken.Directive.instr (Instr.regular {r aw} {r w0} (@Operation.{mn} {r w0} {r w1} {r x} {r y})), {d.2})"

/-- `decodercheck --print ELF REGIONS`: for each region, a line `#region START END` (hexadecimal)
followed by its decoded directives as Lean terms, one per line. -/
def printRegions (elfPath regionsPath : String) : IO UInt32 := do
  let elf ← IO.FS.readBinFile elfPath
  let some (bytes, base) := section? elf ".text" | IO.eprintln "no .text"; return 1
  let regions := (← IO.FS.lines regionsPath).toList.filterMap parseRegion
  for (lo, hi) in regions do
    match decodeText ((bytes.drop (lo - base)).take (hi - lo)) lo with
    | .error e => IO.eprintln s!"region {hexN lo}: {e}"; return 1
    | .ok ds =>
      IO.println s!"#region {Track4.hex lo} {Track4.hex hi}"
      for d in ds do IO.println (termOf d)
  return 0

/-- `decodercheck ELF OBJDUMP.tsv [REGIONS]`: decode `.text` as one region, or as each region
of the `REGIONS` file (which must tile `.text`), and compare with objdump. -/
def main (args : List String) : IO UInt32 := do
  let (elfPath, tsvPath, regionsPath?) ← match args with
    | ["--print", e, r] => return (← printRegions e r)
    | [e, t] => pure (e, t, none)
    | [e, t, r] => pure (e, t, some r)
    | _ => IO.eprintln "usage: decodercheck ELF OBJDUMP.tsv [REGIONS]"; return 2
  let elf ← IO.FS.readBinFile elfPath
  let some (bytes, base) := section? elf ".text" | IO.eprintln "no .text"; return 1
  let hi := base + bytes.length
  let lines := (← IO.FS.lines tsvPath).toList.filterMap parseLine
  let regions ← match regionsPath? with
    | none => pure [(base, hi)]
    | some r => pure ((← IO.FS.lines r).toList.filterMap parseRegion)
  let mut bad := 0
  let mut next := base
  for (lo, h) in regions do
    if lo != next then IO.println s!"regions do not tile .text at {hexN lo}"; bad := bad + 1
    next := h
  if next != hi then IO.println "regions do not end at the end of .text"; bad := bad + 1
  let t0 ← IO.monoMsNow
  let mut checked := 0
  let mut labels := 0
  for (lo, h) in regions do
    let bs := (bytes.drop (lo - base)).take (h - lo)
    let ls := lines.filter (fun o => lo ≤ o.addr && o.addr < h)
    let (c, l, b) ← checkRegion bs lo h ls (regions.length == 1)
    checked := checked + c; labels := labels + l; bad := bad + b
  let t1 ← IO.monoMsNow
  if checked != lines.length then IO.println "not every objdump line was checked"; bad := bad + 1
  IO.println s!"{elfPath}: {bytes.length} bytes, {regions.length} regions, {checked} instructions checked, {labels} labels, {bad} disagreements ({t1 - t0} ms)"
  return (if bad == 0 then 0 else 1)
