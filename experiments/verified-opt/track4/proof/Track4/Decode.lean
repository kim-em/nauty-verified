import Kraken.X64.Syntax

/-!
# Track 4: the x86-64 instruction decoder

This file is part of track 4's trusted base. It turns the bytes of a code region (the `.text`
section of the track-4 ELFs, or a part of it) into a Kraken `Program`. The proof checks
`decodeText bytes base = .ok program` by kernel evaluation, so the decoder is written to
reduce well in the kernel: the input is a `List UInt8`, every function is total and structurally
recursive (loops take a fuel argument at least as large as the work), and bytes are read one at a
time from the front of the list.

**Scope.** The decoder accepts exactly the 64-bit-mode encodings listed below, which cover every
instruction of the two track-4 ELFs, and returns an error for anything else. It never guesses: an
unknown opcode, an unexpected prefix, a prefix combination outside the table, a `/digit` outside
a group's table, or a register operand where only memory is allowed (and vice versa) is an error.
The address size is always 64 bits (no `67` prefix is accepted).

Accepted prefixes: any sequence of `66`, `F2`, `F3` and `2E`, then an optional REX byte
(`40`–`4F`), then the opcode. At most one of `66`, `F2`, `F3` (repetitions of `66` allowed, as in
`66 66 2E 0F 1F …`). `2E` is accepted only on `0F 1F` (`cs nopw`). For general-purpose
instructions `66` is the operand-size override and `F2`/`F3` are rejected (except `F3 0F B8`
`popcnt`); for SSE instructions the prefix selects the instruction. `66` together with REX.W on a
general-purpose instruction is rejected. Instructions longer than 15 bytes are rejected.

General-purpose instructions (`v` = 16/32/64-bit by `66`/none/REX.W, `b` = 8-bit; 8-bit
register numbers 4–7 are `ah ch dh bh` without a REX prefix and `spl bpl sil dil` with one):

* `00`–`3D`: `add or adc sbb and sub xor cmp` in the forms `Eb,Gb  Ev,Gv  Gb,Eb  Gv,Ev  AL,Ib
  eAX,Iz`; `80 /k Eb,Ib`, `81 /k Ev,Iz`, `83 /k Ev,Ib` (sign-extended).
* `50+r push`, `58+r pop` (64-bit; `66` rejected); `6A push Ib` (sign-extended to 64 bits);
  `FF /6 push Ev` (64-bit).
* `63 /r movslq` (REX.W required), `0F B6/B7 movzx`, `0F BE/BF movsx` (`B7`/`BF` need a 32- or
  64-bit destination).
* `69 /r imul Gv,Ev,Iz`, `6B /r imul Gv,Ev,Ib`, `0F AF imul Gv,Ev`.
* `70+cc jcc rel8`, `0F 80+cc jcc rel32`, `E8 call rel32`, `E9 jmp rel32`, `EB jmp rel8`,
  `FF /2 call Ev`, `FF /4 jmp Ev` (64-bit), `C3 ret`.
* `84/85 test E,G`, `A8 test AL,Ib`, `A9 test eAX,Iz`, `F6 /0 test Eb,Ib`, `F7 /0 test Ev,Iz`.
* `88/89/8A/8B mov`, `B0+r mov r8,Ib`, `B8+r mov r,Iv` (`movabs` with REX.W), `C6 /0 mov Eb,Ib`,
  `C7 /0 mov Ev,Iz` (sign-extended).
* `8D lea Gv,M` (memory operand required).
* `98` `cbtw/cwtl/cltq` (Kraken `cbw`), `99` `cwtd/cltd/cqto` (Kraken `cwd`).
* `C0/C1 /k E,Ib`, `D0/D1 /k E,1`, `D2/D3 /k E,CL` with `k` = `rol ror rcl rcr shl shr - sar`
  (`/6` rejected).
* `F6/F7 /2 not, /3 neg, /4 mul, /5 imul (one operand), /6 div, /7 idiv`; `FE/FF /0 inc, /1 dec`.
* `0F 40+cc cmovcc Gv,Ev`, `0F 90+cc setcc Eb` (reg field must be 0).
* `0F BA /5 bts Ev,Ib`, `0F BA /7 btc Ev,Ib`, `0F BD bsr Gv,Ev`, `F3 0F B8 popcnt Gv,Ev`.
* `0F 05 syscall`.
* No-ops: `90` (no REX, optionally with `66`: `xchg %ax,%ax`) and `0F 1F /0` with any operand
  (and optionally `66`, `2E`): `nop`, `nopl`, `nopw`, `cs nopw`, `data16 cs nopw`. They decode to
  Kraken's `.nop n`, with `n` the instruction's length.
* `F4 hlt` decodes to a one-byte `.byteArray` directive, not an instruction. Executing `hlt` in
  user mode faults (#GP), and Kraken treats reaching a byte array as a fault, so this is the
  faithful (conservative) model; no proof can make progress through it.

SSE instructions (all 128-bit; `V`/`W` are an xmm register and an xmm register or memory operand;
REX.W must be clear except where noted):

* none: `0F 10/11 movups`, `0F 28/29 movaps`.
* `66`: `0F 2F comisd`, `0F 6E movd` / `movq` (REX.W) `V,E`, `0F 7E movd`/`movq` (REX.W) `E,V`,
  `0F 6F/7F movdqa`, `0F 70 pshufd`, `0F 73 /3 psrldq` (register only), `0F 76 pcmpeqd`,
  `0F D4 paddq`, `0F D6 movq W,V` (memory destination only), `0F DB pand`, `0F DF pandn`,
  `0F EB por`, `0F EF pxor`, `0F FA psubd`, `0F FB psubq`, `0F FE paddd`; `0F 38 00 pshufb`,
  `10 pblendvb`, `1E pabsd`, `25 pmovsxdq`, `37 pcmpgtq`, `39 pminsd`; `0F 3A 0F palignr`,
  `0F 3A 22 pinsrq` (REX.W required).
* `F2`: `0F 10/11 movsd`, `0F 12 movddup`, `0F 2A cvtsi2sd` (REX.W: 64-bit source),
  `0F 2C cvttsd2si` (REX.W: 64-bit destination), `0F 58 addsd`, `0F 59 mulsd`, `0F 5C subsd`,
  `0F 5E divsd`.
* `F3`: `0F 6F/7F movdqu`, `0F 7E movq V,M` (memory source only).

**Operands.** Memory operands become `AddrExpr`s: ModRM `mod`/`rm`, SIB (no index when the index
field with REX.X is `100`; no base when `mod = 00` and the SIB base is `101`), REX.B/X/R, and
RIP-relative addressing (`mod = 00`, `rm = 101`) as `base := some .rip` with the raw displacement,
which Kraken, like the hardware, adds to the end of the instruction. Displacements are
sign-extended to 64 bits. An immediate of a `w`-bit operation is sign-extended to `w` bits (as the
hardware does) and stored as that `w`-bit pattern, read as an unsigned number (so `$-1` in a
32-bit operation is `0xffffffff` and in a 64-bit one `-1`); Kraken truncates immediates to the
operation width, so only that pattern matters. Shift counts and the 8-bit immediates of
`bts btc pshufd palignr psrldq pinsrq` are the raw byte.

**Branches.** Let `t` be a relative branch's target (the end of the instruction plus the
sign-extended displacement) and `[base, base + len)` the decoded region.

* `jcc` decodes to `.jcc cc (addrLabel t)`, as Kraken's parser encodes `jcc L`; `t` must be the
  start of an instruction of the region (Kraken's `jcc` takes only a label).
* `jmp rel` with `t` inside the region decodes to
  `.jmp (.rel (.sub (.label (addrLabel t)) .after_current_instruction))` (Kraken's encoding of
  `jmp L`), and `t` must be an instruction start. With `t` outside the region it decodes to
  `.jmp (.rel (.int64 d))` with `d` the machine displacement, which Kraken, like the hardware,
  adds to the end of the instruction.
* `call rel` always decodes to `.call (.rel (.int64 d))`, the machine displacement.

`decodeText` puts a zero-size `.label (addrLabel a)` immediately before the instruction at each
address `a` that a label-form branch targets, once per address. So every label a decoded region
uses is defined in it, and a region can be reasoned about as a closed Kraken program.

**Output.** `decodeText` returns the directives paired with their sizes in bytes: an
instruction's encoded length, `0` for a label and `1` for the `hlt` byte array. A Kraken `Layout`
for the program `(decodeText …).map Prod.fst` takes `instrSize i` from the `i`-th size.
-/

namespace Track4

/-! ## Reading bytes -/

/-- The bytes not yet read, and the address of the first of them. -/
structure Cursor where
  bytes : List UInt8
  addr : Nat

/-- Decoding either fails with a message or succeeds. -/
abbrev D := Except String

/-- Read one byte. -/
def byte (c : Cursor) : D (Nat × Cursor) :=
  match c.bytes with
  | [] => .error s!"truncated instruction at {c.addr}"
  | b :: bs => .ok (b.toNat, ⟨bs, c.addr + 1⟩)

/-- Read an `n`-byte little-endian unsigned number. -/
def readLE : Nat → Cursor → D (Nat × Cursor)
  | 0, c => .ok (0, c)
  | n + 1, c => do
    let (b, c) ← byte c
    let (v, c) ← readLE n c
    .ok (b + 256 * v, c)

/-- The `bits`-bit pattern `v` sign-extended to a `to`-bit pattern (`bits ≤ to`). -/
def sext (bits to v : Nat) : Nat :=
  if v < 2 ^ (bits - 1) then v else v + 2 ^ to - 2 ^ bits

/-- A `bits`-bit displacement, sign-extended to 64 bits. -/
def dispOf (bits v : Nat) : ConstExpr := .int64 (Int64.ofNat (sext bits 64 v))

/-- An immediate of `bits` bits in a `w`-bit operation: sign-extended to `w` bits. -/
def immOf (w : Width) (bits v : Nat) : ConstExpr := .int64 (Int64.ofNat (sext bits w.bits v))

/-- A raw unsigned byte, as an immediate (shift counts, SSE control bytes, bit offsets). -/
def byteImm (v : Nat) : ConstExpr := .int64 (Int64.ofNat v)

/-! ## Labels -/

/-- The lowercase hexadecimal digits of `n`, prepended to `acc`. -/
def hexDigits : (fuel n : Nat) → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := n % 16
    let acc := Char.ofNat (if d < 10 then 48 + d else 87 + d) :: acc
    if n < 16 then acc else hexDigits fuel (n / 16) acc

/-- `n` in lowercase hexadecimal, without leading zeros or a `0x` prefix. -/
def hex (n : Nat) : String := String.ofList (hexDigits (n + 1) n [])

/-- The label of the instruction at address `a`: `L` followed by `a` in hexadecimal. -/
def addrLabel (a : Nat) : Label := "L" ++ hex a

/-! ## Registers -/

/-- General-purpose register number `n` (`0`–`15`, REX bit included), in hardware order. -/
def gpr (n : Nat) : Reg64 :=
  match n % 16 with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8  | 9 => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

/-- Register number `n` at width `w`. Without a REX prefix, 8-bit numbers 4–7 are `ah ch dh bh`. -/
def gpReg (w : Width) (rex : Bool) (n : Nat) : Reg w :=
  match w with
  | .W8 =>
    if rex then .low (gpr n) .W8 else
    match n with
    | 4 => .ah | 5 => .ch | 6 => .dh | 7 => .bh
    | _ => .low (gpr n) .W8
  | w => .low (gpr n) w

/-- SSE register number `n` (`0`–`15`). -/
def xmm (n : Nat) : AvxReg .W128 :=
  .xmm (match n % 16 with
    | 0 => .mm0 | 1 => .mm1 | 2 => .mm2 | 3 => .mm3
    | 4 => .mm4 | 5 => .mm5 | 6 => .mm6 | 7 => .mm7
    | 8 => .mm8 | 9 => .mm9 | 10 => .mm10 | 11 => .mm11
    | 12 => .mm12 | 13 => .mm13 | 14 => .mm14 | _ => .mm15)

/-- The condition code numbered `n` in the `jcc`/`setcc`/`cmovcc` opcodes. -/
def condCode (n : Nat) : CondCode :=
  match n % 16 with
  | 0 => .o | 1 => .no | 2 => .c | 3 => .nc | 4 => .z | 5 => .nz | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

/-! ## Prefixes, ModRM and SIB -/

/-- The legacy prefixes seen before the REX byte and opcode. -/
structure Prefixes where
  p66 : Bool := false
  f2 : Bool := false
  f3 : Bool := false
  cs : Bool := false

/-- Read the legacy prefixes `66 F2 F3 2E`, in any order. -/
def readPrefixes : List UInt8 → Nat → Prefixes → Prefixes × Cursor
  | [], a, p => (p, ⟨[], a⟩)
  | b :: bs, a, p =>
    match b.toNat with
    | 0x66 => readPrefixes bs (a + 1) { p with p66 := true }
    | 0xf2 => readPrefixes bs (a + 1) { p with f2 := true }
    | 0xf3 => readPrefixes bs (a + 1) { p with f3 := true }
    | 0x2e => readPrefixes bs (a + 1) { p with cs := true }
    | _ => (p, ⟨b :: bs, a⟩)

/-- A REX prefix's bits (all clear when there is none). -/
structure Rex where
  present : Bool := false
  w : Bool := false
  r : Nat := 0
  x : Nat := 0
  b : Nat := 0

def Rex.ofByte (v : Nat) : Rex :=
  { present := true, w := (v / 8) % 2 == 1, r := (v / 4) % 2, x := (v / 2) % 2, b := v % 2 }

/-- The single mandatory/size prefix of an instruction (`2E` is handled separately). -/
inductive MP | none | p66 | f2 | f3
  deriving DecidableEq

/-- What precedes the opcode. -/
structure Ctx where
  mp : MP
  cs : Bool
  rex : Rex

/-- The ModRM `r/m` operand: a register number (REX.B included) or a memory address. -/
inductive RM | reg (n : Nat) | mem (a : AddrExpr)

/-- A decoded ModRM byte (with its SIB byte and displacement). `reg` includes REX.R; `digit` is
the raw 3-bit reg field, which group opcodes use as an opcode extension. -/
structure ModRM where
  reg : Nat
  digit : Nat
  rm : RM

/-- A displacement for ModRM `mod` 0, 1 or 2. -/
def readDisp (md : Nat) (c : Cursor) : D (ConstExpr × Cursor) :=
  if md == 1 then do let (v, c) ← readLE 1 c; .ok (dispOf 8 v, c)
  else if md == 2 then do let (v, c) ← readLE 4 c; .ok (dispOf 32 v, c)
  else .ok (.int64 0, c)

/-- The SIB scale `ss` as the width whose byte count it is. -/
def scaleOf (ss : Nat) : Width :=
  match ss % 4 with | 0 => .W8 | 1 => .W16 | 2 => .W32 | _ => .W64

/-- A memory operand, for ModRM `mod` 0–2 and low `rm` bits `rm`. -/
def readAddr (rex : Rex) (md rm : Nat) (c : Cursor) : D (AddrExpr × Cursor) :=
  if rm == 4 then do
    let (sib, c) ← byte c
    let idx := (sib / 8) % 8 + 8 * rex.x
    let index : Option AddrIndex := if idx == 4 then none else some ⟨gpr idx, scaleOf (sib / 64)⟩
    if md == 0 && sib % 8 == 5 then do
      let (v, c) ← readLE 4 c
      .ok ({ base := none, idx := index, disp := dispOf 32 v }, c)
    else do
      let (d, c) ← readDisp md c
      .ok ({ base := some (.reg (gpr (sib % 8 + 8 * rex.b))), idx := index, disp := d }, c)
  else if md == 0 && rm == 5 then do
    let (v, c) ← readLE 4 c
    .ok ({ base := some .rip, idx := none, disp := dispOf 32 v }, c)
  else do
    let (d, c) ← readDisp md c
    .ok ({ base := some (.reg (gpr (rm + 8 * rex.b))), idx := none, disp := d }, c)

/-- Read a ModRM byte and whatever SIB byte and displacement it implies. -/
def readModRM (rex : Rex) (c : Cursor) : D (ModRM × Cursor) := do
  let (m, c) ← byte c
  let md := m / 64
  let digit := (m / 8) % 8
  let reg := digit + 8 * rex.r
  if md == 3 then .ok (⟨reg, digit, .reg (m % 8 + 8 * rex.b)⟩, c)
  else do
    let (a, c) ← readAddr rex md (m % 8) c
    .ok (⟨reg, digit, .mem a⟩, c)

/-! ## Operands -/

/-- The `r/m` operand as a general-purpose register or memory operand of width `w`. -/
def ModRM.e (m : ModRM) (x : Ctx) (w : Width) : RegOrMem w :=
  match m.rm with
  | .reg n => .reg (gpReg w x.rex.present n)
  | .mem a => .mem a

/-- The `reg` operand as a general-purpose register of width `w`. -/
def ModRM.g (m : ModRM) (x : Ctx) (w : Width) : Reg w := gpReg w x.rex.present m.reg

/-- The `r/m` operand as an SSE register or memory operand. -/
def ModRM.w (m : ModRM) : AvxRegOrMem .W128 :=
  match m.rm with
  | .reg n => .avx (xmm n)
  | .mem a => .mem a

/-- The `reg` operand as an SSE register. -/
def ModRM.v (m : ModRM) : AvxReg .W128 := xmm m.reg

/-- The `r/m` operand, which must be memory. -/
def ModRM.mem (m : ModRM) : D AddrExpr :=
  match m.rm with
  | .mem a => .ok a
  | .reg _ => .error "register operand where memory is required"

/-- The `r/m` operand, which must be an SSE register. -/
def ModRM.u (m : ModRM) : D (AvxReg .W128) :=
  match m.rm with
  | .reg n => .ok (xmm n)
  | .mem _ => .error "memory operand where a register is required"

/-- An immediate of `bytes` bytes for a `w`-bit operation, sign-extended. -/
def readImm (w : Width) (bytes : Nat) (c : Cursor) : D (ConstExpr × Cursor) := do
  let (v, c) ← readLE bytes c
  .ok (immOf w (8 * bytes) v, c)

/-- The size in bytes of an `Iz` immediate (16 bits at width 16, else 8 or 32 bits). -/
def izBytes : Width → Nat | .W8 => 1 | .W16 => 2 | _ => 4

/-- A raw immediate byte. -/
def readIb (c : Cursor) : D (ConstExpr × Cursor) := do
  let (v, c) ← byte c
  .ok (byteImm v, c)

/-! ## Results -/

/-- One decoded instruction, before branch targets become labels and lengths are known. -/
inductive Out
  /-- An instruction or directive, complete. -/
  | dir (d : Directive)
  /-- `jcc cc t` to the absolute address `t`. -/
  | jcc (cc : CondCode) (t : Nat)
  /-- `jmp` to the absolute address `t`, by the displacement `d` (sign-extended to 64 bits). -/
  | jmp (t : Nat) (d : ConstExpr)
  /-- A no-op, whose length is the instruction's. -/
  | nop

/-- An instruction of operation width `w` (64-bit addresses). -/
def ins {w : Width} (op : Operation w) : Out := .dir (.instr (.regular .W64 w op))

/-- A 128-bit SSE instruction (64-bit addresses). -/
def sse (op : AvxOperation .W128) : Out := .dir (.instr (.avx .W64 .W128 op))

def err {α : Type} (msg : String) : D α := .error msg

/-! ## Prefix checks -/

/-- The operand width of a general-purpose `v` instruction: REX.W, else `66`, else 32 bits. -/
def Ctx.width (x : Ctx) : D Width :=
  if x.cs then err "unexpected 2E prefix" else
  match x.mp with
  | .none => .ok (if x.rex.w then .W64 else .W32)
  | .p66 => if x.rex.w then err "66 with REX.W" else .ok .W16
  | _ => err "unexpected F2/F3 prefix"

/-- A general-purpose byte instruction: no `66`, `F2`, `F3`, `2E` or REX.W. -/
def Ctx.byteOp (x : Ctx) : D Unit :=
  if x.cs || x.mp != .none || x.rex.w then err "unexpected prefix on a byte instruction"
  else .ok ()

/-- An instruction whose operation width is 64 bits by default (push, pop, near branches):
no `66`, `F2`, `F3`, `2E` or REX.W. -/
def Ctx.op64 (x : Ctx) : D Unit := x.byteOp

/-- An SSE instruction with mandatory prefix `mp`; `w` says whether REX.W must be set. -/
def Ctx.sse (x : Ctx) (mp : MP) (w : Bool := false) : D Unit :=
  if x.cs || x.mp != mp || x.rex.w != w then err "unexpected prefixes on an SSE instruction"
  else .ok ()

/-- `n` (32 or 64 bits) chosen by REX.W. -/
def Ctx.wy (x : Ctx) : Width := if x.rex.w then .W64 else .W32

/-! ## Instruction tables -/

/-- The arithmetic operation numbered `k` (`add or adc sbb and sub xor cmp`), as in opcodes
`00`–`3F` and the `80`–`83` group. -/
def alu {w : Width} (k : Nat) (d : RegOrMem w) (s : Operand w) : Operation w :=
  match k % 8 with
  | 0 => .add d s | 1 => .or d s | 2 => .adc d s | 3 => .sbb d s
  | 4 => .and d s | 5 => .sub d s | 6 => .xor d s | _ => .cmp d s

/-- The shift or rotate numbered `k` in the `C0 C1 D0–D3` group (`/6` is not accepted). -/
def shift {w : Width} (k : Nat) (d : RegOrMem w) (c : ShiftCountExpr) : D (Operation w) :=
  match k with
  | 0 => .ok (.rol d c) | 1 => .ok (.ror d c) | 2 => .ok (.rcl d c) | 3 => .ok (.rcr d c)
  | 4 => .ok (.shl d c) | 5 => .ok (.shr d c) | 7 => .ok (.sar d c)
  | _ => err "unknown shift"

/-- The unary group `F6`/`F7` (`/0`, `test`, takes an immediate and is decoded separately). -/
def group3 {w : Width} (k : Nat) (d : RegOrMem w) : D (Operation w) :=
  match k with
  | 2 => .ok (.not d) | 3 => .ok (.neg d) | 4 => .ok (.mul d) | 5 => .ok (.imul1 d)
  | 6 => .ok (.div d) | 7 => .ok (.idiv d)
  | _ => err "unknown F6/F7 group member"

/-- `00`–`3F` (except `0F`): the arithmetic operations. -/
def decodeAlu (x : Ctx) (op : Nat) (c : Cursor) : D (Out × Cursor) := do
  let k := op / 8
  match op % 8 with
  | 0 => do x.byteOp; let (m, c) ← readModRM x.rex c
            .ok (ins (alu (w := .W8) k (m.e x .W8) (.reg (m.g x .W8))), c)
  | 1 => do let w ← x.width; let (m, c) ← readModRM x.rex c
            .ok (ins (alu k (m.e x w) (.reg (m.g x w))), c)
  | 2 => do x.byteOp; let (m, c) ← readModRM x.rex c
            .ok (ins (alu (w := .W8) k (.reg (m.g x .W8)) (.regOrMem (m.e x .W8))), c)
  | 3 => do let w ← x.width; let (m, c) ← readModRM x.rex c
            .ok (ins (alu k (.reg (m.g x w)) (.regOrMem (m.e x w))), c)
  | 4 => do x.byteOp; let (i, c) ← readImm .W8 1 c
            .ok (ins (alu (w := .W8) k (.reg (gpReg .W8 x.rex.present 0)) (.imm i)), c)
  | 5 => do let w ← x.width; let (i, c) ← readImm w (izBytes w) c
            .ok (ins (alu k (.reg (gpReg w x.rex.present 0)) (.imm i)), c)
  | _ => err "invalid opcode"

/-- A relative branch's absolute target: the end of the instruction `c.addr` plus the
`bits`-bit displacement `v`, sign-extended. It must lie in `[0, 2^64)`. -/
def target (bits v : Nat) (c : Cursor) : D Nat :=
  if v < 2 ^ (bits - 1) then
    if c.addr + v < 2 ^ 64 then .ok (c.addr + v) else err "branch target out of range"
  else
    if 2 ^ bits - v ≤ c.addr then .ok (c.addr - (2 ^ bits - v)) else err "branch target out of range"

/-- The one-byte opcode map (after prefixes and REX). -/
def decodeOneByte (x : Ctx) (op : Nat) (c : Cursor) : D (Out × Cursor) :=
  if op < 0x40 then decodeAlu x op c else
  match op with
  -- push/pop r64
  | 0x50 | 0x51 | 0x52 | 0x53 | 0x54 | 0x55 | 0x56 | 0x57 => do
    x.op64; .ok (ins (w := .W64) (.push (.reg (gpReg .W64 true (op % 8 + 8 * x.rex.b)))), c)
  | 0x58 | 0x59 | 0x5a | 0x5b | 0x5c | 0x5d | 0x5e | 0x5f => do
    x.op64; .ok (ins (w := .W64) (.pop (.reg (gpReg .W64 true (op % 8 + 8 * x.rex.b)))), c)
  -- movslq: movsxd with REX.W
  | 0x63 => do
    let w ← x.width
    if w != .W64 then err "movsxd without REX.W" else
    let (m, c) ← readModRM x.rex c
    .ok (ins (.movsx (w := .W64) (.reg (m.g x .W64)) (m.e x .W32)), c)
  | 0x69 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c; let (i, c) ← readImm w (izBytes w) c
    .ok (ins (.imul (some (.reg (m.g x w))) (m.e x w) (.imm i)), c)
  | 0x6a => do
    x.op64; let (i, c) ← readImm .W64 1 c
    .ok (ins (w := .W64) (.push (.imm i)), c)
  | 0x6b => do
    let w ← x.width; let (m, c) ← readModRM x.rex c; let (i, c) ← readImm w 1 c
    .ok (ins (.imul (some (.reg (m.g x w))) (m.e x w) (.imm i)), c)
  | 0x70 | 0x71 | 0x72 | 0x73 | 0x74 | 0x75 | 0x76 | 0x77
  | 0x78 | 0x79 | 0x7a | 0x7b | 0x7c | 0x7d | 0x7e | 0x7f => do
    x.op64; let (v, c) ← readLE 1 c
    .ok (.jcc (condCode op) (← target 8 v c), c)
  -- group 1
  | 0x80 => do
    x.byteOp; let (m, c) ← readModRM x.rex c; let (i, c) ← readImm .W8 1 c
    .ok (ins (alu (w := .W8) m.digit (m.e x .W8) (.imm i)), c)
  | 0x81 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c; let (i, c) ← readImm w (izBytes w) c
    .ok (ins (alu m.digit (m.e x w) (.imm i)), c)
  | 0x83 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c; let (i, c) ← readImm w 1 c
    .ok (ins (alu m.digit (m.e x w) (.imm i)), c)
  | 0x84 => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    .ok (ins (w := .W8) (.test (m.e x .W8) (.reg (m.g x .W8))), c)
  | 0x85 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.test (m.e x w) (.reg (m.g x w))), c)
  | 0x88 => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    .ok (ins (w := .W8) (.mov (m.e x .W8) (.reg (m.g x .W8))), c)
  | 0x89 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.mov (m.e x w) (.reg (m.g x w))), c)
  | 0x8a => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    .ok (ins (w := .W8) (.mov (.reg (m.g x .W8)) (.regOrMem (m.e x .W8))), c)
  | 0x8b => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.mov (.reg (m.g x w)) (.regOrMem (m.e x w))), c)
  | 0x8d => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.lea (m.g x w) (← m.mem)), c)
  -- `90` is `nop`; with `66`, `xchg %ax,%ax`. With REX.B it would be `xchg %eax,%r8d`.
  | 0x90 => do
    if x.cs || x.rex.present || (x.mp != .none && x.mp != .p66) then err "unexpected prefix on 90"
    else .ok (.nop, c)
  | 0x98 => do let w ← x.width; .ok (ins (w := w) .cbw, c)
  | 0x99 => do let w ← x.width; .ok (ins (w := w) .cwd, c)
  | 0xa8 => do
    x.byteOp; let (i, c) ← readImm .W8 1 c
    .ok (ins (w := .W8) (.test (.reg (gpReg .W8 x.rex.present 0)) (.imm i)), c)
  | 0xa9 => do
    let w ← x.width; let (i, c) ← readImm w (izBytes w) c
    .ok (ins (.test (.reg (gpReg w x.rex.present 0)) (.imm i)), c)
  | 0xb0 | 0xb1 | 0xb2 | 0xb3 | 0xb4 | 0xb5 | 0xb6 | 0xb7 => do
    x.byteOp; let (i, c) ← readImm .W8 1 c
    .ok (ins (w := .W8) (.mov (.reg (gpReg .W8 x.rex.present (op % 8 + 8 * x.rex.b))) (.imm i)), c)
  | 0xb8 | 0xb9 | 0xba | 0xbb | 0xbc | 0xbd | 0xbe | 0xbf => do
    let w ← x.width; let (i, c) ← readImm w (w.bytes) c
    .ok (ins (.mov (.reg (gpReg w x.rex.present (op % 8 + 8 * x.rex.b))) (.imm i)), c)
  -- group 2 (shifts)
  | 0xc0 => do
    x.byteOp; let (m, c) ← readModRM x.rex c; let (i, c) ← readIb c
    .ok (ins (← shift (w := .W8) m.digit (m.e x .W8) (.imm8 i)), c)
  | 0xc1 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c; let (i, c) ← readIb c
    .ok (ins (← shift m.digit (m.e x w) (.imm8 i)), c)
  | 0xc3 => do x.op64; .ok (ins (w := .W64) .ret, c)
  | 0xc6 => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    if m.digit != 0 then err "unknown C6 group member" else
    let (i, c) ← readImm .W8 1 c
    .ok (ins (w := .W8) (.mov (m.e x .W8) (.imm i)), c)
  | 0xc7 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    if m.digit != 0 then err "unknown C7 group member" else
    let (i, c) ← readImm w (izBytes w) c
    .ok (ins (.mov (m.e x w) (.imm i)), c)
  | 0xd0 => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    .ok (ins (← shift (w := .W8) m.digit (m.e x .W8) (.imm8 (byteImm 1))), c)
  | 0xd1 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (← shift m.digit (m.e x w) (.imm8 (byteImm 1))), c)
  | 0xd2 => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    .ok (ins (← shift (w := .W8) m.digit (m.e x .W8) .cl), c)
  | 0xd3 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (← shift m.digit (m.e x w) .cl), c)
  | 0xe8 => do
    x.op64; let (v, c) ← readLE 4 c
    .ok (ins (w := .W64) (.call (.rel (dispOf 32 v))), c)
  | 0xe9 => do x.op64; let (v, c) ← readLE 4 c; .ok (.jmp (← target 32 v c) (dispOf 32 v), c)
  | 0xeb => do x.op64; let (v, c) ← readLE 1 c; .ok (.jmp (← target 8 v c) (dispOf 8 v), c)
  | 0xf4 => do
    if x.cs || x.mp != .none || x.rex.present then err "unexpected prefix on hlt" else
    .ok (.dir (.byteArray ⟨#[0xf4]⟩), c)
  -- group 3
  | 0xf6 => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    if m.digit == 0 then do
      let (i, c) ← readImm .W8 1 c
      .ok (ins (w := .W8) (.test (m.e x .W8) (.imm i)), c)
    else .ok (ins (← group3 (w := .W8) m.digit (m.e x .W8)), c)
  | 0xf7 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    if m.digit == 0 then do
      let (i, c) ← readImm w (izBytes w) c
      .ok (ins (.test (m.e x w) (.imm i)), c)
    else .ok (ins (← group3 m.digit (m.e x w)), c)
  -- groups 4 and 5
  | 0xfe => do
    x.byteOp; let (m, c) ← readModRM x.rex c
    match m.digit with
    | 0 => .ok (ins (w := .W8) (.inc (m.e x .W8)), c)
    | 1 => .ok (ins (w := .W8) (.dec (m.e x .W8)), c)
    | _ => err "unknown FE group member"
  | 0xff => do
    let (m, c) ← readModRM x.rex c
    match m.digit with
    | 0 => do let w ← x.width; .ok (ins (.inc (m.e x w)), c)
    | 1 => do let w ← x.width; .ok (ins (.dec (m.e x w)), c)
    | 2 => do
      x.op64
      let t : RelRegOrMem := match m.rm with
        | .reg n => .reg (gpReg .W64 true n) | .mem a => .mem a
      .ok (ins (w := .W64) (.call t), c)
    | 4 => do
      x.op64
      let t : RelRegOrMem := match m.rm with
        | .reg n => .reg (gpReg .W64 true n) | .mem a => .mem a
      .ok (ins (w := .W64) (.jmp t), c)
    | 6 => do x.op64; .ok (ins (w := .W64) (.push (.regOrMem (m.e x .W64))), c)
    | _ => err "unknown FF group member"
  | _ => err "unknown opcode"

/-- `0F 38 xx`: SSSE3/SSE4.1 instructions, all with `66`. -/
def decode0F38 (x : Ctx) (op : Nat) (c : Cursor) : D (Out × Cursor) := do
  x.sse .p66
  let (m, c) ← readModRM x.rex c
  match op with
  | 0x00 => .ok (sse (.pshufb (.avx m.v) m.w), c)
  | 0x10 => .ok (sse (.pblendvb (.avx m.v) m.w), c)
  | 0x1e => .ok (sse (.pabsd (.avx m.v) m.w), c)
  | 0x25 => .ok (sse (.pmovsxdq m.v m.w), c)
  | 0x37 => .ok (sse (.pcmpgtq (.avx m.v) m.w), c)
  | 0x39 => .ok (sse (.pminsd (.avx m.v) m.w), c)
  | _ => err "unknown 0F 38 opcode"

/-- `0F 3A xx`: instructions with an immediate byte, all with `66`. -/
def decode0F3A (x : Ctx) (op : Nat) (c : Cursor) : D (Out × Cursor) :=
  match op with
  | 0x0f => do
    x.sse .p66; let (m, c) ← readModRM x.rex c; let (i, c) ← readIb c
    .ok (sse (.palignr (.avx m.v) m.w i), c)
  | 0x22 => do
    x.sse .p66 (w := true); let (m, c) ← readModRM x.rex c; let (i, c) ← readIb c
    .ok (sse (.pinsrq m.v (m.e x .W64) i), c)
  | _ => err "unknown 0F 3A opcode"

/-- The two-byte opcode map `0F xx`. -/
def decode0F (x : Ctx) (op : Nat) (c : Cursor) : D (Out × Cursor) :=
  -- `cmovcc`, `jcc rel32`, `setcc`
  if 0x40 ≤ op ∧ op < 0x50 then do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.cmovcc (condCode op) (m.g x w) (m.e x w)), c)
  else if 0x80 ≤ op ∧ op < 0x90 then do
    x.op64; let (v, c) ← readLE 4 c
    .ok (.jcc (condCode op) (← target 32 v c), c)
  else if 0x90 ≤ op ∧ op < 0xa0 then do
    x.byteOp; let (m, c) ← readModRM x.rex c
    if m.digit != 0 then err "setcc with a nonzero reg field" else
    .ok (ins (w := .W8) (.setcc (condCode op) (m.e x .W8)), c)
  else
  match op with
  | 0x05 => do x.op64; .ok (ins (w := .W64) .syscall, c)
  | 0x10 => do
    let (m, c) ← readModRM x.rex c
    match x.mp with
    | .none => do x.sse .none; .ok (sse (.movups (.avx m.v) m.w), c)
    | .f2 => do x.sse .f2; .ok (sse (.movsd (.avx m.v) m.w), c)
    | _ => err "unknown 0F 10 form"
  | 0x11 => do
    let (m, c) ← readModRM x.rex c
    match x.mp with
    | .none => do x.sse .none; .ok (sse (.movups m.w (.avx m.v)), c)
    | .f2 => do x.sse .f2; .ok (sse (.movsd m.w (.avx m.v)), c)
    | _ => err "unknown 0F 11 form"
  | 0x12 => do x.sse .f2; let (m, c) ← readModRM x.rex c; .ok (sse (.movddup m.v m.w), c)
  -- `nop Ev`: the operand is decoded (for its length) and ignored
  | 0x1f => do
    if x.rex.w || (x.mp != .none && x.mp != .p66) then err "unexpected prefix on 0F 1F" else
    let (m, c) ← readModRM x.rex c
    if m.digit != 0 then err "0F 1F with a nonzero reg field" else .ok (.nop, c)
  | 0x28 => do x.sse .none; let (m, c) ← readModRM x.rex c; .ok (sse (.movaps (.avx m.v) m.w), c)
  | 0x29 => do x.sse .none; let (m, c) ← readModRM x.rex c; .ok (sse (.movaps m.w (.avx m.v)), c)
  | 0x2a => do
    x.sse .f2 x.rex.w; let (m, c) ← readModRM x.rex c
    .ok (sse (.cvtsi2sd x.wy m.v (m.e x x.wy)), c)
  | 0x2c => do
    x.sse .f2 x.rex.w; let (m, c) ← readModRM x.rex c
    .ok (sse (.cvttsd2si x.wy (m.g x x.wy) m.w), c)
  | 0x2f => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.comisd m.v m.w), c)
  | 0x38 => do let (op, c) ← byte c; decode0F38 x op c
  | 0x3a => do let (op, c) ← byte c; decode0F3A x op c
  | 0x58 => do x.sse .f2; let (m, c) ← readModRM x.rex c; .ok (sse (.addsd m.v m.w), c)
  | 0x59 => do x.sse .f2; let (m, c) ← readModRM x.rex c; .ok (sse (.mulsd m.v m.w), c)
  | 0x5c => do x.sse .f2; let (m, c) ← readModRM x.rex c; .ok (sse (.subsd m.v m.w), c)
  | 0x5e => do x.sse .f2; let (m, c) ← readModRM x.rex c; .ok (sse (.divsd m.v m.w), c)
  | 0x6e => do
    x.sse .p66 x.rex.w; let (m, c) ← readModRM x.rex c
    .ok (sse (.movIn x.wy m.v (m.e x x.wy)), c)
  | 0x6f => do
    let (m, c) ← readModRM x.rex c
    match x.mp with
    | .p66 => do x.sse .p66; .ok (sse (.movdqa (.avx m.v) m.w), c)
    | .f3 => do x.sse .f3; .ok (sse (.movdqu (.avx m.v) m.w), c)
    | _ => err "unknown 0F 6F form"
  | 0x70 => do
    x.sse .p66; let (m, c) ← readModRM x.rex c; let (i, c) ← readIb c
    .ok (sse (.pshufd (.avx m.v) m.w i), c)
  | 0x73 => do
    x.sse .p66; let (m, c) ← readModRM x.rex c
    if m.digit != 3 then err "unknown 66 0F 73 group member" else
    let (i, c) ← readIb c
    .ok (sse (.psrldq (← m.u) i), c)
  | 0x76 => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.pcmpeqd (.avx m.v) m.w), c)
  | 0x7e => do
    let (m, c) ← readModRM x.rex c
    match x.mp with
    | .p66 => do x.sse .p66 x.rex.w; .ok (sse (.movOut x.wy (m.e x x.wy) m.v), c)
    | .f3 => do x.sse .f3; .ok (sse (.movIn .W64 m.v (.mem (← m.mem))), c)
    | _ => err "unknown 0F 7E form"
  | 0x7f => do
    let (m, c) ← readModRM x.rex c
    match x.mp with
    | .p66 => do x.sse .p66; .ok (sse (.movdqa m.w (.avx m.v)), c)
    | .f3 => do x.sse .f3; .ok (sse (.movdqu m.w (.avx m.v)), c)
    | _ => err "unknown 0F 7F form"
  | 0xaf => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.imul none (.reg (m.g x w)) (.regOrMem (m.e x w))), c)
  | 0xb6 => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.movzx (w := w) (.reg (m.g x w)) (m.e x .W8)), c)
  | 0xb7 => do
    let w ← x.width; if w == .W16 then err "movzww" else
    let (m, c) ← readModRM x.rex c
    .ok (ins (.movzx (w := w) (.reg (m.g x w)) (m.e x .W16)), c)
  | 0xb8 => do
    if x.cs || x.mp != .f3 then err "0F B8 without F3" else
    let w ← ({ x with mp := .none } : Ctx).width; let (m, c) ← readModRM x.rex c
    .ok (ins (.popcnt (m.g x w) (m.e x w)), c)
  | 0xba => do
    let w ← x.width; let (m, c) ← readModRM x.rex c; let (i, c) ← readIb c
    match m.digit with
    | 5 => .ok (ins (.bts (m.e x w) (.imm i)), c)
    | 7 => .ok (ins (.btc (m.e x w) (.imm i)), c)
    | _ => err "unknown 0F BA group member"
  | 0xbd => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.bsr (m.g x w) (m.e x w)), c)
  | 0xbe => do
    let w ← x.width; let (m, c) ← readModRM x.rex c
    .ok (ins (.movsx (w := w) (.reg (m.g x w)) (m.e x .W8)), c)
  | 0xbf => do
    let w ← x.width; if w == .W16 then err "movsww" else
    let (m, c) ← readModRM x.rex c
    .ok (ins (.movsx (w := w) (.reg (m.g x w)) (m.e x .W16)), c)
  | 0xd4 => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.paddq (.avx m.v) m.w), c)
  | 0xd6 => do
    x.sse .p66; let (m, c) ← readModRM x.rex c
    .ok (sse (.movOut .W64 (.mem (← m.mem)) m.v), c)
  | 0xdb => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.pand (.avx m.v) m.w), c)
  | 0xdf => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.pandn (.avx m.v) m.w), c)
  | 0xeb => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.por (.avx m.v) m.w), c)
  | 0xef => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.pxor (.avx m.v) m.w), c)
  | 0xfa => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.psubd (.avx m.v) m.w), c)
  | 0xfb => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.psubq (.avx m.v) m.w), c)
  | 0xfe => do x.sse .p66; let (m, c) ← readModRM x.rex c; .ok (sse (.paddd (.avx m.v) m.w), c)
  | _ => err "unknown 0F opcode"

/-- The mandatory/size prefix, if at most one of `66`, `F2`, `F3` is present. -/
def Prefixes.mp (p : Prefixes) : D MP :=
  match p.p66, p.f2, p.f3 with
  | false, false, false => .ok .none
  | true, false, false => .ok .p66
  | false, true, false => .ok .f2
  | false, false, true => .ok .f3
  | _, _, _ => err "conflicting prefixes"

/-- Decode one instruction at the cursor: its result and the cursor after it. -/
def decodeInstr (c : Cursor) : D (Out × Cursor) := do
  let (p, c) := readPrefixes c.bytes c.addr {}
  let mp ← p.mp
  let (op, c) ← byte c
  let (rex, op, c) ← if 0x40 ≤ op ∧ op < 0x50 then do
      let (op', c) ← byte c
      pure (Rex.ofByte op, op', c)
    else pure ({}, op, c)
  let x : Ctx := { mp, cs := p.cs, rex }
  -- `2E` is accepted only on `0F 1F`, which checks it itself
  if op == 0x0f then do
    let (op, c) ← byte c
    if x.cs && op != 0x1f then err "unexpected 2E prefix" else decode0F x op c
  else if x.cs then err "unexpected 2E prefix"
  else decodeOneByte x op c

/-! ## Whole regions -/

/-- A decoded instruction with its address and length. -/
structure Step where
  addr : Nat
  len : Nat
  out : Out

/-- Decode instructions until the bytes run out (`fuel` bounds the count; every instruction has
at least one byte). The result is reversed. -/
def decodeAll : (fuel : Nat) → Cursor → List Step → D (List Step)
  | fuel + 1, c, acc =>
    match c.bytes with
    | [] => .ok acc
    | _ =>
      match decodeInstr c with
      | .error e => .error s!"at address 0x{hex c.addr}: {e}"
      | .ok (o, c') =>
        let len := c'.addr - c.addr
        if len > 15 then .error s!"at address 0x{hex c.addr}: instruction longer than 15 bytes"
        else decodeAll fuel c' (⟨c.addr, len, o⟩ :: acc)
  | 0, c, acc => if c.bytes.isEmpty then .ok acc else .error "out of fuel"

/-- Whether the address `t` lies in the region `[lo, hi)`. -/
def inRegion (lo hi t : Nat) : Bool := lo ≤ t && t < hi

/-- The targets of the label-form branches (every `jcc`, and the `jmp`s into the region
`[lo, hi)`), prepended to `acc`. -/
def targets (lo hi : Nat) : List Step → List Nat → List Nat
  | [], acc => acc
  | s :: ss, acc =>
    match s.out with
    | .jcc _ t => targets lo hi ss (t :: acc)
    | .jmp t _ => targets lo hi ss (if inRegion lo hi t then t :: acc else acc)
    | _ => targets lo hi ss acc

/-- Merge `x :: xs'` (where `rec = merge xs'`) into the sorted list `ys`, dropping duplicates. -/
def mergeAux (x : Nat) (rec : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: rec []
  | y :: ys =>
    if x < y then x :: rec (y :: ys)
    else if y < x then y :: mergeAux x rec ys
    else mergeAux x rec ys

/-- Merge two strictly increasing lists into a strictly increasing list of their elements. -/
def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeAux x (merge xs) ys

/-- Merge neighbouring lists pairwise. -/
def mergePairs : List (List Nat) → List (List Nat)
  | a :: b :: rest => merge a b :: mergePairs rest
  | l => l

/-- Merge a list of strictly increasing lists. Each round halves the number of lists, so `fuel`
equal to their number suffices; should it run out, the remaining lists are merged one by one. -/
def mergeAll : (fuel : Nat) → List (List Nat) → List Nat
  | _, [] => []
  | _, [l] => l
  | 0, ls => ls.foldr merge []
  | fuel + 1, ls => mergeAll fuel (mergePairs ls)

/-- The elements of `l`, sorted, without duplicates. -/
def sortDedup (l : List Nat) : List Nat := mergeAll l.length (l.map ([·]))

/-- Check that no target of the sorted list lies below `a`: every label-form branch target must
be the start of an instruction of the region. Returns the targets from `a` on. -/
def dropBelow (a : Nat) : List Nat → D (List Nat)
  | [] => .ok []
  | t :: ts =>
    if t < a then .error s!"branch target 0x{hex t} is not an instruction start of the region"
    else .ok (t :: ts)

/-- The directive for a decoded instruction of length `len` in the region `[lo, hi)`. -/
def Out.directive (lo hi len : Nat) : Out → Directive
  | .dir d => d
  | .jcc cc t => .instr (.regular .W64 .W64 (.jcc cc (addrLabel t)))
  | .jmp t d =>
    if inRegion lo hi t then
      .instr (.regular .W64 .W64
        (.jmp (.rel (.sub (.label (addrLabel t)) .after_current_instruction))))
    else .instr (.regular .W64 .W64 (.jmp (.rel d)))
  | .nop => .instr (.regular .W64 .W64 (.nop len))

/-- Turn decoded instructions (in address order) into directives with their sizes, inserting
`.label (addrLabel a)` (size 0) before the instruction at each address `a` of the sorted,
duplicate-free target list, and failing if a target is not an instruction start. The result is
reversed. -/
def emit (lo hi : Nat) : List Step → List Nat → List (Directive × Nat) → D (List (Directive × Nat))
  | [], ts, acc => do
    let _ ← dropBelow (hi + 2 ^ 64) ts
    .ok acc
  | s :: ss, ts, acc => do
    let d := (s.out.directive lo hi s.len, s.len)
    match ← dropBelow s.addr ts with
    | t :: ts =>
      if t == s.addr then emit lo hi ss ts (d :: (.label (addrLabel t), 0) :: acc)
      else emit lo hi ss (t :: ts) (d :: acc)
    | [] => emit lo hi ss [] (d :: acc)

/-- Decode the code region `bytes`, whose first byte is at address `base`, into Kraken
directives paired with their sizes in bytes (see the module documentation). Fails if any byte
sequence is not an accepted instruction, if the last instruction is truncated, or if a `jcc`
target, or a `jmp` target inside the region, is not an instruction start of the region. -/
def decodeText (bytes : List UInt8) (base : Nat) : Except String (List (Directive × Nat)) := do
  let hi := base + bytes.length
  let steps := (← decodeAll bytes.length ⟨bytes, base⟩ []).reverse
  let ts := sortDedup (targets base hi steps [])
  let out ← emit base hi steps ts []
  .ok out.reverse

/-- The program of a decoded region. -/
def program (ds : List (Directive × Nat)) : Program := ds.map Prod.fst

/-- The sizes of a decoded region's directives, in order. -/
def sizes (ds : List (Directive × Nat)) : List Nat := ds.map Prod.snd

end Track4
