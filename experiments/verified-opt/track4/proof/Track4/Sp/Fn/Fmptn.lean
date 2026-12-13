import Track4.Sp.Lib.Memset
import NautyVerified.Spec.Fmptn
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `fmptn`

`fmptn(lab, ptn, level, fix, mcr, m, n)` (nautil.c): `fix` becomes the set of vertices in
singleton cells of the partition at `level`, `mcr` the set of least vertices of its cells.
gcc clears both sets with `memset` (each guarded by `s < s + 8 m`), keeps `lmin` in the low
dword of `xmm0` and updates it with `pminsd`. The result is HexGraphIso's `fmptn lab ptn level n`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt scanMin cellStep cellEnd_spec cells_go_succ cells_go_ge fmptn_eq)
open Hex.GraphIso.Nauty (VSet cellEnd cells fmptn)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

/-- `fmptn`, decoded from the sparse ELF (chunk 32, 0x405f60..0x406070). -/
def fmptnProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rcx, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 24))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 80 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nc) "L405faa"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-18005)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))),
  (Kraken.Directive.label "L405faa"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rcx, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nc) "L405fc0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-18032)))))),
  (Kraken.Directive.label "L405fc0"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L405ff9"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L406053") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4))),
  (Kraken.Directive.label "L405fd0"),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movOut (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (AvxReg.xmm (RegMm.mm0))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L406053"))),
  (Kraken.Directive.label "L405ff9"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movIn (Width.W32) (AvxReg.xmm (RegMm.mm0)) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movOut (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (AvxReg.xmm (RegMm.mm0))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L405fd0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 1 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 7))),
  (Kraken.Directive.label "L406018"),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movIn (Width.W32) (AvxReg.xmm (RegMm.mm1)) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.pminsd (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm0))) (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm1)))))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movOut (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (AvxReg.xmm (RegMm.mm0))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L406018"))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movOut (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (AvxReg.xmm (RegMm.mm0))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L405ff9"))),
  (Kraken.Directive.label "L406053"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 24))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 11))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3)))]

namespace Fmptn

theorem chunk032_eq : chunk032 = fmptnProg := by decide

/-! ## Memory

`fmptn` pushes six registers and reserves 24 bytes; with `memset`'s return address that is 80
bytes of stack below the entry `rsp` `r`: the callee's return address at `r - 80`, then nine
8-byte slots from `r - 72`: an unused one, the copy of `8 m` (`8(%rsp)`), an unused one, and the
saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`. Above `r`: the return address, the stack argument
`n` at `r + 8`, and the caller's arrays. -/

/-- The caller's memory other than the two sets: `n` on the stack, `lab`, `ptn`, the frame. -/
abbrev Oth (n : Nat) (pl pp : BitVec 64) (lab ptn : Array Nat) (R : Mem 64 → Prop)
    (r : BitVec 64) : Mem 64 → Prop :=
  StackInt (r + 8) n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ R))

/-- The frame below and above the entry `rsp` `r` (without the callee's return-address cell). -/
def Body (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (pf pm : BitVec 64) (M : Nat)
    (wf wm : Nat → BitVec 64) (O : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
    (CellsAt 8 pm (words wm) M ⋆ O)))

theorem sep_at_eq' {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem slot_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) {i : Nat} (hi : i < 9) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 72) i)) ⋆ F := by
  unfold Body at h
  rw [sep_comm_l] at h
  exact CellsAt.load h hi

theorem slot_store {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) {i : Nat} (hi : i < 9) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 72) i) (v : Int) :
    m.storeInt a 8 v =⋆ A ⋆ Body r (upd vs i v) ra pf pm M wf wm O := by
  subst ha
  unfold Body at h ⊢
  rw [sep_comm_l] at h ⊢
  exact CellsAt.store h hi v

/-- The caller's view at the entry, as the frame with unknown slot contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {pf pm : BitVec 64} {M : Nat}
    {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 80 r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O)))) :
    ∃ vs, m =⋆ Owned 8 (r - 80) ⋆ Body r vs ra pf pm M wf wm O := by
  have e1 : Reserve 80 r = Owned 8 (r - 80) ⋆ Owned 72 (r - 72) := by
    rw [Reserve, show (80 : Nat) = 8 + 72 from rfl, Owned.split 8 72 _ (by omega)]
    congr 2 <;> bv_omega
  rw [e1] at h
  have e : (RetCell ra r ⋆ ((Owned 8 (r - 80) ⋆ Owned 72 (r - 72)) ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O)))) = (Owned 72 (r - 72) ⋆ (Owned 8 (r - 80) ⋆
      (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ O))))) := by
    ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 72) 9 m1 (by omega) h1
  refine ⟨vs, ?_⟩
  have e' : (Owned 8 (r - 80) ⋆ Body r vs ra pf pm M wf wm O) = (CellsAt 8 (r - 72) vs 9 ⋆
      (Owned 8 (r - 80) ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) := by
    unfold Body; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, h2⟩

/-- The caller's memory, in the contract's order. -/
abbrev Args (r : BitVec 64) (n : Nat) (pl pp : BitVec 64) (lab ptn : Array Nat) (pf pm : BitVec 64)
    (M : Nat) (wf wm : Nat → BitVec 64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  StackInt (r + 8) n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆
    (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ R))))

theorem args_eq (r : BitVec 64) (n : Nat) (pl pp : BitVec 64) (lab ptn : Array Nat)
    (pf pm : BitVec 64) (M : Nat) (wf wm : Nat → BitVec 64) (R : Mem 64 → Prop) :
    Args r n pl pp lab ptn pf pm M wf wm R =
      (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ Oth n pl pp lab ptn R r)) := by
  unfold Args Oth; ac_rfl

/-- The saved registers in slots 3 to 8. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 3 = t.regs.rbx.toBitVec.toInt ∧ vs 4 = t.regs.rbp.toBitVec.toInt ∧
  vs 5 = t.regs.r12.toBitVec.toInt ∧ vs 6 = t.regs.r13.toBitVec.toInt ∧
  vs 7 = t.regs.r14.toBitVec.toInt ∧ vs 8 = t.regs.r15.toBitVec.toInt

theorem ofInt_toInt_bytes' (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 6)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 7)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 8)))) = t.regs.r15 := by
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h
  rw [h3, h4, h5, h6, h7, h8]
  exact ⟨ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _,
    ofInt_toInt_bytes' _, ofInt_toInt_bytes' _⟩

/-- The stack argument `n` at `r + 8`, for the 4-byte load `80(%rsp)`. -/
theorem n_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {n : Nat} {pl pp : BitVec 64}
    {lab ptn : Array Nat} {R : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm (Oth n pl pp lab ptn R r)) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 n ∧ (m =⋆ Eq (bs.At (r + 8)) ⋆ F) := by
  unfold Body Oth at h
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ (StackInt (r + 8) n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (CellsAt 4 pp (arrInt ptn) n ⋆ R)))))))) = (StackInt (r + 8) n ⋆ (A ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (CellsAt 4 pp (arrInt ptn) n ⋆ R)))))))) := by ac_rfl
  rw [e] at h
  exact StackInt.load h

/-- The return address above the frame. -/
theorem ret_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold Body at h
  refine ⟨A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (CellsAt 8 pf (words wf) M ⋆
    (CellsAt 8 pm (words wm) M ⋆ O))), ?_⟩
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (RetCell ra r ⋆ (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆
      (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ O))))) := by ac_rfl
  rw [e] at h; exact h

/-- Back to the caller's view: the frame is the reservation again. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {n : Nat}
    {pl pp : BitVec 64} {lab ptn : Array Nat} {pf pm : BitVec 64} {M : Nat}
    {wf wm : Nat → BitVec 64} {R : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 80) ⋆ Body r vs ra pf pm M wf wm (Oth n pl pp lab ptn R r)) :
    m =⋆ Owned 8 r ⋆ (Reserve 80 r ⋆ Args r n pl pp lab ptn pf pm M wf wm R) := by
  have e1 : Reserve 80 r = Owned 8 (r - 80) ⋆ Owned 72 (r - 72) := by
    rw [Reserve, show (80 : Nat) = 8 + 72 from rfl, Owned.split 8 72 _ (by omega)]
    congr 2 <;> bv_omega
  rw [e1, args_eq]
  unfold Body at h
  have h' := sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun m' h => CellsAt.owned 8 _ vs 9 m' (by omega) h)
    (fun _ h => sep_mono (fun _ h => (⟨_, Int.toBytes_length _ _, h⟩ : Owned 8 r _))
      (fun _ h => h) h) h) h
  have e : (Owned 8 r ⋆ ((Owned 8 (r - 80) ⋆ Owned 72 (r - 72)) ⋆
      (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ Oth n pl pp lab ptn R r)))) =
      (Owned 8 (r - 80) ⋆ (Owned (8 * 9) (r - 72) ⋆ (Owned 8 r ⋆ (CellsAt 8 pf (words wf) M ⋆
        (CellsAt 8 pm (words wm) M ⋆ Oth n pl pp lab ptn R r))))) := by
    ac_rfl
  rw [e]; exact h'

theorem lab_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {n : Nat} {pl pp : BitVec 64}
    {lab ptn : Array Nat} {R : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm (Oth n pl pp lab ptn R r)) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt lab i)).At (cellAddr 4 pl i)) ⋆ F := by
  unfold Body Oth at h
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ (StackInt (r + 8) n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (CellsAt 4 pp (arrInt ptn) n ⋆ R)))))))) = (CellsAt 4 pl (arrInt lab) n ⋆ (A ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ (StackInt (r + 8) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ R)))))))) := by
    ac_rfl
  rw [e] at h
  exact CellsAt.load h hi

theorem ptn_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {n : Nat} {pl pp : BitVec 64}
    {lab ptn : Array Nat} {R : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm (Oth n pl pp lab ptn R r)) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt ptn i)).At (cellAddr 4 pp i)) ⋆ F := by
  unfold Body Oth at h
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ (StackInt (r + 8) n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (CellsAt 4 pp (arrInt ptn) n ⋆ R)))))))) = (CellsAt 4 pp (arrInt ptn) n ⋆ (A ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ (StackInt (r + 8) n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ R)))))))) := by
    ac_rfl
  rw [e] at h
  exact CellsAt.load h hi

/-- The fix set's cells, with a frame. -/
theorem fix_cells {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) :
    m =⋆ CellsAt 8 pf (words wf) M ⋆ (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆
      (CellsAt 8 pm (words wm) M ⋆ O)))) := by
  unfold Body at h
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (CellsAt 8 pf (words wf) M ⋆ (A ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pm (words wm) M ⋆ O))))) := by ac_rfl
  rw [e] at h; exact h

theorem fix_back {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ CellsAt 8 pf (words wf) M ⋆ (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O := by
  unfold Body
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (CellsAt 8 pf (words wf) M ⋆ (A ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pm (words wm) M ⋆ O))))) := by ac_rfl
  rw [e]; exact h

/-- The mcr set's cells, with a frame. -/
theorem mcr_cells {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) :
    m =⋆ CellsAt 8 pm (words wm) M ⋆ (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆
      (CellsAt 8 pf (words wf) M ⋆ O)))) := by
  unfold Body at h
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (CellsAt 8 pm (words wm) M ⋆ (A ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆ O))))) := by ac_rfl
  rw [e] at h; exact h

theorem mcr_back {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ CellsAt 8 pm (words wm) M ⋆ (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆
      (CellsAt 8 pf (words wf) M ⋆ O))))) : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O := by
  unfold Body
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (CellsAt 8 pm (words wm) M ⋆ (A ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆ O))))) := by ac_rfl
  rw [e]; exact h

/-- The address of `or %rdx,(base,%rax,1)` with `rax = 8 i`. -/
theorem or_addr {b p : BitVec 64} (hb : b = p) (i : Nat) :
    b + BitVec.ofNat 64 (8 * i) * BitVec.ofInt 64 ((1 : Nat) : Int) = cellAddr 8 p i := by
  subst hb; rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, cellAddr]

/-- The `or` of a loaded set word. -/
theorem or_val (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (words ws i))) ||| x = ws i ||| x := by
  rw [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem fix_add {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) {v : Nat} (hv : v / 64 < M) :
    m.storeInt (cellAddr 8 pf (v / 64)) 8 (wf (v / 64) ||| bitAt (v % 64)).toInt =⋆
      A ⋆ Body r vs ra pf pm M (addW wf v) wm O :=
  fix_back (CellsAt.addW (fix_cells h) hv)

theorem mcr_add {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) {v : Nat} (hv : v / 64 < M) :
    m.storeInt (cellAddr 8 pm (v / 64)) 8 (wm (v / 64) ||| bitAt (v % 64)).toInt =⋆
      A ⋆ Body r vs ra pf pm M wf (addW wm v) O :=
  mcr_back (CellsAt.addW (mcr_cells h) hv)

/-- `fix`'s cells first, for `memset(fix)`. -/
theorem ms_f {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) :
    m =⋆ A ⋆ (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆
      (CellsAt 8 pm (words wm) M ⋆ O)))) := by
  unfold Body at h
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (A ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pm (words wm) M ⋆ O))))) := by ac_rfl
  rw [e] at h; exact h

/-- Back from `memset(fix)`: `fix` is empty. -/
theorem ms_f' {m : Mem 64} {A : Mem 64 → Prop} {r d : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ (Reserve 0 d ⋆ (CellsAt 8 pf (fun _ => 0) M ⋆ (CellsAt 8 (r - 72) vs 9 ⋆
      (RetCell ra r ⋆ (CellsAt 8 pm (words wm) M ⋆ O)))))) :
    m =⋆ A ⋆ Body r vs ra pf pm M (fun _ => 0#64) wm O := by
  simp only [Reserve, Owned.zero, emp_sep] at h
  rw [words_zero] at h
  unfold Body
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words fun _ => 0#64) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (A ⋆ (CellsAt 8 pf (words fun _ => 0#64) M ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pm (words wm) M ⋆ O))))) := by ac_rfl
  rw [e]; exact h

/-- `mcr`'s cells first, for `memset(mcr)`. -/
theorem ms_m {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf wm : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Body r vs ra pf pm M wf wm O) :
    m =⋆ A ⋆ (CellsAt 8 pm (words wm) M ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆
      (CellsAt 8 pf (words wf) M ⋆ O)))) := by
  unfold Body at h
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words wm) M ⋆ O))))) = (A ⋆ (CellsAt 8 pm (words wm) M ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆ O))))) := by ac_rfl
  rw [e] at h; exact h

/-- Back from `memset(mcr)`: `mcr` is empty. -/
theorem ms_m' {m : Mem 64} {A : Mem 64 → Prop} {r d : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {pf pm : BitVec 64} {M : Nat} {wf : Nat → BitVec 64} {O : Mem 64 → Prop}
    (h : m =⋆ A ⋆ (Reserve 0 d ⋆ (CellsAt 8 pm (fun _ => 0) M ⋆ (CellsAt 8 (r - 72) vs 9 ⋆
      (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆ O)))))) :
    m =⋆ A ⋆ Body r vs ra pf pm M wf (fun _ => 0#64) O := by
  simp only [Reserve, Owned.zero, emp_sep] at h
  rw [words_zero] at h
  unfold Body
  have e : (A ⋆ (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆
      (CellsAt 8 pm (words fun _ => 0#64) M ⋆ O))))) = (A ⋆ (CellsAt 8 pm (words fun _ => 0#64) M ⋆
      (CellsAt 8 (r - 72) vs 9 ⋆ (RetCell ra r ⋆ (CellsAt 8 pf (words wf) M ⋆ O))))) := by ac_rfl
  rw [e]; exact h

/-- At `L405fa9` (or `L406003`) with `ecx = c`: the frame and the registers of the loop. -/
structure LoopAt (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent nautilBit 512 s.dmem
  mem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 80) ⋆ Body t.regs.rsp.toBitVec vs ra pf pm M
    wf wm (Oth n pl pp lab ptn R t.regs.rsp.toBitVec)
  rbx : s.regs.rbx.toBitVec = pl
  rbp : s.regs.rbp.toBitVec = pp
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  r13 : s.regs.r13.toBitVec = pf
  r14 : s.regs.r14.toBitVec = pm
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 n

/-- At `memset`'s entry, for `EMPTYSET` of the set at `d`: the return address `retA` below the
frame, `memset(d, 0, 8 m)`'s arguments, and the registers the rest of `fmptn` needs. -/
structure AtMs (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (retA : Int64) (d : BitVec 64) (s : MachineData) :
    Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 80
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent nautilBit 512 s.dmem
  mem : s.dmem =⋆ RetCell retA (t.regs.rsp.toBitVec - 80) ⋆ Body t.regs.rsp.toBitVec vs ra pf pm M
    wf wm (Oth n pl pp lab ptn R t.regs.rsp.toBitVec)
  rbx : s.regs.rbx.toBitVec = pl
  rbp : s.regs.rbp.toBitVec = pp
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  r13 : s.regs.r13.toBitVec = pf
  r14 : s.regs.r14.toBitVec = pm
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rdi : s.regs.rdi.toBitVec = d
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat = 8 * M

/-- An indexed address `base + idx * k`. -/
theorem idx_cell (p : BitVec 64) (k c : Nat) :
    p + BitVec.ofNat 64 c * BitVec.ofInt 64 ((k : Nat) : Int) = cellAddr k p c := by
  rw [cellAddr, BitVec.ofInt_natCast, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem sx_rcx {x : UInt64} {c : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hc : c < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 c := by
  rw [ofNat32_toNat, h, signExtend_ofNat32 hc]

theorem low32_replaceLow (z : ZmmValue) (X : BitVec 128) :
    (BitVec.replaceLow z X).setWidth 32 = X.setWidth 32 := by
  rw [← BitVec.setWidth_setWidth_of_le (BitVec.replaceLow (w := 512) z X) (show 32 ≤ 128 by omega)]
  exact congrArg (BitVec.setWidth 32) (setWidth_replaceLow (w := 512) z X (by omega))

theorem lab_val (lab : Array Nat) (c : Nat) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt lab c))) = BitVec.ofNat 32 lab[c]! := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]

/-- The low dword of a packed dword operation. -/
theorem low32_packed (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec 128) :
    (BitVec.packedBinOp 32 op a b).setWidth 32 = op (a.setWidth 32) (b.setWidth 32) := by
  simp only [BitVec.packedBinOp, BitVec.ofLanes, show 128 / 32 = 4 from rfl, List.range,
    List.range.loop, List.foldl, BitVec.lane]
  generalize op (a.extractLsb' (32 * 1) 32) (b.extractLsb' (32 * 1) 32) = x1
  generalize op (a.extractLsb' (32 * 2) 32) (b.extractLsb' (32 * 2) 32) = x2
  generalize op (a.extractLsb' (32 * 3) 32) (b.extractLsb' (32 * 3) 32) = x3
  have h0 : ∀ x : BitVec 128, x.extractLsb' (32 * 0) 32 = x.setWidth 32 := by
    intro x; ext i hi; simp
  rw [h0, h0]
  generalize op (a.setWidth 32) (b.setWidth 32) = x0
  ext i hi
  simp

/-- `pminsd` on non-negative `int`s. -/
theorem smin_ofNat32 {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (if (BitVec.ofNat 32 y).slt (BitVec.ofNat 32 x) then BitVec.ofNat 32 y else BitVec.ofNat 32 x) =
      BitVec.ofNat 32 (if y < x then y else x) := by
  rw [BitVec.slt_eq_decide, toInt_ofNat32 hx, toInt_ofNat32 hy]
  by_cases h : y < x <;> simp [h]

/-- `movd %xmm0, %e?x`. -/
theorem movd_low' {w : Nat} (z : BitVec w) :
    BitVec.ofNat 32 (BitVec.ofNat 128 z.toNat).toNat = z.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- `pminsd %xmm1, %xmm0` after `movd (…), %xmm1`, on non-negative `int`s: the low dword is the
`scanMin` step. -/
theorem pminsd_low (z0 z1 : ZmmValue) {x y : Nat} (hz : z0.setWidth 32 = BitVec.ofNat 32 x)
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (BitVec.replaceLow z0 (BitVec.packedBinOp 32 (fun a b => if b.slt a = true then b else a)
      (BitVec.ofNat 128 (BitVec.toNat (w := 512) z0))
      (BitVec.ofNat 128 (BitVec.replaceLow z1
        (BitVec.setWidth 128 (BitVec.ofNat 32 y))).toNat))).setWidth 32 =
      BitVec.ofNat 32 (if y < x then y else x) := by
  rw [low32_replaceLow, low32_packed]
  have h1 : (BitVec.ofNat 128 (BitVec.toNat (w := 512) z0)).setWidth 32 = BitVec.ofNat 32 x :=
    ((BitVec.ofNat_toNat 32 _).symm.trans (movd_low' (w := 512) z0)).trans hz
  have h2 : (BitVec.ofNat 128 (BitVec.replaceLow z1
      (BitVec.setWidth 128 (BitVec.ofNat 32 y))).toNat).setWidth 32 = BitVec.ofNat 32 y := by
    refine ((BitVec.ofNat_toNat 32 _).symm.trans (movd_low' (w := 512) _)).trans ?_
    rw [low32_replaceLow, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 128 by omega),
      BitVec.setWidth_eq]
  rw [h1, h2, smin_ofNat32 hx hy]

/-- `NautyVerified.Proofs.Fmptn.scanMin_snoc` (in a module with CompCert dependencies). -/
theorem scanMin_snoc' (lab : Array Nat) (a k s : Nat) :
    scanMin lab (List.range' a (k + 1)) s =
      if lab[a + k]! < scanMin lab (List.range' a k) s then lab[a + k]!
      else scanMin lab (List.range' a k) s := by
  simp only [scanMin, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul]
  rfl

/-- `NautyVerified.Proofs.Fmptn.scanMin_lt`. -/
theorem scanMin_lt' {lab : Array Nat} {B : Nat} :
    ∀ (l : List Nat) (s : Nat), (∀ i ∈ l, lab[i]! < B) → s < B → scanMin lab l s < B
  | [], _, _, hs => hs
  | i :: l, s, hl, hs => by
    simp only [scanMin, List.foldl_cons]
    apply scanMin_lt' l
    · exact fun j hj => hl j (List.mem_cons_of_mem _ hj)
    · split
      · exact hl i (List.mem_cons_self ..)
      · exact hs

theorem idx_m4 (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 (i + 1) * BitVec.ofInt 64 ((4 : Nat) : Int) +
      BitVec.ofInt 64 (-4 : Int64).toInt = cellAddr 4 p i := by
  rw [cellAddr, show ((-4 : Int64).toInt) = -4 from by decide,
    show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, show BitVec.ofInt 64 (-4) = -4#64 from rfl,
    BitVec.ofNat_add, show 4 * i = i * 4 by omega, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 i = x
  bv_omega

theorem low32_low64 {x : BitVec 32} : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem setW_ofNat32 {x : Nat} (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- A hypothesis kept out of `sym`'s sight (it would try to use a continuation at a `pc` it
reaches). -/
def Hide (p : Prop) : Prop := p

theorem Hide.mk {p : Prop} (h : p) : Hide p := h
theorem Hide.out {p : Prop} (h : Hide p) : p := h

section Blocks
variable [WellFormedLayout fmptnProg]

/-- The final state: returned to `ra` (80 bytes of stack), with the two sets holding HexGraphIso's
`fmptn`. -/
def FDone (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64) (lab ptn : Array Nat)
    (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = ra ∧ ∃ wf' wm' : Nat → BitVec 64,
    SetRep wf' M (Hex.GraphIso.Nauty.fmptn lab ptn level n).1 ∧
    SetRep wm' M (Hex.GraphIso.Nauty.fmptn lab ptn level n).2 ∧
    SysV.Ret 80 (Args t.regs.rsp.toBitVec n pl pp lab ptn pf pm M wf' wm' R) ra t st.data

/-- `L406003: add $24, %rsp`, the six `pop`s and `ret`. -/
theorem exit_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (hsl : SavedOk t vs) (wf wm : Nat → BitVec 64)
    (hf : SetRep wf M (Hex.GraphIso.Nauty.fmptn lab ptn level n).1)
    (hm : SetRep wm M (Hex.GraphIso.Nauty.fmptn lab ptn level n).2) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 80) ⋆ Body t.regs.rsp.toBitVec vs ra pf pm M
      wf wm (Oth n pl pp lab ptn R t.regs.rsp.toBitVec)) :
    Eventually (step1 fmptnProg.toExecutable) (FDone t ra n pl pp lab ptn level pf pm M R)
      ⟨s, fmptnProg.toExecutable.addrOf 76⟩ := by
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 6) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 7) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 8) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e3, e4, e5, e6, e7, e8⟩ := slots_regs hsl
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, wf, wm, hf, hm, ?_, hdf, ⟨e3, e4, e5, e6, e7, e8⟩, ret_mem hmem⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

set_option maxHeartbeats 1000000 in
/-- `cltq; shl $3; or %rdx, (%r13,%rax); or %rdx, (%r14,%rax); cmp %ecx, %r15d; jle L406003`:
`ADDELEMENT` of `v` (`eax = v / 64`, `rdx = bit[v % 64]`) to both sets, `ecx = c + 1`. -/
theorem sing2_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s) (c v : Nat) (hcn : c < n)
    (hn : n < 2 ^ 31) (hvM : v / 64 < M) (hM : M < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (c + 1))
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v / 64))
    (hrdx : s.regs.rdx.toBitVec = bitAt (v % 64)) {P : MachineState → Prop}
    (hK : ∀ s', LoopAt t ra n pl pp lab ptn level pf pm M R vs (addW wf v) (addW wm v) s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (c + 1) →
      Eventually (step1 fmptnProg.toExecutable) P
        ⟨s', fmptnProg.toExecutable.addrOf (if c + 1 < n then 50 else 76)⟩) :
    Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 44⟩ := by
  have hf := fix_cells ha.mem
  obtain ⟨Ff, hFf⟩ := CellsAt.load hf hvM
  sym =>
  kstep 2
  tactic =>
  rename_i a cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  have hav : a = s.regs.rax.toBitVec := by simp (config := { zetaDelta := true })
  clear_value a cnt; subst hcnt hav
  simp only [show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    show (3 : Nat) < 64 from by decide, Bool.false_eq_true, ↓reduceIte]
  have hw : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.signExtend 64
      (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat).toNat <<< 3 = BitVec.ofNat 64 (8 * (v / 64)) := by
    rw [hrax, signExtend_ofNat32 (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  simp only [hw]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFf ?_
    kaddr
    exact (or_addr ha.r13 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hFf ?_
    kaddr
    exact (or_addr ha.r13 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [or_addr ha.r13, or_val, hrdx]
  have hm1 := fix_add ha.mem hvM
  have hab1 := ha.absent.store hFf (Int.toBytes_length _ _) (wf (v / 64) ||| bitAt (v % 64)).toInt
  generalize Mem.storeInt s.dmem (cellAddr 8 pf (v / 64)) 8 (wf (v / 64) ||| bitAt (v % 64)).toInt = dm1 at hm1 hab1 ⊢
  obtain ⟨Fm, hFm⟩ := CellsAt.load (mcr_cells hm1) hvM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    exact (or_addr ha.r14 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    exact (or_addr ha.r14 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [or_addr ha.r14, or_val, hrdx]
  have hm2 := mcr_add hm1 hvM
  have hab2 := hab1.store hFm (Int.toBytes_length _ _) (wm (v / 64) ||| bitAt (v % 64)).toInt
  generalize Mem.storeInt dm1 (cellAddr 8 pm (v / 64)) 8 (wm (v / 64) ||| bitAt (v % 64)).toInt = dm2 at hm2 hab2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 n - BitVec.ofNat 32 (c + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, ha.r15, hrcx]
  clear_value vc; subst hvc
  simp only [ofNat32_toNat, ha.r15, hrcx]
  simp only [cond_le32]
  simp only [toInt_ofNat32 hn, toInt_ofNat32 (show c + 1 < 2 ^ 31 by omega), Int.ofNat_le]
  have hl : LoopAt t ra n pl pp lab ptn level pf pm M R vs (addW wf v) (addW wm v)
      { s with regs := { s.regs with rax := { toBitVec := BitVec.ofNat 64 (8 * (v / 64)) } },
               status := ‹_›, dmem := dm2 } :=
    ⟨ha.rsp, ha.df, ha.rom, hab2, hm2, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩
  by_cases hend : n ≤ c + 1
  · simp only [hend, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [show ¬ c + 1 < n by omega] using hK _ hl hrcx
  · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [show c + 1 < n by omega] using hK _ hl hrcx

/-- One step of the scan at `L405fc8`: position `i` of the cell `[c, e]`. -/
theorem scan_step (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (c e : Nat) (he : e < n)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptn[x]! < 2 ^ 31)
    (hls : ∀ x < n, lab[x]! < n)
    (hin : ∀ j, c ≤ j → j < e → level < ptn[j]!) (hend : ptn[e]! ≤ level)
    {P : MachineState → Prop}
    (hK : ∀ s', LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
      s'.zmms.zmm0.setWidth 32 = BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (e - c)) lab[c]!) →
      s'.regs.rdx.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (e - c)) lab[c]!) →
      Eventually (step1 fmptnProg.toExecutable) P ⟨s', fmptnProg.toExecutable.addrOf 67⟩)
    (i : Nat) (s : MachineData) (hci : c < i) (hie : i ≤ e)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hz : s.zmms.zmm0.setWidth 32 =
      BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (i - 1 - c)) lab[c]!))
    (hnext : ∀ s', LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s' → i < e →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) →
      s'.zmms.zmm0.setWidth 32 =
        BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (i - c)) lab[c]!) →
      Eventually (step1 fmptnProg.toExecutable) P ⟨s', fmptnProg.toExecutable.addrOf 59⟩) :
    Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 59⟩ := by
  obtain ⟨Fl, hl⟩ := lab_load ha.mem (show i < n by omega)
  obtain ⟨Fp, hp⟩ := ptn_load ha.mem (show i < n by omega)
  replace hnext := Hide.mk hnext
  replace hK := Hide.mk hK
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    kaddr
    rw [ha.rbx, hrax, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [lab_val]
  sym =>
  kstep 4
  tactic =>
  rename_i a _
  have hav : a = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) [hrax]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value a; subst hav
  have hm : scanMin lab (List.range' (c + 1) (i - 1 - c)) lab[c]! < n :=
    scanMin_lt' _ _ (fun x hx => hls x (by simp [List.mem_range'] at hx; omega)) (hls c (by omega))
  have hli := hls i (by omega)
  generalize hz0 : BitVec.replaceLow s.zmms.zmm0 (BitVec.packedBinOp 32 _ _ _) = z0
  have hz0' : z0.setWidth 32 =
      BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (i - c)) lab[c]!) := by
    rw [← hz0, pminsd_low _ _ hz (by omega) (by omega),
      show i - c = (i - 1 - c) + 1 by omega, scanMin_snoc', show c + 1 + (i - 1 - c) = i by omega]
  clear hz0
  simp only [movd_low']
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    rw [ha.rbp, idx_m4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hps i (by omega)
  have hcnd : (!st.zf && (st.sf == st.of)) = decide (level < ptn[i]!) := by
    rw [← hst]
    simp only
    rw [cond_g32]
    simp only [ofNat32_toNat, ha.r12, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : level < ptn[i]!
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hie' : i < e := by
      rcases Nat.lt_or_ge i e with h | h
      · exact h
      · exact absurd hend (by rw [show e = i by omega]; omega)
    exact hnext.out _ ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩ hie' rfl hz0'
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hie' : i = e := by
      rcases Nat.lt_or_ge i e with h | h
      · exact absurd (hin i (by omega) h) hlt
      · omega
    subst hie'
    refine hK.out _ ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩ ?_ hz0' ?_
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)).setWidth 32 = _
      rw [low32_low64, ofNat32_toNat, hrax]
      apply BitVec.eq_of_toNat_eq; simp
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 z0)).setWidth 32 = _
      rw [low32_low64, hz0']

/-- `L405fc8`: the scan for the least label of the cell `[c, e]`, from position `i`. -/
theorem scan_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (c e : Nat) (he : e < n)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptn[x]! < 2 ^ 31)
    (hls : ∀ x < n, lab[x]! < n)
    (hin : ∀ j, c ≤ j → j < e → level < ptn[j]!) (hend : ptn[e]! ≤ level)
    {P : MachineState → Prop}
    (hK : ∀ s', LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
      s'.zmms.zmm0.setWidth 32 = BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (e - c)) lab[c]!) →
      s'.regs.rdx.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (e - c)) lab[c]!) →
      Eventually (step1 fmptnProg.toExecutable) P ⟨s', fmptnProg.toExecutable.addrOf 67⟩) :
    ∀ k i s, e - i = k → c < i → i ≤ e →
      LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i →
      s.zmms.zmm0.setWidth 32 = BitVec.ofNat 32 (scanMin lab (List.range' (c + 1) (i - 1 - c)) lab[c]!) →
      Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 59⟩ := by
  intro k
  induction k with
  | zero =>
    intro i s hk hci hie ha hrax hz
    refine scan_step t ra n pl pp lab ptn level pf pm M R vs wf wm c e he hn hlev hps hls hin hend
      hK i s hci hie ha hrax hz fun _ _ hlt _ _ => absurd hlt (by omega)
  | succ k ih =>
    intro i s hk hci hie ha hrax hz
    refine scan_step t ra n pl pp lab ptn level pf pm M R vs wf wm c e he hn hlev hps hls hin hend
      hK i s hci hie ha hrax hz fun s' ha' hlt hrax' hz' => ?_
    exact ih (i + 1) s' (by omega) (by omega) (by omega) ha' hrax'
      (by rw [show i + 1 - 1 - c = i - c by omega]; exact hz')

/-- `cltq; or %rdx, (%r14,%rax,8); cmp %ecx, %r15d; jg L405fa9`: `ADDELEMENT` of `v` (`eax = v / 64`,
`rdx = bit[v % 64]`) to `mcr`, `ecx = e + 1`. -/
theorem tail2_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s) (e v : Nat) (hen : e < n)
    (hn : n < 2 ^ 31) (hvM : v / 64 < M) (hM : M < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e + 1))
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v / 64))
    (hrdx : s.regs.rdx.toBitVec = bitAt (v % 64)) {P : MachineState → Prop}
    (hK : ∀ s', LoopAt t ra n pl pp lab ptn level pf pm M R vs wf (addW wm v) s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e + 1) →
      Eventually (step1 fmptnProg.toExecutable) P
        ⟨s', fmptnProg.toExecutable.addrOf (if e + 1 < n then 50 else 76)⟩) :
    Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 72⟩ := by
  replace hK := Hide.mk hK
  obtain ⟨Fm, hFm⟩ := CellsAt.load (mcr_cells ha.mem) hvM
  sym =>
  kstep 1
  tactic =>
  rename_i a
  have hav : a = s.regs.rax.toBitVec := by simp (config := { zetaDelta := true })
  clear_value a; subst hav
  simp only [hrax, signExtend_ofNat32 (show v / 64 < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    rw [ha.r14, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hFm ?_
    kaddr
    rw [ha.r14, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [ha.r14, idx_cell, or_val, hrdx]
  have hm2 := mcr_add ha.mem hvM
  have hab2 := ha.absent.store hFm (Int.toBytes_length _ _) (wm (v / 64) ||| bitAt (v % 64)).toInt
  generalize Mem.storeInt s.dmem (cellAddr 8 pm (v / 64)) 8 (wm (v / 64) ||| bitAt (v % 64)).toInt = dm2 at hm2 hab2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 n - BitVec.ofNat 32 (e + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, ha.r15, hrcx]
  clear_value vc; subst hvc
  simp only [ofNat32_toNat, ha.r15, hrcx]
  simp only [cond_g32]
  simp only [toInt_ofNat32 hn, toInt_ofNat32 (show e + 1 < 2 ^ 31 by omega), Int.ofNat_lt]
  have hl : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf (addW wm v)
      { s with regs := { s.regs with rax := { toBitVec := BitVec.ofNat 64 (v / 64) } },
               status := ‹_›, dmem := dm2 } :=
    ⟨ha.rsp, ha.df, ha.rom, hab2, hm2, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩
  by_cases hend : e + 1 < n
  · simp only [hend, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [hend] using hK.out _ hl hrcx
  · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simpa [hend] using hK.out _ hl hrcx

/-- The prologue (`L405f10` to the `EMPTYSET(fix)` guard): six pushes, the arguments into
`rbx`, `rbp`, `r12d`, `r13`, `r14`, `r15d` (`n` from the stack), `rcx = 8 m`, `rdi = fix + 8 m`. -/
theorem entry_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (wf wm : Nat → BitVec 64)
    (hcall : SysV.Call 80 (Args t.regs.rsp.toBitVec n pl pp lab ptn pf pm M wf wm R) ra t)
    (habs : Absent nautilBit 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = pl) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrcx : t.regs.rcx.toBitVec = pf) (hr8 : t.regs.r8.toBitVec = pm)
    (hr9 : t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hM : M < 2 ^ 31)
    {P : MachineState → Prop}
    (hK : ∀ s vs, SavedOk t vs → LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * M) →
      s.regs.rdi.toBitVec = pf + BitVec.ofNat 64 (8 * M) →
      Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 16⟩) :
    Eventually (step1 fmptnProg.toExecutable) P ⟨t, fmptnProg.toExecutable.addrOf 0⟩ := by
  replace hK := Hide.mk hK
  obtain ⟨-, hdf, hmem⟩ := hcall
  rw [args_eq] at hmem
  obtain ⟨vs0, hm0⟩ := entry_mem hmem
  obtain ⟨F8, hF8⟩ := slot_load hm0 (i := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF8 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a8
  have ha8 : a8 = cellAddr 8 (t.regs.rsp.toBitVec - 72) 8 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a8; subst ha8
  have habs1 := habs.store hF8 (Int.toBytes_length _ _) t.regs.r15.toBitVec.toInt
  have hm1 := slot_store hm0 (i := 8) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at habs1 hm1 ⊢
  obtain ⟨F7, hF7⟩ := slot_load hm1 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF7 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a7
  have ha7 : a7 = cellAddr 8 (t.regs.rsp.toBitVec - 72) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a7; subst ha7
  have habs2 := habs1.store hF7 (Int.toBytes_length _ _) t.regs.r14.toBitVec.toInt
  have hm2 := slot_store hm1 (i := 7) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at habs2 hm2 ⊢
  obtain ⟨F6, hF6⟩ := slot_load hm2 (i := 6) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF6 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (t.regs.rsp.toBitVec - 72) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a6; subst ha6
  have habs3 := habs2.store hF6 (Int.toBytes_length _ _) t.regs.r13.toBitVec.toInt
  have hm3 := slot_store hm2 (i := 6) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at habs3 hm3 ⊢
  obtain ⟨F5, hF5⟩ := slot_load hm3 (i := 5) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 72) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have habs4 := habs3.store hF5 (Int.toBytes_length _ _) t.regs.r12.toBitVec.toInt
  have hm4 := slot_store hm3 (i := 5) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at habs4 hm4 ⊢
  simp only [ofNat32_toNat, hr9, signExtend_ofNat32' hM]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    show (3 : Nat) < 64 from by decide, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _ _
  have h8 : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat <<< 3 =
      BitVec.ofNat 64 (8 * M) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  simp only [h8]
  obtain ⟨F4, hF4⟩ := slot_load hm4 (i := 4) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 72) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have habs5 := habs4.store hF4 (Int.toBytes_length _ _) t.regs.rbp.toBitVec.toInt
  have hm5 := slot_store hm4 (i := 4) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at habs5 hm5 ⊢
  obtain ⟨F3, hF3⟩ := slot_load hm5 (i := 3) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 72) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have habs6 := habs5.store hF3 (Int.toBytes_length _ _) t.regs.rbx.toBitVec.toInt
  have hm6 := slot_store hm5 (i := 3) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at habs6 hm6 ⊢
  obtain ⟨bs, Fn, hbl, hbv, hbn⟩ := n_load hm6
  sym =>
  kstep 4
  case h_mem => tactic =>
    refine sep_at_eq' hbn ?_
    simp (config := { zetaDelta := true }) only [cellAddr]
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from by decide]
    bv_omega
  case h_len => exact hbl
  kstep 0
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec - 72 := by
    simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0']; bv_omega
  clear_value vr; subst hvr
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd vs0 8 t.regs.r15.toBitVec.toInt) 7
      t.regs.r14.toBitVec.toInt) 6 t.regs.r13.toBitVec.toInt) 5 t.regs.r12.toBitVec.toInt) 4
      t.regs.rbp.toBitVec.toInt) 3 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 8 t.regs.r15.toBitVec.toInt) 7
      t.regs.r14.toBitVec.toInt) 6 t.regs.r13.toBitVec.toInt) 5 t.regs.r12.toBitVec.toInt) 4
      t.regs.rbp.toBitVec.toInt) 3 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  refine hK.out _ vs1 hsav ⟨rfl, hdf, rfl, habs6, hm6, hrdi, hrsi, ?_, hrcx, hr8, ?_⟩ rfl ?_
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.rdx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, ofNat32_toNat, hrdx]
  · show (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs))).setWidth 32 = _
    rw [setWidth_setWidth32, hbv, BitVec.ofInt_natCast]
  · kaddr
    rw [hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]

/-- `cmp %rdi, %r13; jae` (not taken: `fix` does not wrap), `mov %rcx, %rdx; sub %rcx, %rdi;
xor %esi, %esi; mov %rcx, 8(%rsp); call memset`. -/
theorem guard1_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * M))
    (hrdi : s.regs.rdi.toBitVec = pf + BitVec.ofNat 64 (8 * M))
    (hM : 0 < M) (hM2 : M < 2 ^ 31) (hpf : pf.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 fmptnProg.toExecutable)
      (fun st => st.pc = fmptnProg.toExecutable.addrOf 23 + -18005 ∧
        AtMs t ra n pl pp lab ptn level pf pm M R (upd vs 1 (BitVec.ofNat 64 (8 * M)).toInt) wf wm
          (fmptnProg.toExecutable.addrOf 23) pf st.data)
      ⟨s, fmptnProg.toExecutable.addrOf 16⟩ := by
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = pf - (pf + BitVec.ofNat 64 (8 * M)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ha.r13, hrdi]
  clear_value v; subst hv
  have hlt : (pf + BitVec.ofNat 64 (8 * M)).toNat = pf.toNat + 8 * M := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * M < 2 ^ 64),
      Nat.mod_eq_of_lt hpf]
  have hc : (!((pf - (pf + BitVec.ofNat 64 (8 * M))).unsigned !=
      s.regs.r13.toBitVec.unsigned - s.regs.rdi.toBitVec.unsigned)) = false := by
    have := pf.isLt
    simp only [ha.r13, hrdi, BitVec.unsigned, hlt]
    simp [BitVec.toNat_sub, hlt]
    omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F1, hF1⟩ := slot_load ha.mem (i := 1) (by omega)
  have hr := ha.rsp
  sym =>
  kstep 4
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    simp (config := { zetaDelta := true }) only [cellAddr]
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide, hr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vdi _ vsi _
  have hvdi : vdi = pf := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrdi, hrcx]; bv_omega
  have hvsi : vsi = 0#32 := by
    simp (config := { zetaDelta := true })
  clear_value vdi vsi; subst vdi vsi
  kaddr
  simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide, hr, hrcx]
  have hab1 := ha.absent.store hF1 (Int.toBytes_length _ _) (BitVec.ofNat 64 (8 * M)).toInt
  rw [show cellAddr 8 (t.regs.rsp.toBitVec - 72) 1 = t.regs.rsp.toBitVec - 72 + 8#64 by
    simp only [cellAddr]] at hab1
  have hm1 := slot_store ha.mem (i := 1) (by omega)
    (show t.regs.rsp.toBitVec - 72 + 8#64 = cellAddr 8 (t.regs.rsp.toBitVec - 72) 1 by
      simp only [cellAddr]) (BitVec.ofNat 64 (8 * M)).toInt
  generalize Mem.storeInt s.dmem (t.regs.rsp.toBitVec - 72 + 8#64) 8 (BitVec.ofNat 64 (8 * M)).toInt
    = dm1 at hab1 hm1 ⊢
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hm (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = t.regs.rsp.toBitVec - 80 := by
    simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value r; subst hr'
  refine .done _ ⟨rfl, ?_⟩
  exact { rsp := rfl, df := ha.df, rom := ha.rom, absent := hab1.store hm hbs _,
          mem := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _,
          rbx := ha.rbx, rbp := ha.rbp, r12 := ha.r12, r13 := ha.r13, r14 := ha.r14, r15 := ha.r15,
          rdi := rfl, rsi := by simp, rdx := by simp; omega }

/-- After `memset(fix)`: `mov 8(%rsp), %rcx; lea (%r14,%rcx), %rdi; cmp %rdi, %r14; jae` (not
taken), `mov %rcx, %rdx; sub %rcx, %rdi; xor %esi, %esi; call memset`. -/
theorem guard2_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s)
    (hv1 : vs 1 = (BitVec.ofNat 64 (8 * M)).toInt)
    (hM : 0 < M) (hM2 : M < 2 ^ 31) (hpm : pm.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 fmptnProg.toExecutable)
      (fun st => st.pc = fmptnProg.toExecutable.addrOf 32 + -18032 ∧
        AtMs t ra n pl pp lab ptn level pf pm M R vs wf wm (fmptnProg.toExecutable.addrOf 32) pm
          st.data)
      ⟨s, fmptnProg.toExecutable.addrOf 23⟩ := by
  obtain ⟨F1, hF1⟩ := slot_load ha.mem (i := 1) (by omega)
  have hr := ha.rsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    simp (config := { zetaDelta := true }) only [cellAddr]
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide, hr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [hv1, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  sym => kstep 3; tactic =>
  rename_i v _
  have h1 : ∀ x : BitVec 64, x * BitVec.ofInt 64 ((1 : Nat) : Int) = x := fun x => by simp
  kaddr
  simp only [h1, ha.r14]
  simp only [ofNat_toNat_shr0']
  have hlt : (pm + BitVec.ofNat 64 (8 * M)).toNat = pm.toNat + 8 * M := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * M < 2 ^ 64),
      Nat.mod_eq_of_lt hpm]
  have hc : (!((pm - (pm + BitVec.ofNat 64 (8 * M))).unsigned !=
      pm.unsigned - (pm + BitVec.ofNat 64 (8 * M)).unsigned)) = false := by
    have := pm.isLt
    simp only [BitVec.unsigned, hlt]
    simp [BitVec.toNat_sub, hlt]
    omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bs, hbs, hm⟩ := Owned.elim ha.mem
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq' hm (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i vdi _ vsi _ r
  have hvdi : vdi = pm := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_bv]; bv_omega
  have hvsi : vsi = 0#32 := by
    simp (config := { zetaDelta := true })
  have hr' : r = t.regs.rsp.toBitVec - 80 := by
    simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value vdi vsi r; subst vdi vsi r
  refine .done _ ⟨rfl, ?_⟩
  exact { rsp := rfl, df := ha.df, rom := ha.rom, absent := ha.absent.store hm hbs _,
          mem := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _,
          rbx := ha.rbx, rbp := ha.rbp, r12 := ha.r12, r13 := ha.r13, r14 := ha.r14, r15 := ha.r15,
          rdi := rfl, rsi := by simp, rdx := by simp; omega }

end Blocks

section Bit
variable [WellFormedLayout fmptnProg]
use_load_rom

/-- `L405f80`: a singleton cell `{v}` (`ecx = c`, `xmm0`/`edx` hold `v`): `bit[v & 63]` from
`.rodata`, then `sing2_spec`. -/
theorem sing_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s) (c v : Nat) (hcn : c < n)
    (hn : n < 2 ^ 31) (hvn : v < n) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hz : s.zmms.zmm0.setWidth 32 = BitVec.ofNat 32 v)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v) {P : MachineState → Prop}
    (hK : ∀ s', LoopAt t ra n pl pp lab ptn level pf pm M R vs (addW wf v) (addW wm v) s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (c + 1) →
      Eventually (step1 fmptnProg.toExecutable) P
        ⟨s', fmptnProg.toExecutable.addrOf (if c + 1 < n then 50 else 76)⟩) :
    Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 38⟩ := by
  replace hK := Hide.mk hK
  sym =>
  kstep 4
  tactic =>
  rename_i vd _ vc _ cnt
  have hvd : vd = BitVec.ofNat 32 (v % 64) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
    exact and63_ofNat32 v
  have hvc : vc = BitVec.ofNat 32 (c + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrcx]
    exact one_add_ofNat32 c
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value vd vc cnt; subst hvd hvc hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  have h1 : (BitVec.ofNat 128 (BitVec.toNat (w := 512) s.zmms.zmm0)).setWidth 32 = BitVec.ofNat 32 v :=
    ((BitVec.ofNat_toNat 32 _).symm.trans (movd_low' (w := 512) _)).trans hz
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, h1,
    sar6_ofNat32 (show v < 2 ^ 31 by omega), setW_ofNat32 (show v % 64 < 2 ^ 32 by omega)]
  have hj : v % 64 < 64 := Nat.mod_lt _ (by omega)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj]
    exact loadInt_none (by decide) (ha.absent (8 * (v % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj, ha.rom]
    exact hbit _ hj
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  refine sing2_spec t ra n pl pp lab ptn level pf pm M R vs wf wm _ ?_ c v hcn hn (by omega) hM
    (setWidth_setWidth32 _) (setWidth_setWidth32 _) rfl hK.out
  exact ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩

/-- After the scan of the cell `[c, e]` (`ecx = e`, `xmm0`/`edx` hold its least label `v`):
`bit[v & 63]` from `.rodata`, then `tail2_spec`. -/
theorem tail_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s) (e v : Nat) (hen : e < n)
    (hn : n < 2 ^ 31) (hvn : v < n) (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hz : s.zmms.zmm0.setWidth 32 = BitVec.ofNat 32 v)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v) {P : MachineState → Prop}
    (hK : ∀ s', LoopAt t ra n pl pp lab ptn level pf pm M R vs wf (addW wm v) s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e + 1) →
      Eventually (step1 fmptnProg.toExecutable) P
        ⟨s', fmptnProg.toExecutable.addrOf (if e + 1 < n then 50 else 76)⟩) :
    Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 67⟩ := by
  replace hK := Hide.mk hK
  sym =>
  kstep 4
  tactic =>
  rename_i vd _ vc _ cnt
  have hvd : vd = BitVec.ofNat 32 (v % 64) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
    exact and63_ofNat32 v
  have hvc : vc = BitVec.ofNat 32 (e + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrcx]
    exact one_add_ofNat32 e
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value vd vc cnt; subst hvd hvc hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  have h1 : (BitVec.ofNat 128 (BitVec.toNat (w := 512) s.zmms.zmm0)).setWidth 32 = BitVec.ofNat 32 v :=
    ((BitVec.ofNat_toNat 32 _).symm.trans (movd_low' (w := 512) _)).trans hz
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, h1,
    sar6_ofNat32 (show v < 2 ^ 31 by omega), setW_ofNat32 (show v % 64 < 2 ^ 32 by omega)]
  have hj : v % 64 < 64 := Nat.mod_lt _ (by omega)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj]
    exact loadInt_none (by decide) (ha.absent (8 * (v % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv]
    rw [nautilBit_addr hj, ha.rom]
    exact hbit _ hj
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  refine tail2_spec t ra n pl pp lab ptn level pf pm M R vs wf wm _ ?_ e v hen hn (by omega) hM
    (setWidth_setWidth32 _) (setWidth_setWidth32 _) rfl hK.out
  exact ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩

end Bit

section Cell
variable [WellFormedLayout fmptnProg]

/-- `L405fa9`: the cell starting at `c` (ending at `cellEnd ptn level c`), one `cellStep`. -/
theorem head_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s) (c : Nat) (hc : c < n)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptn[x]! < 2 ^ 31)
    (hls : ∀ x < n, lab[x]! < n) (hsz : ptn.size = n) (hlast : ptn[n - 1]! ≤ level)
    (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) (hbit : RomCells 8 nautilBit bitU 64 t.rom)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (fx mc : VSet n) (hfx : SetRep wf M fx) (hmc : SetRep wm M mc) {P : MachineState → Prop}
    (hK : ∀ s' wf' wm', LoopAt t ra n pl pp lab ptn level pf pm M R vs wf' wm' s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (cellEnd ptn level c + 1) →
      SetRep wf' M (cellStep lab (fx, mc) (c, cellEnd ptn level c)).1 →
      SetRep wm' M (cellStep lab (fx, mc) (c, cellEnd ptn level c)).2 →
      Eventually (step1 fmptnProg.toExecutable) P
        ⟨s', fmptnProg.toExecutable.addrOf (if cellEnd ptn level c + 1 < n then 50 else 76)⟩) :
    Eventually (step1 fmptnProg.toExecutable) P ⟨s, fmptnProg.toExecutable.addrOf 50⟩ := by
  replace hK := Hide.mk hK
  obtain ⟨Fl, hl⟩ := lab_load ha.mem hc
  obtain ⟨Fp, hp⟩ := ptn_load ha.mem hc
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    kaddr
    rw [sx_rcx hrcx (by omega), ha.rbx, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [lab_val]
  generalize hz0 : BitVec.replaceLow s.zmms.zmm0 _ = z0
  have hz0' : z0.setWidth 32 = BitVec.ofNat 32 lab[c]! := by
    rw [← hz0, low32_replaceLow, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  clear hz0
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    rw [sx_rcx hrcx (by omega), ha.rbp, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hps c hc
  have hcnd : ((st.sf != st.of) || st.zf) = decide (ptn[c]! ≤ level) := by
    rw [← hst]
    simp only
    rw [cond_le32]
    simp only [ofNat32_toNat, ha.r12, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  have hrdx : (BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 128 z0.toNat).toNat)).setWidth 32 =
      BitVec.ofNat 32 lab[c]! := by
    rw [setWidth_setWidth32, movd_low', hz0']
  have hlc := hls c hc
  obtain ⟨hce1, hce2, hce3, hce4⟩ := cellEnd_spec hsz hc hlast
  by_cases hle : ptn[c]! ≤ level
  · simp only [hle, decide_true, ↓reduceIte]
    have hce : cellEnd ptn level c = c := by
      rcases Nat.lt_or_ge c (cellEnd ptn level c) with h | h
      · exact absurd (hce4 c (Nat.le_refl _) h) (by omega)
      · omega
    sym => kstep 0; tactic =>
    refine sing_spec t ra n pl pp lab ptn level pf pm M R vs wf wm _ ?_ c lab[c]! hc hn hlc hnM hM
      hbit ?_ ?_ ?_ fun s' ha' hrcx' => ?_
    · exact ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩
    · exact hrcx
    · exact hz0'
    · exact hrdx
    · have h := hK.out s' _ _ ha' (by rw [hce]; exact hrcx')
        (by rw [hce]; simp only [cellStep, beq_self_eq_true, ↓reduceIte]; exact setRep_addW hfx hlc)
        (by rw [hce]; simp only [cellStep, beq_self_eq_true, ↓reduceIte]; exact setRep_addW hmc hlc)
      rwa [hce] at h
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    rename_i a
    have ha32 : a.setWidth 32 = BitVec.ofNat 32 (c + 1) := by
      simp (config := { zetaDelta := true }) only []
      have := congrArg BitVec.toNat hrcx
      simp at this
      apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [ha32, signExtend_ofNat32 (show c + 1 < 2 ^ 31 by omega)]
    have hce : c < cellEnd ptn level c := by
      rcases Nat.lt_or_ge c (cellEnd ptn level c) with h | h
      · exact h
      · exact absurd (show cellEnd ptn level c = c by omega ▸ hce3) hle
    have hm : scanMin lab (List.range' (c + 1) (cellEnd ptn level c - c)) lab[c]! < n :=
      scanMin_lt' _ _ (fun x hx => hls x (by simp [List.mem_range'] at hx; omega)) hlc
    refine scan_spec t ra n pl pp lab ptn level pf pm M R vs wf wm c (cellEnd ptn level c) hce2 hn
      hlev hps hls (fun j hj hje => hce4 j hj hje) hce3 ?_ _ (c + 1) _ rfl (by omega) (by omega) ?_
      rfl ?_
    · intro s' ha' hrcx' hz' hrdx'
      refine tail_spec t ra n pl pp lab ptn level pf pm M R vs wf wm s' ha' _ _ hce2 hn hm hnM hM
        hbit hrcx' hz' hrdx' fun s'' ha'' hrcx'' => ?_
      have hne : (c == cellEnd ptn level c) = false := by simp; omega
      exact hK.out s'' _ _ ha'' hrcx'' (by simp only [cellStep, hne]; exact hfx)
        (by simp only [cellStep, hne]; exact setRep_addW hmc hm)
    · exact ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩
    · rw [show c + 1 - 1 - c = 0 by omega]; exact hz0'

/-- The cell loop from `ecx = c`: the remaining cells' `cellStep`s, then the exit. -/
theorem loop_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (hsl : SavedOk t vs)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptn[x]! < 2 ^ 31)
    (hls : ∀ x < n, lab[x]! < n) (hsz : ptn.size = n) (hlast : ptn[n - 1]! ≤ level)
    (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) (hbit : RomCells 8 nautilBit bitU 64 t.rom) :
    ∀ k c s (wf wm : Nat → BitVec 64) (fx mc : VSet n), n - c = k → c ≤ n →
      LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s →
      s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      SetRep wf M fx → SetRep wm M mc →
      (∃ F, n - c ≤ F ∧ (cells.go ptn level n F c).foldl (cellStep lab) (fx, mc) =
        fmptn lab ptn level n) →
      Eventually (step1 fmptnProg.toExecutable) (FDone t ra n pl pp lab ptn level pf pm M R)
        ⟨s, fmptnProg.toExecutable.addrOf (if c < n then 50 else 76)⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro c s wf wm fx mc hk hcn ha hrcx hfx hmc ⟨F, hF, hfold⟩
  by_cases hc : c < n
  · rw [if_pos hc]
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [cells_go_succ _ _ _ _ _ hc, List.foldl_cons] at hfold
    have hce := cellEnd_spec hsz hc hlast
    refine head_spec t ra n pl pp lab ptn level pf pm M R vs wf wm s ha c hc hn hlev hps hls hsz
      hlast hnM hM hbit hrcx fx mc hfx hmc fun s' wf' wm' ha' hrcx' hfx' hmc' => ?_
    exact ih (n - (cellEnd ptn level c + 1)) (by omega) _ s' wf' wm' _ _ rfl (by omega) ha' hrcx'
      hfx' hmc' ⟨F', by omega, hfold⟩
  · rw [if_neg hc]
    rw [cells_go_ge _ _ _ _ _ hc, List.foldl_nil] at hfold
    exact exit_spec t ra n pl pp lab ptn level pf pm M R vs hsl wf wm (hfold ▸ hfx) (hfold ▸ hmc) s
      ha.rsp ha.df ha.mem

/-- After `memset(mcr)`: `xor %ecx, %ecx; test %r15d, %r15d; jg L405fa9; jmp L406003`, the loop
from `c = 0` with both sets empty. -/
theorem start_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (vs : Nat → Int) (hsl : SavedOk t vs)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptn[x]! < 2 ^ 31)
    (hls : ∀ x < n, lab[x]! < n) (hsz : ptn.size = n) (hlast : ptn[n - 1]! ≤ level)
    (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) (hbit : RomCells 8 nautilBit bitU 64 t.rom)
    (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs (fun _ => 0#64) (fun _ => 0#64) s) :
    Eventually (step1 fmptnProg.toExecutable) (FDone t ra n pl pp lab ptn level pf pm M R)
      ⟨s, fmptnProg.toExecutable.addrOf 32⟩ := by
  sym => kstep 1; tactic =>
  rename_i vx _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
  clear_value vx; subst hvx
  sym => kstep 1; tactic =>
  rename_i _ vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, ha.r15,
      BitVec.and_self]
  clear_value vt; subst hvt
  have hmsb : (BitVec.ofNat 32 n).msb = false := Fn.msb_ofNat32 hn
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = decide (n = 0) := by
    by_cases h : n = 0
    · subst h; rfl
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he; have := congrArg BitVec.toNat he; simp at this; omega
  simp only [hmsb, hz]
  sym => kstep 1; tactic =>
  have hL := loop_spec t ra n pl pp lab ptn level pf pm M R vs hsl hn hlev hps hls hsz hlast hnM hM
    hbit n 0
  have hfold : ∃ F, n - 0 ≤ F ∧ (cells.go ptn level n F 0).foldl (cellStep lab)
      ((VSet.empty : VSet n), (VSet.empty : VSet n)) = fmptn lab ptn level n :=
    ⟨n, Nat.le_refl _, by rw [fmptn_eq]; rfl⟩
  by_cases h0 : n = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    subst h0
    sym => kstep 1; tactic =>
    rw [show (76 : Nat) = if 0 < 0 then 50 else 76 from rfl]
    refine hL _ (fun _ => 0#64) (fun _ => 0#64) _ _ rfl (Nat.le_refl _) ?_ ?_
      (NautyVerified.Spec.setRep_empty hnM) (NautyVerified.Spec.setRep_empty hnM) hfold
    · exact ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩
    · rfl
  · simp only [h0, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (50 : Nat) = if 0 < n then 50 else 76 from (if_pos (by omega)).symm]
    refine hL _ (fun _ => 0#64) (fun _ => 0#64) _ _ (by omega) (Nat.zero_le _) ?_ ?_
      (NautyVerified.Spec.setRep_empty hnM) (NautyVerified.Spec.setRep_empty hnM) hfold
    · exact ⟨ha.rsp, ha.df, ha.rom, ha.absent, ha.mem, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩
    · rfl

/-- From the entry to the `call memset` for `fix`. -/
theorem seg1_spec (t : MachineData) (ra : Int64) (n : Nat) (pl pp : BitVec 64)
    (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat) (R : Mem 64 → Prop)
    (wf wm : Nat → BitVec 64)
    (hcall : SysV.Call 80 (Args t.regs.rsp.toBitVec n pl pp lab ptn pf pm M wf wm R) ra t)
    (habs : Absent nautilBit 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = pl) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrcx : t.regs.rcx.toBitVec = pf) (hr8 : t.regs.r8.toBitVec = pm)
    (hr9 : t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hM0 : 0 < M) (hM : M < 2 ^ 31)
    (hpf : pf.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 fmptnProg.toExecutable)
      (fun st => st.pc = fmptnProg.toExecutable.addrOf 23 + -18005 ∧ ∃ vs, SavedOk t vs ∧
        vs 1 = (BitVec.ofNat 64 (8 * M)).toInt ∧
        AtMs t ra n pl pp lab ptn level pf pm M R vs wf wm (fmptnProg.toExecutable.addrOf 23) pf
          st.data)
      ⟨t, fmptnProg.toExecutable.addrOf 0⟩ :=
  entry_spec t ra n pl pp lab ptn level pf pm M R wf wm hcall habs hrdi hrsi hrdx hrcx hr8 hr9 hM
    fun s vs hsl ha hrcx' hrdi' => eventually_weaken _ _ _ _
      (fun _ ⟨hpc, hat⟩ => ⟨hpc, _, by simpa [SavedOk, upd] using hsl, by simp [upd], hat⟩)
      (guard1_spec t ra n pl pp lab ptn level pf pm M R vs wf wm s ha hrcx' hrdi' hM0 hM hpf)

end Cell

theorem chunk032_seg1 [WellFormedLayout chunk032] (t : MachineData) (ra : Int64) (n : Nat)
    (pl pp : BitVec 64) (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat)
    (R : Mem 64 → Prop) (wf wm : Nat → BitVec 64)
    (hcall : SysV.Call 80 (Args t.regs.rsp.toBitVec n pl pp lab ptn pf pm M wf wm R) ra t)
    (habs : Absent nautilBit 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = pl) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrcx : t.regs.rcx.toBitVec = pf) (hr8 : t.regs.r8.toBitVec = pm)
    (hr9 : t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hM0 : 0 < M) (hM : M < 2 ^ 31)
    (hpf : pf.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 chunk032.toExecutable)
      (fun st => st.pc = chunk032.toExecutable.addrOf 23 + -18005 ∧ ∃ vs, SavedOk t vs ∧
        vs 1 = (BitVec.ofNat 64 (8 * M)).toInt ∧
        AtMs t ra n pl pp lab ptn level pf pm M R vs wf wm (chunk032.toExecutable.addrOf 23) pf
          st.data)
      ⟨t, chunk032.toExecutable.addrOf 0⟩ := by
  have key : ∀ (q : Program), q = fmptnProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => st.pc = q.toExecutable.addrOf 23 + -18005 ∧ ∃ vs, SavedOk t vs ∧
          vs 1 = (BitVec.ofNat 64 (8 * M)).toInt ∧
          AtMs t ra n pl pp lab ptn level pf pm M R vs wf wm (q.toExecutable.addrOf 23) pf st.data)
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact seg1_spec t ra n pl pp lab ptn level pf pm M R wf wm hcall habs hrdi hrsi hrdx hrcx hr8
      hr9 hM0 hM hpf
  exact key chunk032 chunk032_eq

theorem chunk032_seg2 [WellFormedLayout chunk032] (t : MachineData) (ra : Int64) (n : Nat)
    (pl pp : BitVec 64) (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat)
    (R : Mem 64 → Prop) (vs : Nat → Int) (wf wm : Nat → BitVec 64) (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs wf wm s)
    (hv1 : vs 1 = (BitVec.ofNat 64 (8 * M)).toInt)
    (hM : 0 < M) (hM2 : M < 2 ^ 31) (hpm : pm.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 chunk032.toExecutable)
      (fun st => st.pc = chunk032.toExecutable.addrOf 32 + -18032 ∧
        AtMs t ra n pl pp lab ptn level pf pm M R vs wf wm (chunk032.toExecutable.addrOf 32) pm
          st.data)
      ⟨s, chunk032.toExecutable.addrOf 23⟩ := by
  have key : ∀ (q : Program), q = fmptnProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => st.pc = q.toExecutable.addrOf 32 + -18032 ∧
          AtMs t ra n pl pp lab ptn level pf pm M R vs wf wm (q.toExecutable.addrOf 32) pm st.data)
        ⟨s, q.toExecutable.addrOf 23⟩ := by
    intro q hq; subst hq; intro _
    exact guard2_spec t ra n pl pp lab ptn level pf pm M R vs wf wm s ha hv1 hM hM2 hpm
  exact key chunk032 chunk032_eq

theorem chunk032_seg3 [WellFormedLayout chunk032] (t : MachineData) (ra : Int64) (n : Nat)
    (pl pp : BitVec 64) (lab ptn : Array Nat) (level : Nat) (pf pm : BitVec 64) (M : Nat)
    (R : Mem 64 → Prop) (vs : Nat → Int) (hsl : SavedOk t vs)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptn[x]! < 2 ^ 31)
    (hls : ∀ x < n, lab[x]! < n) (hsz : ptn.size = n) (hlast : ptn[n - 1]! ≤ level)
    (hnM : n ≤ 64 * M) (hM : M < 2 ^ 31) (hbit : RomCells 8 nautilBit bitU 64 t.rom)
    (s : MachineData)
    (ha : LoopAt t ra n pl pp lab ptn level pf pm M R vs (fun _ => 0#64) (fun _ => 0#64) s) :
    Eventually (step1 chunk032.toExecutable) (FDone t ra n pl pp lab ptn level pf pm M R)
      ⟨s, chunk032.toExecutable.addrOf 32⟩ := by
  have key : ∀ (q : Program), q = fmptnProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (FDone t ra n pl pp lab ptn level pf pm M R)
        ⟨s, q.toExecutable.addrOf 32⟩ := by
    intro q hq; subst hq; intro _
    exact start_spec t ra n pl pp lab ptn level pf pm M R vs hsl hn hlev hps hls hsz hlast hnM hM
      hbit s ha
  exact key chunk032 chunk032_eq

/-! ## The calls to `memset`, in the sparse program -/

/-- The return address of the first `call` (`chunk032`'s index 23). -/
noncomputable abbrev fmRet1 : Int64 := (letI := chunk032_WF; chunk032.toExecutable.addrOf 23)

/-- The return address of the second `call` (`chunk032`'s index 32). -/
noncomputable abbrev fmRet2 : Int64 := (letI := chunk032_WF; chunk032.toExecutable.addrOf 32)

/-- Both `call memset`s reach `memset`'s entry (`chunk004`'s index 0, `0x401950`). -/
theorem fmRet1_target :
    fmRet1 + -18005 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [fmRet1, chunk032_exe, chunk004_exe]
  decide +kernel

theorem fmRet2_target :
    fmRet2 + -18032 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [fmRet2, chunk032_exe, chunk004_exe]
  decide +kernel

end Fmptn

open Fmptn in
/-- `fmptn`'s entry in the sparse image (`chunk032`, `0x405f60`). -/
noncomputable def sparseFmptn : Int64 := sparseProg.toExecutable.addrOf 5358

set_option maxHeartbeats 1000000 in
open Fmptn in
/-- **`fmptn` in the sparse image.** `lab`, `ptn` are `int` arrays of `n` vertices (the 7th
argument, on the stack), `fix` and `mcr` `M` setwords each (any contents); the partition's last
cell is closed (`ptn[n-1] ≤ level`). It makes no system call; `fix` and `mcr` end as words
representing HexGraphIso's `fmptn lab ptn level n`. nautil.c's `bit[]` is read from `.rodata`,
which data memory must not shadow. -/
theorem sparse_fmptn_spec (n : Nat) (pl pp : BitVec 64) (lab ptn : Array Nat) (level : Nat)
    (pf pm : BitVec 64) (M : Nat) (wf wm : Nat → BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseFmptn ra
      (fun _ t => SysV.Call 80 (StackInt (t.regs.rsp.toBitVec + 8) n ⋆
          (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆
          (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 pm (words wm) M ⋆ R))))) ra t ∧
        t.regs.rdi.toBitVec = pl ∧ t.regs.rsi.toBitVec = pp ∧
        t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
        t.regs.rcx.toBitVec = pf ∧ t.regs.r8.toBitVec = pm ∧
        t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
        ptn.size = n ∧ (∀ x < n, lab[x]! < n) ∧ (∀ x < n, ptn[x]! < 2147483648) ∧
        ptn[n - 1]! ≤ level ∧ n < 2147483648 ∧ level < 2147483648 ∧ 0 < M ∧ M < 2147483648 ∧
        n ≤ 64 * M ∧ pf.toNat + 8 * M < 2 ^ 64 ∧ pm.toNat + 8 * M < 2 ^ 64 ∧
        t.rom = sparseImage.romMem ∧ Absent nautilBit 512 t.dmem)
      (fun os t os' s => os' = os ∧ ∃ wf' wm' : Nat → BitVec 64,
        SetRep wf' M (fmptn lab ptn level n).1 ∧ SetRep wm' M (fmptn lab ptn level n).2 ∧
        SysV.Ret 80 (StackInt (t.regs.rsp.toBitVec + 8) n ⋆
          (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆
          (CellsAt 8 pf (words wf') M ⋆ (CellsAt 8 pm (words wm') M ⋆ R))))) ra t s) := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hsz, hls, hps, hlast,
    hn, hlev, hM0, hM, hnM, hpf, hpm, hrom, habs⟩ => ?_
  have hbit : RomCells 8 nautilBit bitU 64 t.rom := hrom ▸ sparse_nautilBit
  rw [sparseImage_exe, sparseFmptn, ← show (letI := chunk032_WF;
    chunk032.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 5358 from chunk032_addrOf 0
    (by omega)]
  have h0 := chunk032_eventually (@chunk032_seg1 chunk032_WF t ra n pl pp lab ptn level pf pm M R
    wf wm hcall habs hrdi hrsi hrdx hrcx hr8 hr9 hM0 hM hpf)
  refine eventually_trans _ _ _ _ h0 fun st hst => ?_
  obtain ⟨s, pc⟩ := st
  obtain ⟨hpc, vs, hsl, hv1, ha⟩ := hst
  simp only at hpc ha
  subst hpc
  show Eventually _ _ ({ data := s, pc := fmRet1 + -18005 } : MachineState)
  rw [fmRet1_target]
  have h2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hcall.1
  -- `memset(fix, 0, 8 m)`.
  have hcall1 : SysV.Call 0 (CellsAt 8 pf (words wf) M ⋆ (CellsAt 8 (t.regs.rsp.toBitVec - 72) vs 9 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (CellsAt 8 pm (words wm) M ⋆
        Oth n pl pp lab ptn R t.regs.rsp.toBitVec)))) fmRet1 s := by
    refine ⟨?_, ha.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [ha.rsp]; bv_omega
    · simp only [Reserve, Owned.zero, emp_sep]
      rw [ha.rsp]; exact ms_f ha.mem
  refine call_step1 (Q := fun d => d = s) (ra := fmRet1)
    (Post := fun t' d' => SysV.Ret 0 (CellsAt 8 pf (fun _ => 0) M ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec - 72) vs 9 ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (CellsAt 8 pm (words wm) M ⋆ Oth n pl pp lab ptn R t.regs.rsp.toBitVec)))) fmRet1 t' d' ∧
      d'.regs.rax.toBitVec = pf ∧ d'.rom = t'.rom ∧ Absent nautilBit 512 d'.dmem)
    (.done _ ⟨rfl, rfl⟩)
    (fun d (hd : d = s) => by
      subst hd
      exact memset_cells_sparse 8 M pf (words wf) _ fmRet1 d hcall1 ha.rdi ha.rsi ha.rdx
        (by omega) nautilBit 512 ha.absent)
    (fun _ h => h) fun _ d (hd : _ = s) ⟨hret, _, hrm, hab⟩ => ?_
  subst hd
  obtain ⟨hrsp', hdf', ⟨hbx, hbp, h12, h13, h14, h15⟩, hm'⟩ := hret
  rw [ha.rsp] at hm'
  have hl1 : LoopAt t ra n pl pp lab ptn level pf pm M R vs (fun _ => 0#64) wm d :=
    { rsp := by rw [hrsp', ha.rsp]; bv_omega, df := hdf', rom := by rw [hrm, ha.rom],
      absent := hab, mem := ms_f' hm', rbx := by rw [hbx]; exact ha.rbx,
      rbp := by rw [hbp]; exact ha.rbp, r12 := by rw [h12]; exact ha.r12,
      r13 := by rw [h13]; exact ha.r13, r14 := by rw [h14]; exact ha.r14,
      r15 := by rw [h15]; exact ha.r15 }
  have h1 := chunk032_eventually (@chunk032_seg2 chunk032_WF t ra n pl pp lab ptn level pf pm M R
    vs (fun _ => 0#64) wm d hl1 hv1 hM0 hM hpm)
  refine eventually_trans _ _ _ _ h1 fun st hst => ?_
  obtain ⟨s2, pc2⟩ := st
  obtain ⟨hpc2, ha2⟩ := hst
  simp only at hpc2 ha2
  subst hpc2
  show Eventually _ _ ({ data := s2, pc := fmRet2 + -18032 } : MachineState)
  rw [fmRet2_target]
  -- `memset(mcr, 0, 8 m)`.
  have hcall2 : SysV.Call 0 (CellsAt 8 pm (words wm) M ⋆ (CellsAt 8 (t.regs.rsp.toBitVec - 72) vs 9 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (CellsAt 8 pf (words fun _ => 0#64) M ⋆
        Oth n pl pp lab ptn R t.regs.rsp.toBitVec)))) fmRet2 s2 := by
    refine ⟨?_, ha2.df, ?_⟩
    · show s2.regs.rsp.toBitVec.toNat % 16 = 8
      rw [ha2.rsp]; bv_omega
    · simp only [Reserve, Owned.zero, emp_sep]
      rw [ha2.rsp]; exact ms_m ha2.mem
  refine call_step1 (Q := fun d => d = s2) (ra := fmRet2)
    (Post := fun t' d' => SysV.Ret 0 (CellsAt 8 pm (fun _ => 0) M ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec - 72) vs 9 ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (CellsAt 8 pf (words fun _ => 0#64) M ⋆ Oth n pl pp lab ptn R t.regs.rsp.toBitVec))))
        fmRet2 t' d' ∧
      d'.regs.rax.toBitVec = pm ∧ d'.rom = t'.rom ∧ Absent nautilBit 512 d'.dmem)
    (.done _ ⟨rfl, rfl⟩)
    (fun d (hd : d = s2) => by
      subst hd
      exact memset_cells_sparse 8 M pm (words wm) _ fmRet2 d hcall2 ha2.rdi ha2.rsi ha2.rdx
        (by omega) nautilBit 512 ha2.absent)
    (fun _ h => h) fun _ d2 (hd : _ = s2) ⟨hret2, _, hrm2, hab2⟩ => ?_
  subst hd
  obtain ⟨hrsp2, hdf2, ⟨hbx2, hbp2, h122, h132, h142, h152⟩, hm2⟩ := hret2
  rw [ha2.rsp] at hm2
  have hl2 : LoopAt t ra n pl pp lab ptn level pf pm M R vs (fun _ => 0#64) (fun _ => 0#64) d2 :=
    { rsp := by rw [hrsp2, ha2.rsp]; bv_omega, df := hdf2, rom := by rw [hrm2, ha2.rom],
      absent := hab2, mem := ms_m' hm2, rbx := by rw [hbx2]; exact ha2.rbx,
      rbp := by rw [hbp2]; exact ha2.rbp, r12 := by rw [h122]; exact ha2.r12,
      r13 := by rw [h132]; exact ha2.r13, r14 := by rw [h142]; exact ha2.r14,
      r15 := by rw [h152]; exact ha2.r15 }
  exact chunk032_eventually (@chunk032_seg3 chunk032_WF t ra n pl pp lab ptn level pf pm M R vs hsl
    hn hlev hps hls hsz hlast hnM hM hbit d2 hl2)

end Track4.Sp.Fn
