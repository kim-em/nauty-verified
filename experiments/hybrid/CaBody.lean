import Kraken.X64.OmniSemantics

/-!
# The body of `cheapautom`

The decoded instructions of `asm/cheapautom.S` after the entry label: the dense ELF links them
as `cheapautom` (`caProgram`), the sparse ELF as `cheapautom_sg` (`sparseCaProgram`). The
generated modules check `caProgram = .label "cheapautom" :: caBody` and
`sparseCaProgram = .label "cheapautom_sg" :: caBody` by `rfl` (E6); the Kraken proof is about
`caBody` and is lifted to both programs (`CaLift`).
-/

/-- `cheapautom`'s instructions after its entry label. -/
def caBody : Program :=
 [Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.test
       (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L7")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.test
       (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L8")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.mov
       (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.xor
       (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.xor
       (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.xor
       (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
 Kraken.Directive.label "L14",
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W64)
     (Operation.lea
       (Reg.low (Reg64.rdx) (Width.W64))
       { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 4 })),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W64)
     (Operation.cmp
       (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.a) "L9")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp
       (RegOrMem.mem
         { base := some (RegOrRip.reg (Reg64.rdi)),
           idx := some { reg := Reg64.rax, scale := Width.W32 },
           disp := ConstExpr.int64 0 })
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L10")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp
       (RegOrMem.mem
         { base := some (RegOrRip.reg (Reg64.rdi)),
           idx := some { reg := Reg64.rax, scale := Width.W32 },
           disp := ConstExpr.int64 4 })
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L11")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp
       (RegOrMem.mem
         { base := some (RegOrRip.reg (Reg64.rdi)),
           idx := some { reg := Reg64.rax, scale := Width.W32 },
           disp := ConstExpr.int64 8 })
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L12")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp
       (RegOrMem.mem
         { base := some (RegOrRip.reg (Reg64.rdi)),
           idx := some { reg := Reg64.rax, scale := Width.W32 },
           disp := ConstExpr.int64 12 })
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L13")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W64)
     (Operation.mov
       (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W64)
     (Operation.cmp
       (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L14")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret)),
 Kraken.Directive.label "L9",
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp
       (RegOrMem.mem
         { base := some (RegOrRip.reg (Reg64.rdi)),
           idx := some { reg := Reg64.rax, scale := Width.W32 },
           disp := ConstExpr.int64 0 })
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L10")),
 Kraken.Directive.instr
   (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W64)
     (Operation.cmp
       (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L9")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret)),
 Kraken.Directive.label "L13",
 Kraken.Directive.instr
   (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
 Kraken.Directive.label "L12",
 Kraken.Directive.instr
   (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
 Kraken.Directive.label "L11",
 Kraken.Directive.instr
   (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
 Kraken.Directive.label "L10",
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W64)
     (Operation.mov
       (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
 Kraken.Directive.label "L15",
 Kraken.Directive.instr
   (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp
       (RegOrMem.mem
         { base := some (RegOrRip.reg (Reg64.rdi)),
           idx := some { reg := Reg64.rax, scale := Width.W32 },
           disp := ConstExpr.int64 0 })
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L15")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.add
       (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.sub
       (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
 Kraken.Directive.instr
   (Instr.regular (Width.W64) (Width.W32) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.mov
       (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.sub
       (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L16")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.imm (ConstExpr.int64 4)))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L7")),
 Kraken.Directive.label "L16",
 Kraken.Directive.instr
   (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W64)
     (Operation.cmp
       (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L14")),
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret)),
 Kraken.Directive.label "L7",
 Kraken.Directive.instr
   (Instr.regular
     (Width.W64)
     (Width.W32)
     (Operation.xor
       (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
       (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
 Kraken.Directive.label "L8",
 Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))]
