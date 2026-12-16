import Track4.Sparse.All

/-! `refine_sg` (nausparse.c): piece 60 of the sparse ELF, `0x40aa40 .. 0x40c1f0`,
as a literal program. Comments give each directive's index and address. Generated from
`Track4.Sparse.chunk060_expected` of the sparse ELF before the NT A2 slice (spRefA), with a trap
(`Track4.Dense.trap 6`) at directive 509, the `jg` the slice retargets to `L40dd80`, and (sparse iteration 7, TPMC) at the 11 pick jccs retargeted into
F: 344 (`jle` to `t3s_tp963`), 353, 361, ..., 417 (9x `jge` to `t3s_tp887`) and 442 (`jle` to
`t3s_tp950`). Since sparse iteration 9, directive 212's `call` (piece 60's 211) has the rel32 of piece
60, 17114 (`t3s_distvals` at `0x40f080`; it was -1334, gcc's `distvals`); since sparse iteration 9's
filler CS, directive 136's `call` has piece 60's rel32 17708 (`t3s_cs` at `0x40f1c0`; it was -21332,
`nextelement`). The literal
is a *shadow* of today's piece 60 (`Addr.lean`: `sg_walk`, `sg_labels`), and its segment proofs
move to the whole program by `eventually_chunk_shadow` (`Base.lean`). -/

namespace Track4.Sp.Fn.RefineSg

open Track4.Sparse

set_option maxRecDepth 100000 in
/-- `refine_sg`, decoded from the sparse ELF (chunk 60). -/
def refineSgProg : Program := [
  -- 0 0x40aa40
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64)))))),
  -- 1 0x40aa42
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 2 0x40aa45
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 3 0x40aa48
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  -- 4 0x40aa4a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 5 0x40aa4d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  -- 6 0x40aa4f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  -- 7 0x40aa51
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 8 0x40aa54
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 9 0x40aa55
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 10 0x40aa56
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 136)))),
  -- 11 0x40aa5d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 12 0x40aa61
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 }))),
  -- 13 0x40aa69
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))))),
  -- 14 0x40aa6e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 80 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 15 0x40aa73
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 16 0x40aa77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 208 })))),
  -- 17 0x40aa7e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 88 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 18 0x40aa83
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 32 })))),
  -- 19 0x40aa87
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 104 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 20 0x40aa8c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170333 })))),
  -- 21 0x40aa93
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 22 0x40aa96
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L40aacf")),
  -- 23 0x40aa98
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 24 0x40aa9b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40bd5c")),
  -- 25 0x40aaa1
  Kraken.Directive.label "L40aaa1",
  -- 26 0x40aaa1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := none, idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 27 0x40aaa9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 28 0x40aaae
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170299 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 29 0x40aab5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35402))))),
  -- 30 0x40aaba
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 31 0x40aabf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 32 0x40aac2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170287 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 33 0x40aac9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40c1c5")),
  -- 34 0x40aacf
  Kraken.Directive.label "L40aacf",
  -- 35 0x40aacf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170250 })))),
  -- 36 0x40aad6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 37 0x40aad9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L40ab12")),
  -- 38 0x40aadb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 39 0x40aade
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40bd77")),
  -- 40 0x40aae4
  Kraken.Directive.label "L40aae4",
  -- 41 0x40aae4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := none, idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 42 0x40aaec
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 43 0x40aaf1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170216 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 44 0x40aaf8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35469))))),
  -- 45 0x40aafd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 46 0x40ab02
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 47 0x40ab05
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170204 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 48 0x40ab0c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40c1c5")),
  -- 49 0x40ab12
  Kraken.Directive.label "L40ab12",
  -- 50 0x40ab12
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170167 })))),
  -- 51 0x40ab19
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 52 0x40ab1c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L40ab55")),
  -- 53 0x40ab1e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 54 0x40ab21
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40bd92")),
  -- 55 0x40ab27
  Kraken.Directive.label "L40ab27",
  -- 56 0x40ab27
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := none, idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 57 0x40ab2f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 58 0x40ab34
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170133 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 59 0x40ab3b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35536))))),
  -- 60 0x40ab40
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 61 0x40ab45
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 62 0x40ab48
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170121 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 63 0x40ab4f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40c1c5")),
  -- 64 0x40ab55
  Kraken.Directive.label "L40ab55",
  -- 65 0x40ab55
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170084 })))),
  -- 66 0x40ab5c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 67 0x40ab5f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L40ab98")),
  -- 68 0x40ab61
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 69 0x40ab64
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40af08")),
  -- 70 0x40ab6a
  Kraken.Directive.label "L40ab6a",
  -- 71 0x40ab6a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := none, idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 72 0x40ab72
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 73 0x40ab77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170050 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 74 0x40ab7e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35603))))),
  -- 75 0x40ab83
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 76 0x40ab88
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 77 0x40ab8b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170038 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 78 0x40ab92
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40c1c5")),
  -- 79 0x40ab98
  Kraken.Directive.label "L40ab98",
  -- 80 0x40ab98
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170097 })))),
  -- 81 0x40ab9f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170098 })))),
  -- 82 0x40aba6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 83 0x40aba9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L40abed")),
  -- 84 0x40abab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 85 0x40abae
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40bdad")),
  -- 86 0x40abb4
  Kraken.Directive.label "L40abb4",
  -- 87 0x40abb4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rbp, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 88 0x40abb9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 89 0x40abbe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170059 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 90 0x40abc5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35674))))),
  -- 91 0x40abca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 92 0x40abcf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 93 0x40abd2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 170047 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 94 0x40abd9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bf42")),
  -- 95 0x40abdf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.imm (ConstExpr.int64 32000)))),
  -- 96 0x40abe5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 38037 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W16)))))),
  -- 97 0x40abed
  Kraken.Directive.label "L40abed",
  -- 98 0x40abed
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169996 })))),
  -- 99 0x40abf4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169997 })))),
  -- 100 0x40abfb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 101 0x40abfe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L40ac42")),
  -- 102 0x40ac00
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 103 0x40ac03
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40bdc1")),
  -- 104 0x40ac09
  Kraken.Directive.label "L40ac09",
  -- 105 0x40ac09
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rbp, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 106 0x40ac0e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 107 0x40ac13
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169958 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 108 0x40ac1a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35759))))),
  -- 109 0x40ac1f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169954 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 110 0x40ac26
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 111 0x40ac29
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bf42")),
  -- 112 0x40ac2f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.imm (ConstExpr.int64 32000)))),
  -- 113 0x40ac35
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 37955 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W16)))))),
  -- 114 0x40ac3d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 115 0x40ac42
  Kraken.Directive.label "L40ac42",
  -- 116 0x40ac42
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 117 0x40ac47
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 118 0x40ac49
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  -- 119 0x40ac4e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967295)))),
  -- 120 0x40ac53
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 121 0x40ac58
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 122 0x40ac60
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 123 0x40ac63
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 124 0x40ac66
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 125 0x40ac6a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 126 0x40ac6f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ac87") (ConstExpr.after_current_instruction))))),
  -- 127 0x40ac71
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 7)),
  -- 128 0x40ac78
  Kraken.Directive.label "L40ac78",
  -- 129 0x40ac78
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169833 })))),
  -- 130 0x40ac7f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.r12, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 131 0x40ac83
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 132 0x40ac87
  Kraken.Directive.label "L40ac87",
  -- 133 0x40ac87
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 134 0x40ac89
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  -- 135 0x40ac8c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 136 0x40ac8f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 17708)))),
  -- 137 0x40ac94
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 138 0x40ac96
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 139 0x40ac98
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ns) "L40ac78")),
  -- 140 0x40ac9a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 141 0x40ac9f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 142 0x40aca4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 143 0x40aca9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 144 0x40acab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bcef")),
  -- 145 0x40acb1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169792 })))),
  -- 146 0x40acb8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 147 0x40acc0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 148 0x40acc2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 149 0x40acc9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 150 0x40accc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40acda")),
  -- 151 0x40acce
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ad0b") (ConstExpr.after_current_instruction))))),
  -- 152 0x40acd0
  Kraken.Directive.label "L40acd0",
  -- 153 0x40acd0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 154 0x40acd3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 155 0x40acd6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 156 0x40acd8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40ad0b")),
  -- 157 0x40acda
  Kraken.Directive.label "L40acda",
  -- 158 0x40acda
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 159 0x40acdd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 160 0x40ace1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32)))))),
  -- 161 0x40ace5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40acd0")),
  -- 162 0x40ace7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 163 0x40acea
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 164 0x40acec
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4)),
  -- 165 0x40acf0
  Kraken.Directive.label "L40acf0",
  -- 166 0x40acf0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }))),
  -- 167 0x40acf5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 168 0x40acf8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 169 0x40acfa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 170 0x40acfe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-8) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32)))))),
  -- 171 0x40ad03
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40acf0")),
  -- 172 0x40ad05
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 173 0x40ad07
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 174 0x40ad09
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.l) "L40acda")),
  -- 175 0x40ad0b
  Kraken.Directive.label "L40ad0b",
  -- 176 0x40ad0b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 177 0x40ad10
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 178 0x40ad12
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.imm (ConstExpr.int64 2)))),
  -- 179 0x40ad16
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40af53")),
  -- 180 0x40ad1c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 181 0x40ad21
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40af53")),
  -- 182 0x40ad27
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169658 })))),
  -- 183 0x40ad2e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 184 0x40ad31
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 185 0x40ad36
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 186 0x40ad39
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32)))))),
  -- 187 0x40ad3d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bd43")),
  -- 188 0x40ad43
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 189 0x40ad4a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 190 0x40ad52
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 191 0x40ad54
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rcx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 7 })),
  -- 192 0x40ad57
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmovcc (CondCode.ns) (Reg.low (Reg64.rcx) (Width.W32)) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))),
  -- 193 0x40ad5a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 3)))),
  -- 194 0x40ad5d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 195 0x40ad5f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.l) "L40af53")),
  -- 196 0x40ad65
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 197 0x40ad67
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 198 0x40ad6a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 199 0x40ad6c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 200 0x40ad74
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 201 0x40ad77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 202 0x40ad7b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  -- 203 0x40ad7e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 204 0x40ad83
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 205 0x40ad8b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 206 0x40ad8d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169540 })))),
  -- 207 0x40ad94
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 208 0x40ad97
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.not (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))),
  -- 209 0x40ad9a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 210 0x40ad9e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  -- 211 0x40ada1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 17114)))),
  -- 212 0x40ada6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 213 0x40adae
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 214 0x40adb3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 215 0x40adbb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 216 0x40adbe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40c1cf")),
  -- 217 0x40adc4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  -- 218 0x40adc7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32)))))),
  -- 219 0x40adca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 220 0x40adcd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  -- 221 0x40add2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 222 0x40adda
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 223 0x40addd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40adf0") (ConstExpr.after_current_instruction))))),
  -- 224 0x40addf
  Kraken.Directive.label "L40addf",
  -- 225 0x40addf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 226 0x40ade2
  Kraken.Directive.label "L40ade2",
  -- 227 0x40ade2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 228 0x40adea
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40af23")),
  -- 229 0x40adf0
  Kraken.Directive.label "L40adf0",
  -- 230 0x40adf0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 231 0x40adf5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))))),
  -- 232 0x40adf8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r13)), idx := none, disp := ConstExpr.int64 1 })),
  -- 233 0x40adfc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 234 0x40ae00
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := none, idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 235 0x40ae08
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 236 0x40ae0c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 237 0x40ae0f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40addf")),
  -- 238 0x40ae11
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 239 0x40ae16
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r11) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 240 0x40ae1a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 241 0x40ae1e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 242 0x40ae22
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 243 0x40ae29
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 244 0x40ae2c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 245 0x40ae32
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 246 0x40ae37
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 247 0x40ae3a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 248 0x40ae3d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ae4f") (ConstExpr.after_current_instruction))))),
  -- 249 0x40ae3f
  Kraken.Directive.label "L40ae3f",
  -- 250 0x40ae3f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 251 0x40ae43
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 252 0x40ae46
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })))),
  -- 253 0x40ae4a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 254 0x40ae4d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40addf")),
  -- 255 0x40ae4f
  Kraken.Directive.label "L40ae4f",
  -- 256 0x40ae4f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 257 0x40ae53
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 258 0x40ae56
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40ae3f")),
  -- 259 0x40ae58
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 260 0x40ae5b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40addf")),
  -- 261 0x40ae5d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }))),
  -- 262 0x40ae62
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))),
  -- 263 0x40ae65
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 264 0x40ae6a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 265 0x40ae6c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 2000000002)))),
  -- 266 0x40ae72
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 267 0x40ae75
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 268 0x40ae7a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40aecc") (ConstExpr.after_current_instruction))))),
  -- 269 0x40ae7c
  Kraken.Directive.label "L40ae7c",
  -- 270 0x40ae7c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 271 0x40ae7f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40be10")),
  -- 272 0x40ae85
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 273 0x40ae88
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40bdee")),
  -- 274 0x40ae8e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 275 0x40ae92
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbp)), idx := none, disp := ConstExpr.int64 1 })),
  -- 276 0x40ae95
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 277 0x40ae99
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 278 0x40ae9c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 279 0x40aea0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 280 0x40aea3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 281 0x40aea6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 282 0x40aeab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 283 0x40aeae
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 284 0x40aeb1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 285 0x40aeb4
  Kraken.Directive.label "L40aeb4",
  -- 286 0x40aeb4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 287 0x40aeb9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 288 0x40aebd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 289 0x40aec1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 290 0x40aec6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40be29")),
  -- 291 0x40aecc
  Kraken.Directive.label "L40aecc",
  -- 292 0x40aecc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 293 0x40aed0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 294 0x40aed4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 295 0x40aed7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64)))))),
  -- 296 0x40aeda
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.r10, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 297 0x40aede
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 298 0x40aee1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40ae7c")),
  -- 299 0x40aee3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))),
  -- 300 0x40aee6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 301 0x40aeea
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 302 0x40aeed
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 303 0x40aef0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.r10, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 304 0x40aef4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 305 0x40aef7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 306 0x40aefb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 307 0x40aefe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 308 0x40af01
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 309 0x40af03
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))),
  -- 310 0x40af06
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40aeb4") (ConstExpr.after_current_instruction))))),
  -- 311 0x40af08
  Kraken.Directive.label "L40af08",
  -- 312 0x40af08
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169145 })))),
  -- 313 0x40af0f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 314 0x40af14
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-37033))))),
  -- 315 0x40af19
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 316 0x40af1e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ab6a") (ConstExpr.after_current_instruction))))),
  -- 317 0x40af23
  Kraken.Directive.label "L40af23",
  -- 318 0x40af23
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 319 0x40af28
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 })))),
  -- 320 0x40af2d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  -- 321 0x40af30
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 322 0x40af33
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 323 0x40af38
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 324 0x40af3e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 325 0x40af43
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 326 0x40af48
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 327 0x40af4a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 328 0x40af4d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b518")),
  -- 329 0x40af53
  Kraken.Directive.label "L40af53",
  -- 330 0x40af53
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32)))))),
  -- 331 0x40af56
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  -- 332 0x40af59
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 333 0x40af5c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 334 0x40af5f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 1)),
  -- 335 0x40af60
  Kraken.Directive.label "L40af60",
  -- 336 0x40af60
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 337 0x40af67
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40bd2d")),
  -- 338 0x40af6d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 169076 })))),
  -- 339 0x40af74
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 340 0x40af77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 341 0x40af7c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 342 0x40af7f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 343 0x40af87
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 344 0x40af8b (trap: the ELF's `jle L40de80 (t3s_tp963)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 345 0x40af91
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 })))),
  -- 346 0x40af95
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 347 0x40af98
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 348 0x40af9e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 4 }))),
  -- 349 0x40afa2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 4 })),
  -- 350 0x40afa6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 351 0x40afa9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 352 0x40afb1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 353 0x40afb5 (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 354 0x40afbb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 2)))),
  -- 355 0x40afbe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 356 0x40afc4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 8 }))),
  -- 357 0x40afc8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 8 })),
  -- 358 0x40afcc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 359 0x40afcf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 360 0x40afd7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 361 0x40afdb (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 362 0x40afe1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3)))),
  -- 363 0x40afe4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 364 0x40afea
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 12 }))),
  -- 365 0x40afee
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 12 })),
  -- 366 0x40aff2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 367 0x40aff5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 368 0x40affd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 369 0x40b001 (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 370 0x40b007
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 4)))),
  -- 371 0x40b00a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 372 0x40b010
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 16 }))),
  -- 373 0x40b014
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 16 })),
  -- 374 0x40b018
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 375 0x40b01b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 376 0x40b023
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 377 0x40b027 (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 378 0x40b02d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 5)))),
  -- 379 0x40b030
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 380 0x40b036
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 20 }))),
  -- 381 0x40b03a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 20 })),
  -- 382 0x40b03e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 383 0x40b041
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 384 0x40b049
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 385 0x40b04d (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 386 0x40b053
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 6)))),
  -- 387 0x40b056
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 388 0x40b05c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 24 }))),
  -- 389 0x40b060
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 24 })),
  -- 390 0x40b064
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 391 0x40b067
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 392 0x40b06f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 393 0x40b073 (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 394 0x40b079
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 7)))),
  -- 395 0x40b07c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 396 0x40b07e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 28 }))),
  -- 397 0x40b082
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 28 })),
  -- 398 0x40b086
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 399 0x40b089
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 400 0x40b091
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 401 0x40b095 (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 402 0x40b09b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 8)))),
  -- 403 0x40b09e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 404 0x40b0a0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 32 }))),
  -- 405 0x40b0a4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 32 })),
  -- 406 0x40b0a8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 407 0x40b0ab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 408 0x40b0b3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 409 0x40b0b7 (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 410 0x40b0bd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 9)))),
  -- 411 0x40b0c0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b0df")),
  -- 412 0x40b0c2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 413 0x40b0c6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 36 })),
  -- 414 0x40b0ca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 415 0x40b0cd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 416 0x40b0d5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 417 0x40b0d9 (trap: the ELF's `jge L40de83 (t3s_tp887)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 418 0x40b0df
  Kraken.Directive.label "L40b0df",
  -- 419 0x40b0df
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 420 0x40b0e4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 421 0x40b0e9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 422 0x40b0ee
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 423 0x40b0f2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 424 0x40b0fa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 425 0x40b0fd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 426 0x40b0ff
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 427 0x40b103
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := none, idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 428 0x40b10b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 429 0x40b10e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 430 0x40b111
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 431 0x40b119
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))),
  -- 432 0x40b11c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.not (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
  -- 433 0x40b11f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 434 0x40b123
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 435 0x40b128
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 436 0x40b12e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 437 0x40b131
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 438 0x40b136
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 439 0x40b13b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (@Operation.movzx (Width.W32) (Width.W16) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 36672 }))),
  -- 440 0x40b142
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.r9) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 1 })),
  -- 441 0x40b146
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 442 0x40b149 (trap: the ELF's `jle L40deda (t3s_tp950)`, 6 bytes; stepped in the whole program)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 443 0x40b14f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 36651 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 444 0x40b157
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W16))) (Operand.imm (ConstExpr.int64 31999)))),
  -- 445 0x40b15b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bcb0")),
  -- 446 0x40b161
  Kraken.Directive.label "L40b161",
  -- 447 0x40b161
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 168544 })))),
  -- 448 0x40b168
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 449 0x40b16d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 450 0x40b170
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 168577 })))),
  -- 451 0x40b177
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 168602 })))),
  -- 452 0x40b17e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 453 0x40b183
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 168526 })))),
  -- 454 0x40b18a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 455 0x40b192
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6)),
  -- 456 0x40b198
  Kraken.Directive.label "L40b198",
  -- 457 0x40b198
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 458 0x40b19d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 80 })))),
  -- 459 0x40b1a2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 460 0x40b1a6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 })))),
  -- 461 0x40b1aa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 88 })))),
  -- 462 0x40b1af
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 463 0x40b1b3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 464 0x40b1b6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b245")),
  -- 465 0x40b1bc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 104 })))),
  -- 466 0x40b1c1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 467 0x40b1c4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 468 0x40b1c9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 469 0x40b1cd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 470 0x40b1d1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b1e5") (ConstExpr.after_current_instruction))))),
  -- 471 0x40b1d3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 5)),
  -- 472 0x40b1d8
  Kraken.Directive.label "L40b1d8",
  -- 473 0x40b1d8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 474 0x40b1dc
  Kraken.Directive.label "L40b1dc",
  -- 475 0x40b1dc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 476 0x40b1e0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 477 0x40b1e3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b240")),
  -- 478 0x40b1e5
  Kraken.Directive.label "L40b1e5",
  -- 479 0x40b1e5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 480 0x40b1e8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 481 0x40b1ec
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 482 0x40b1f4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 483 0x40b1f7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b1dc")),
  -- 484 0x40b1f9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))),
  -- 485 0x40b1fc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rax, scale := Width.W16 }, disp := ConstExpr.int64 0 })),
  -- 486 0x40b200
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 487 0x40b204
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b1d8")),
  -- 488 0x40b206
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 489 0x40b20b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 490 0x40b20f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 2)))),
  -- 491 0x40b213
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rdi) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 1 })),
  -- 492 0x40b217
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 493 0x40b21b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 494 0x40b220
  Kraken.Directive.label "L40b220",
  -- 495 0x40b220
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 496 0x40b224
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 497 0x40b228
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 498 0x40b22f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 499 0x40b234
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b220")),
  -- 500 0x40b236
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 501 0x40b23b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))))),
  -- 502 0x40b23e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b1d8") (ConstExpr.after_current_instruction))))),
  -- 503 0x40b240
  Kraken.Directive.label "L40b240",
  -- 504 0x40b240
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 505 0x40b245
  Kraken.Directive.label "L40b245",
  -- 506 0x40b245
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.imm (ConstExpr.int64 4)))),
  -- 507 0x40b24b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 508 0x40b250
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 509 0x40b255 (trap: the ELF's `jg L40dd80`, 6 bytes; stepped in the whole program, `NtCntW`)
  Kraken.Directive.word 6 (ConstExpr.int64 0),
  -- 510 0x40b25b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 511 0x40b260
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 116 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 512 0x40b265
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 513 0x40b26b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))))),
  -- 514 0x40b26e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 515 0x40b273
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 516 0x40b278
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 517 0x40b27c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bbea")),
  -- 518 0x40b282
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b4fa")),
  -- 519 0x40b288
  Kraken.Directive.label "L40b288",
  -- 520 0x40b288
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 521 0x40b291
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  -- 522 0x40b296
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 523 0x40b299
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  -- 524 0x40b29c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4)),
  -- 525 0x40b2a0
  Kraken.Directive.label "L40b2a0",
  -- 526 0x40b2a0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 527 0x40b2a5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 528 0x40b2aa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 529 0x40b2af
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 530 0x40b2b3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 531 0x40b2b8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 532 0x40b2bf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := none, idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 533 0x40b2c7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 534 0x40b2ca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 112 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 535 0x40b2ce
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 536 0x40b2d2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 537 0x40b2d8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 538 0x40b2dc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 539 0x40b2df
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 540 0x40b2e4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rsi) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 541 0x40b2e7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 542 0x40b2eb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 543 0x40b2ee
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 544 0x40b2f2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40b4d8")),
  -- 545 0x40b2f8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 546 0x40b2fc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 547 0x40b2fe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b30e") (ConstExpr.after_current_instruction))))),
  -- 548 0x40b300
  Kraken.Directive.label "L40b300",
  -- 549 0x40b300
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 550 0x40b304
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 551 0x40b308
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b4d8")),
  -- 552 0x40b30e
  Kraken.Directive.label "L40b30e",
  -- 553 0x40b30e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 554 0x40b312
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 555 0x40b314
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rdx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 556 0x40b317
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 557 0x40b31a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b300")),
  -- 558 0x40b31c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }))),
  -- 559 0x40b321
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))),
  -- 560 0x40b324
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 120 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 561 0x40b329
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 562 0x40b32c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64)))))),
  -- 563 0x40b331
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 564 0x40b336
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 2000000002)))),
  -- 565 0x40b33c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 566 0x40b33f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 567 0x40b344
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b39b") (ConstExpr.after_current_instruction))))),
  -- 568 0x40b346
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 10)),
  -- 569 0x40b350
  Kraken.Directive.label "L40b350",
  -- 570 0x40b350
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 571 0x40b353
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b570")),
  -- 572 0x40b359
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 573 0x40b35b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b590")),
  -- 574 0x40b361
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r8) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 575 0x40b365
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 576 0x40b36a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbp) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r14)), idx := none, disp := ConstExpr.int64 1 })),
  -- 577 0x40b36e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 578 0x40b373
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 579 0x40b376
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 580 0x40b37a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 581 0x40b37d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 582 0x40b380
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 })))),
  -- 583 0x40b385
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 584 0x40b388
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 585 0x40b38a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 586 0x40b38d
  Kraken.Directive.label "L40b38d",
  -- 587 0x40b38d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 588 0x40b391
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 589 0x40b394
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 590 0x40b399
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b3e1")),
  -- 591 0x40b39b
  Kraken.Directive.label "L40b39b",
  -- 592 0x40b39b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 593 0x40b39f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 594 0x40b3a1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 595 0x40b3a4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 596 0x40b3a7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 597 0x40b3aa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 598 0x40b3ac
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b350")),
  -- 599 0x40b3ae
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))),
  -- 600 0x40b3b1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r8) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 601 0x40b3b5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 602 0x40b3b9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 603 0x40b3bc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 604 0x40b3c0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 605 0x40b3c3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 606 0x40b3c6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 607 0x40b3ca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 608 0x40b3cd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 609 0x40b3d1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 610 0x40b3d4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 611 0x40b3d7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))))),
  -- 612 0x40b3da
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 613 0x40b3df
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b39b")),
  -- 614 0x40b3e1
  Kraken.Directive.label "L40b3e1",
  -- 615 0x40b3e1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 616 0x40b3e6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 120 })))),
  -- 617 0x40b3eb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 618 0x40b3f0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 619 0x40b3f6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 620 0x40b3f9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 621 0x40b3fe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 622 0x40b404
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))))),
  -- 623 0x40b407
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 624 0x40b40c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 625 0x40b411
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 626 0x40b414
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b4d8")),
  -- 627 0x40b41a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 628 0x40b41f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b42f")),
  -- 629 0x40b421
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 630 0x40b424
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 631 0x40b42b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 632 0x40b42f
  Kraken.Directive.label "L40b42f",
  -- 633 0x40b42f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r14)), idx := none, disp := ConstExpr.int64 1 })),
  -- 634 0x40b433
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := none, idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 635 0x40b43b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 636 0x40b43d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b97a")),
  -- 637 0x40b443
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 638 0x40b447
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 639 0x40b44e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 640 0x40b452
  Kraken.Directive.label "L40b452",
  -- 641 0x40b452
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 642 0x40b457
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 643 0x40b45c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 644 0x40b45f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 645 0x40b462
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 646 0x40b467
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rcx, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 647 0x40b46c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 648 0x40b471
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 649 0x40b474
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 650 0x40b478
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 112 })))),
  -- 651 0x40b47c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.r8) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 652 0x40b480
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 653 0x40b483
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 654 0x40b485
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b9ad")),
  -- 655 0x40b48b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 656 0x40b48e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 657 0x40b491
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.l) "L40b5b3")),
  -- 658 0x40b497
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 659 0x40b499
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 660 0x40b4a1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 661 0x40b4a4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 662 0x40b4a7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 })),
  -- 663 0x40b4ab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 664 0x40b4ad
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 665 0x40b4b0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 666 0x40b4b3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rsi, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 667 0x40b4bb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 668 0x40b4be
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b5b3")),
  -- 669 0x40b4c4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 670 0x40b4c7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 671 0x40b4cc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 672 0x40b4cf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 673 0x40b4d1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 7)),
  -- 674 0x40b4d8
  Kraken.Directive.label "L40b4d8",
  -- 675 0x40b4d8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 676 0x40b4de
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 677 0x40b4e3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 116 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 678 0x40b4e7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b2a0")),
  -- 679 0x40b4ed
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 680 0x40b4f0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 681 0x40b4f5
  Kraken.Directive.label "L40b4f5",
  -- 682 0x40b4f5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 683 0x40b4fa
  Kraken.Directive.label "L40b4fa",
  -- 684 0x40b4fa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 685 0x40b500
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 686 0x40b505
  Kraken.Directive.label "L40b505",
  -- 687 0x40b505
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 688 0x40b50a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 })))),
  -- 689 0x40b50e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 690 0x40b510
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 691 0x40b512
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40af60")),
  -- 692 0x40b518
  Kraken.Directive.label "L40b518",
  -- 693 0x40b518
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 (-9223090553287868407))))),
  -- 694 0x40b522
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 695 0x40b527
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 696 0x40b52b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 697 0x40b531
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 698 0x40b534
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul1 (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))),
  -- 699 0x40b537
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := some { reg := Reg64.rcx, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 700 0x40b53b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 14)))),
  -- 701 0x40b53f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 702 0x40b542
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 15)))),
  -- 703 0x40b546
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 704 0x40b549
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 705 0x40b54b
  Kraken.Directive.label "L40b54b",
  -- 706 0x40b54b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 200 })))),
  -- 707 0x40b553
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 708 0x40b555
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 136)))),
  -- 709 0x40b55c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))),
  -- 710 0x40b55d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))),
  -- 711 0x40b55e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))),
  -- 712 0x40b560
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))),
  -- 713 0x40b562
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))),
  -- 714 0x40b564
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))))),
  -- 715 0x40b566
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret)),
  -- 716 0x40b567
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 9)),
  -- 717 0x40b570
  Kraken.Directive.label "L40b570",
  -- 718 0x40b570
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))),
  -- 719 0x40b573
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 720 0x40b576
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 721 0x40b57a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 722 0x40b57d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 723 0x40b581
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 724 0x40b583
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b38d") (ConstExpr.after_current_instruction))))),
  -- 725 0x40b588
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 8)),
  -- 726 0x40b590
  Kraken.Directive.label "L40b590",
  -- 727 0x40b590
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 728 0x40b593
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b38d")),
  -- 729 0x40b599
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r9) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 730 0x40b59d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 731 0x40b5a0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 732 0x40b5a4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbp) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r14)), idx := none, disp := ConstExpr.int64 1 })),
  -- 733 0x40b5a8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 734 0x40b5ab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 735 0x40b5ae
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b38d") (ConstExpr.after_current_instruction))))),
  -- 736 0x40b5b3
  Kraken.Directive.label "L40b5b3",
  -- 737 0x40b5b3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 738 0x40b5b6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 739 0x40b5be
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 740 0x40b5c1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 741 0x40b5c6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 742 0x40b5c9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 743 0x40b5cc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 744 0x40b5cf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 745 0x40b5d7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 746 0x40b5db
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 747 0x40b5de
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b4d8") (ConstExpr.after_current_instruction))))),
  -- 748 0x40b5e3
  Kraken.Directive.label "L40b5e3",
  -- 749 0x40b5e3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 750 0x40b5e6
  Kraken.Directive.label "L40b5e6",
  -- 751 0x40b5e6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 752 0x40b5eb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 753 0x40b5f0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 754 0x40b5f5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 755 0x40b5f8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 756 0x40b600
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 757 0x40b602
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 758 0x40b604
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 759 0x40b607
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 760 0x40b60f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 761 0x40b612
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))),
  -- 762 0x40b615
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.not (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))),
  -- 763 0x40b618
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 764 0x40b61c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 765 0x40b621
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 766 0x40b628
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 767 0x40b62b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 768 0x40b630
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 769 0x40b635
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (@Operation.movzx (Width.W32) (Width.W16) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 35398 }))),
  -- 770 0x40b63c
  Kraken.Directive.label "L40b63c",
  -- 771 0x40b63c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 1 })),
  -- 772 0x40b63f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 35388 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W16)))))),
  -- 773 0x40b646
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W16))) (Operand.imm (ConstExpr.int64 31999)))),
  -- 774 0x40b64a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bc72")),
  -- 775 0x40b650
  Kraken.Directive.label "L40b650",
  -- 776 0x40b650
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (@Operation.movzx (Width.W32) (Width.W16) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 35369 }))),
  -- 777 0x40b657
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.r13) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 1 })),
  -- 778 0x40b65b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 35357 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W16)))))),
  -- 779 0x40b663
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W16))) (Operand.imm (ConstExpr.int64 31999)))),
  -- 780 0x40b667
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bc33")),
  -- 781 0x40b66d
  Kraken.Directive.label "L40b66d",
  -- 782 0x40b66d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rbp, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 783 0x40b671
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 80 })))),
  -- 784 0x40b676
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 88 })))),
  -- 785 0x40b67b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 })))),
  -- 786 0x40b67f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 787 0x40b683
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 788 0x40b688
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 789 0x40b68e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 790 0x40b693
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 791 0x40b696
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b505")),
  -- 792 0x40b69c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 167205 })))),
  -- 793 0x40b6a3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 104 })))),
  -- 794 0x40b6a8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 795 0x40b6ab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 167254 })))),
  -- 796 0x40b6b2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 167231 })))),
  -- 797 0x40b6b9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))),
  -- 798 0x40b6be
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 167251 })))),
  -- 799 0x40b6c5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 800 0x40b6c9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 801 0x40b6cd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 802 0x40b6d5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 803 0x40b6d7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 9)),
  -- 804 0x40b6e0
  Kraken.Directive.label "L40b6e0",
  -- 805 0x40b6e0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 806 0x40b6e3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rdx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W16)))))),
  -- 807 0x40b6e8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 808 0x40b6ec
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 809 0x40b6ef
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b70c")),
  -- 810 0x40b6f1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 811 0x40b6f4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r10, scale := Width.W16 }, disp := ConstExpr.int64 0 })),
  -- 812 0x40b6f8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W16)))))),
  -- 813 0x40b6fc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b70c")),
  -- 814 0x40b6fe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W16)))))),
  -- 815 0x40b702
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))),
  -- 816 0x40b705
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 817 0x40b708
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := some { reg := Reg64.r10, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 818 0x40b70c
  Kraken.Directive.label "L40b70c",
  -- 819 0x40b70c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 820 0x40b710
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 821 0x40b713
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b6e0")),
  -- 822 0x40b715
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 823 0x40b71a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 824 0x40b71e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 825 0x40b721
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 826 0x40b726
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 827 0x40b72b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 828 0x40b72e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bbcf")),
  -- 829 0x40b734
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b4f5")),
  -- 830 0x40b73a
  Kraken.Directive.label "L40b73a",
  -- 831 0x40b73a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 167079 })))),
  -- 832 0x40b741
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 167056 })))),
  -- 833 0x40b748
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 834 0x40b751
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 835 0x40b756
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 10)),
  -- 836 0x40b760
  Kraken.Directive.label "L40b760",
  -- 837 0x40b760
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 838 0x40b765
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 839 0x40b76a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 840 0x40b76d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 841 0x40b772
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rbx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 842 0x40b776
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 843 0x40b77d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 844 0x40b780
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 845 0x40b783
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 846 0x40b788
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 2)))),
  -- 847 0x40b78c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 848 0x40b792
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))),
  -- 849 0x40b795
  Kraken.Directive.label "L40b795",
  -- 850 0x40b795
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 851 0x40b799
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 852 0x40b79c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rdx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W16)))))),
  -- 853 0x40b7a1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b7c6")),
  -- 854 0x40b7a3
  Kraken.Directive.label "L40b7a3",
  -- 855 0x40b7a3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 856 0x40b7a7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 857 0x40b7ab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rdx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 858 0x40b7ae
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 859 0x40b7b3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40b7e8")),
  -- 860 0x40b7b5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 861 0x40b7b8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 862 0x40b7bc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 863 0x40b7bf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rdx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W16)))))),
  -- 864 0x40b7c4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b7a3")),
  -- 865 0x40b7c6
  Kraken.Directive.label "L40b7c6",
  -- 866 0x40b7c6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))),
  -- 867 0x40b7c9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 868 0x40b7cd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.r10) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 1 })),
  -- 869 0x40b7d1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 870 0x40b7d5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 (-4) })))),
  -- 871 0x40b7da
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40b958")),
  -- 872 0x40b7e0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 873 0x40b7e3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b795") (ConstExpr.after_current_instruction))))),
  -- 874 0x40b7e5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3)),
  -- 875 0x40b7e8
  Kraken.Directive.label "L40b7e8",
  -- 876 0x40b7e8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 877 0x40b7ef
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r8, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 878 0x40b7f3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 879 0x40b7f8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 880 0x40b7fd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 (-1) })),
  -- 881 0x40b801
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 882 0x40b804
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b910")),
  -- 883 0x40b80a
  Kraken.Directive.label "L40b80a",
  -- 884 0x40b80a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 885 0x40b80d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 886 0x40b80f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := none, idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 887 0x40b817
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 888 0x40b81c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.r10, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 889 0x40b820
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 890 0x40b825
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 891 0x40b828
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 8)),
  -- 892 0x40b830
  Kraken.Directive.label "L40b830",
  -- 893 0x40b830
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 894 0x40b834
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 895 0x40b838
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 896 0x40b83c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 897 0x40b840
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 898 0x40b843
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967295)))),
  -- 899 0x40b846
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b830")),
  -- 900 0x40b848
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := some { reg := Reg64.r8, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 901 0x40b84c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rcx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 (-1) })),
  -- 902 0x40b84f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 903 0x40b851
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b910")),
  -- 904 0x40b857
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 905 0x40b859
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b910")),
  -- 906 0x40b85f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 907 0x40b864
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 908 0x40b867
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 909 0x40b86a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 910 0x40b86c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b882")),
  -- 911 0x40b86e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 912 0x40b873
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 913 0x40b87a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 914 0x40b87e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 915 0x40b882
  Kraken.Directive.label "L40b882",
  -- 916 0x40b882
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 917 0x40b884
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b899")),
  -- 918 0x40b886
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 919 0x40b88b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 920 0x40b892
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 921 0x40b895
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 922 0x40b899
  Kraken.Directive.label "L40b899",
  -- 923 0x40b899
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 924 0x40b89e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 })))),
  -- 925 0x40b8a3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 926 0x40b8a5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.r10, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 927 0x40b8aa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 928 0x40b8ac
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 929 0x40b8b2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 930 0x40b8b7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 931 0x40b8bc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 932 0x40b8c1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 933 0x40b8c6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 934 0x40b8c9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 935 0x40b8cd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 936 0x40b8d0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 937 0x40b8d4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 938 0x40b8d7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b930")),
  -- 939 0x40b8d9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 940 0x40b8db
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 941 0x40b8e3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 942 0x40b8e5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 943 0x40b8e8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 944 0x40b8eb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))),
  -- 945 0x40b8ee
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdi, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 946 0x40b8f6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 0 })),
  -- 947 0x40b8fa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 948 0x40b8fd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 949 0x40b900
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b930")),
  -- 950 0x40b902
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 951 0x40b905
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 952 0x40b908
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 953 0x40b90a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6)),
  -- 954 0x40b910
  Kraken.Directive.label "L40b910",
  -- 955 0x40b910
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 956 0x40b916
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 957 0x40b91b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 958 0x40b91f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b760")),
  -- 959 0x40b925
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b4f5") (ConstExpr.after_current_instruction))))),
  -- 960 0x40b92a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6)),
  -- 961 0x40b930
  Kraken.Directive.label "L40b930",
  -- 962 0x40b930
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 963 0x40b932
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 964 0x40b93a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 965 0x40b93c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 966 0x40b93f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 967 0x40b942
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))),
  -- 968 0x40b945
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rsi, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 969 0x40b94d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 970 0x40b951
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 971 0x40b953
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b910") (ConstExpr.after_current_instruction))))),
  -- 972 0x40b955
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3)),
  -- 973 0x40b958
  Kraken.Directive.label "L40b958",
  -- 974 0x40b958
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 975 0x40b95f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 976 0x40b961
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r10, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 977 0x40b965
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 978 0x40b96a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 979 0x40b96f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 980 0x40b972
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 981 0x40b975
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b80a") (ConstExpr.after_current_instruction))))),
  -- 982 0x40b97a
  Kraken.Directive.label "L40b97a",
  -- 983 0x40b97a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 984 0x40b97d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40b452")),
  -- 985 0x40b983
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rdx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbp)), idx := none, disp := ConstExpr.int64 (-1) })),
  -- 986 0x40b986
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 987 0x40b98a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 988 0x40b98d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))))),
  -- 989 0x40b990
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 4 })),
  -- 990 0x40b995
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3)),
  -- 991 0x40b998
  Kraken.Directive.label "L40b998",
  -- 992 0x40b998
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 993 0x40b99b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 994 0x40b99f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 995 0x40b9a3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 996 0x40b9a6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b998")),
  -- 997 0x40b9a8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b452") (ConstExpr.after_current_instruction))))),
  -- 998 0x40b9ad
  Kraken.Directive.label "L40b9ad",
  -- 999 0x40b9ad
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1000 0x40b9b2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))),
  -- 1001 0x40b9b5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1002 0x40b9b7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 120 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 1003 0x40b9bc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1004 0x40b9c0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 1005 0x40b9c5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1006 0x40b9cc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 1007 0x40b9d1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 1008 0x40b9d4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1009 0x40b9d9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 1010 0x40b9df
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1011 0x40b9e4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1012 0x40b9e6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 1013 0x40b9e9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-16638))))),
  -- 1014 0x40b9ee
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 1015 0x40b9f3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1016 0x40b9f6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 1017 0x40b9fe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1018 0x40ba01
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 1019 0x40ba06
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 })))),
  -- 1020 0x40ba0b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1021 0x40ba13
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 120 })))),
  -- 1022 0x40ba18
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1023 0x40ba1b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1024 0x40ba1e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1025 0x40ba21
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 1026 0x40ba23
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1027 0x40ba27
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1028 0x40ba29
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1029 0x40ba2c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1030 0x40ba2f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 1031 0x40ba32
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1032 0x40ba36
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bc06")),
  -- 1033 0x40ba3c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))))),
  -- 1034 0x40ba41
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967295)))),
  -- 1035 0x40ba47
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1036 0x40ba4a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40bde4")),
  -- 1037 0x40ba50
  Kraken.Directive.label "L40ba50",
  -- 1038 0x40ba50
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1039 0x40ba55
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))),
  -- 1040 0x40ba58
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 1041 0x40ba5d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  -- 1042 0x40ba62
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1043 0x40ba67
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 1044 0x40ba6f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 1)),
  -- 1045 0x40ba70
  Kraken.Directive.label "L40ba70",
  -- 1046 0x40ba70
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 1047 0x40ba75
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 1048 0x40ba79
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rcx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbp)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1049 0x40ba7c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))),
  -- 1050 0x40ba7f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r9) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 4 })),
  -- 1051 0x40ba84
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1052 0x40ba8b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 1053 0x40ba8e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1054 0x40ba90
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1055 0x40ba93
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1056 0x40ba95
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1057 0x40ba97
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1058 0x40ba9a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1059 0x40ba9d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 1060 0x40baa1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 1061 0x40baa3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rsi, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1062 0x40baab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 1063 0x40baaf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1064 0x40bab2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1065 0x40bab6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 1066 0x40babb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1067 0x40babe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 1068 0x40bac1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))),
  -- 1069 0x40bac4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := none, idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1070 0x40bacc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 1071 0x40bacf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 1072 0x40bad2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 1073 0x40bad9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1074 0x40badc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40baf8")),
  -- 1075 0x40bade
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40bbbf") (ConstExpr.after_current_instruction))))),
  -- 1076 0x40bae3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 5)),
  -- 1077 0x40bae8
  Kraken.Directive.label "L40bae8",
  -- 1078 0x40bae8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbp) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1079 0x40baeb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1080 0x40baef
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1081 0x40baf3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1082 0x40baf6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40bb04")),
  -- 1083 0x40baf8
  Kraken.Directive.label "L40baf8",
  -- 1084 0x40baf8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 4 }))),
  -- 1085 0x40bafd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1086 0x40baff
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1087 0x40bb02
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bae8")),
  -- 1088 0x40bb04
  Kraken.Directive.label "L40bb04",
  -- 1089 0x40bb04
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 1090 0x40bb07
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1091 0x40bb09
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1092 0x40bb0b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rsi) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1093 0x40bb0e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := none, idx := some { reg := Reg64.r9, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1094 0x40bb16
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bbbf")),
  -- 1095 0x40bb1c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.r9, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1096 0x40bb20
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 1097 0x40bb24
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40bb2f")),
  -- 1098 0x40bb26
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1099 0x40bb2b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1100 0x40bb2f
  Kraken.Directive.label "L40bb2f",
  -- 1101 0x40bb2f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1102 0x40bb33
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1103 0x40bb36
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40ba70")),
  -- 1104 0x40bb3c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 }))),
  -- 1105 0x40bb41
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 1106 0x40bb46
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))))),
  -- 1107 0x40bb4b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967295)))),
  -- 1108 0x40bb4f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40b4d8")),
  -- 1109 0x40bb55
  Kraken.Directive.label "L40bb55",
  -- 1110 0x40bb55
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 112 })))),
  -- 1111 0x40bb5a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 1112 0x40bb62
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 1113 0x40bb65
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1114 0x40bb68
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 1115 0x40bb6a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 })),
  -- 1116 0x40bb6e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 1117 0x40bb71
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1118 0x40bb74
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1119 0x40bb7c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1120 0x40bb7f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1121 0x40bb82
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40b4d8")),
  -- 1122 0x40bb88
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 1123 0x40bb8d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.r14, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1124 0x40bb91
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 192 })))),
  -- 1125 0x40bb99
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1126 0x40bb9b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 1127 0x40bb9d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1128 0x40bba0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1129 0x40bba8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1130 0x40bbab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 1131 0x40bbad
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.not (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))),
  -- 1132 0x40bbb0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1133 0x40bbb4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1134 0x40bbb7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 1135 0x40bbba
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b4d8") (ConstExpr.after_current_instruction))))),
  -- 1136 0x40bbbf
  Kraken.Directive.label "L40bbbf",
  -- 1137 0x40bbbf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 1138 0x40bbc6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rdx, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1139 0x40bbca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40bb2f") (ConstExpr.after_current_instruction))))),
  -- 1140 0x40bbcf
  Kraken.Directive.label "L40bbcf",
  -- 1141 0x40bbcf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 1142 0x40bbd4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 1143 0x40bbd6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1144 0x40bbdb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 7648)))),
  -- 1145 0x40bbe0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 1146 0x40bbe5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b73a") (ConstExpr.after_current_instruction))))),
  -- 1147 0x40bbea
  Kraken.Directive.label "L40bbea",
  -- 1148 0x40bbea
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 1149 0x40bbef
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 1150 0x40bbf2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1151 0x40bbf7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 7620)))),
  -- 1152 0x40bbfc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 1153 0x40bc01
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b288") (ConstExpr.after_current_instruction))))),
  -- 1154 0x40bc06
  Kraken.Directive.label "L40bc06",
  -- 1155 0x40bc06
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1156 0x40bc08
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1157 0x40bc0d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1158 0x40bc13
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 1159 0x40bc16
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 1160 0x40bc1b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1161 0x40bc20
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1162 0x40bc23
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40bdd5")),
  -- 1163 0x40bc29
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 })))),
  -- 1164 0x40bc2e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ba50") (ConstExpr.after_current_instruction))))),
  -- 1165 0x40bc33
  Kraken.Directive.label "L40bc33",
  -- 1166 0x40bc33
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165830 })))),
  -- 1167 0x40bc3a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1168 0x40bc3d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bc5b")),
  -- 1169 0x40bc3f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165826 })))),
  -- 1170 0x40bc46
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 1171 0x40bc4a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1172 0x40bc4c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1173 0x40bc51
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-41734))))),
  -- 1174 0x40bc56
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1175 0x40bc5b
  Kraken.Directive.label "L40bc5b",
  -- 1176 0x40bc5b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1177 0x40bc60
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1178 0x40bc66
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 33811 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W16)))))),
  -- 1179 0x40bc6d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b66d") (ConstExpr.after_current_instruction))))),
  -- 1180 0x40bc72
  Kraken.Directive.label "L40bc72",
  -- 1181 0x40bc72
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165783 })))),
  -- 1182 0x40bc79
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1183 0x40bc7c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bc9a")),
  -- 1184 0x40bc7e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165779 })))),
  -- 1185 0x40bc85
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 1186 0x40bc89
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1187 0x40bc8b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1188 0x40bc90
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-41797))))),
  -- 1189 0x40bc95
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1190 0x40bc9a
  Kraken.Directive.label "L40bc9a",
  -- 1191 0x40bc9a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1192 0x40bc9f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1193 0x40bca4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 33751 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W16)))))),
  -- 1194 0x40bcab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b650") (ConstExpr.after_current_instruction))))),
  -- 1195 0x40bcb0
  Kraken.Directive.label "L40bcb0",
  -- 1196 0x40bcb0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165721 })))),
  -- 1197 0x40bcb7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1198 0x40bcba
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bcd8")),
  -- 1199 0x40bcbc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165717 })))),
  -- 1200 0x40bcc3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 1201 0x40bcc7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1202 0x40bcc9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1203 0x40bcce
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-41859))))),
  -- 1204 0x40bcd3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1205 0x40bcd8
  Kraken.Directive.label "L40bcd8",
  -- 1206 0x40bcd8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1207 0x40bcdd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1208 0x40bce3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 33688 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W16)))))),
  -- 1209 0x40bcea
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b161") (ConstExpr.after_current_instruction))))),
  -- 1210 0x40bcef
  Kraken.Directive.label "L40bcef",
  -- 1211 0x40bcef
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1212 0x40bcf4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1213 0x40bcf9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 (-9223090553287868407))))),
  -- 1214 0x40bd03
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul1 (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))),
  -- 1215 0x40bd06
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 1216 0x40bd09
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1217 0x40bd0b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1218 0x40bd0e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 1219 0x40bd11
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 63)))),
  -- 1220 0x40bd15
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 14)))),
  -- 1221 0x40bd19
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1222 0x40bd1c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1223 0x40bd1f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 15)))),
  -- 1224 0x40bd23
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1225 0x40bd26
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 1226 0x40bd28
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b54b") (ConstExpr.after_current_instruction))))),
  -- 1227 0x40bd2d
  Kraken.Directive.label "L40bd2d",
  -- 1228 0x40bd2d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1229 0x40bd32
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1230 0x40bd39
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  -- 1231 0x40bd3e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b518") (ConstExpr.after_current_instruction))))),
  -- 1232 0x40bd43
  Kraken.Directive.label "L40bd43",
  -- 1233 0x40bd43
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32)))))),
  -- 1234 0x40bd46
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 1235 0x40bd4e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 1236 0x40bd51
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  -- 1237 0x40bd54
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1238 0x40bd57
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40af60") (ConstExpr.after_current_instruction))))),
  -- 1239 0x40bd5c
  Kraken.Directive.label "L40bd5c",
  -- 1240 0x40bd5c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165525 })))),
  -- 1241 0x40bd63
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 1242 0x40bd68
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-40701))))),
  -- 1243 0x40bd6d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1244 0x40bd72
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40aaa1") (ConstExpr.after_current_instruction))))),
  -- 1245 0x40bd77
  Kraken.Directive.label "L40bd77",
  -- 1246 0x40bd77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165482 })))),
  -- 1247 0x40bd7e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 1248 0x40bd83
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-40728))))),
  -- 1249 0x40bd88
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1250 0x40bd8d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40aae4") (ConstExpr.after_current_instruction))))),
  -- 1251 0x40bd92
  Kraken.Directive.label "L40bd92",
  -- 1252 0x40bd92
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165439 })))),
  -- 1253 0x40bd99
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 1254 0x40bd9e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-40755))))),
  -- 1255 0x40bda3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1256 0x40bda8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ab27") (ConstExpr.after_current_instruction))))),
  -- 1257 0x40bdad
  Kraken.Directive.label "L40bdad",
  -- 1258 0x40bdad
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 1259 0x40bdb2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-40775))))),
  -- 1260 0x40bdb7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1261 0x40bdbc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40abb4") (ConstExpr.after_current_instruction))))),
  -- 1262 0x40bdc1
  Kraken.Directive.label "L40bdc1",
  -- 1263 0x40bdc1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64)))))),
  -- 1264 0x40bdc6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-40795))))),
  -- 1265 0x40bdcb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1266 0x40bdd0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ac09") (ConstExpr.after_current_instruction))))),
  -- 1267 0x40bdd5
  Kraken.Directive.label "L40bdd5",
  -- 1268 0x40bdd5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 1269 0x40bdda
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 1270 0x40bddf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40bb55") (ConstExpr.after_current_instruction))))),
  -- 1271 0x40bde4
  Kraken.Directive.label "L40bde4",
  -- 1272 0x40bde4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 1273 0x40bde9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b4d8") (ConstExpr.after_current_instruction))))),
  -- 1274 0x40bdee
  Kraken.Directive.label "L40bdee",
  -- 1275 0x40bdee
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 1276 0x40bdf1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40aeb4")),
  -- 1277 0x40bdf7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r9) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1278 0x40bdfb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1279 0x40bdfe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1280 0x40be02
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbp)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1281 0x40be05
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 1282 0x40be08
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 1283 0x40be0b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40aeb4") (ConstExpr.after_current_instruction))))),
  -- 1284 0x40be10
  Kraken.Directive.label "L40be10",
  -- 1285 0x40be10
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))),
  -- 1286 0x40be13
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1287 0x40be16
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.r10, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1288 0x40be1a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1289 0x40be1d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1290 0x40be21
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 1291 0x40be24
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40aeb4") (ConstExpr.after_current_instruction))))),
  -- 1292 0x40be29
  Kraken.Directive.label "L40be29",
  -- 1293 0x40be29
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1294 0x40be2e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 1295 0x40be33
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1296 0x40be39
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))),
  -- 1297 0x40be3c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 1298 0x40be41
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1299 0x40be47
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1300 0x40be4a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 1301 0x40be4f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1302 0x40be54
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1303 0x40be57
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40bf12")),
  -- 1304 0x40be5d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 1305 0x40be61
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40be77")),
  -- 1306 0x40be63
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 1307 0x40be66
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165259 })))),
  -- 1308 0x40be6d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 1309 0x40be74
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32)))))),
  -- 1310 0x40be77
  Kraken.Directive.label "L40be77",
  -- 1311 0x40be77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbp)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1312 0x40be7a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := none, idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1313 0x40be82
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1314 0x40be84
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40c190")),
  -- 1315 0x40be8a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 1316 0x40be8e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 165219 })))),
  -- 1317 0x40be95
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 1318 0x40be9c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1319 0x40be9f
  Kraken.Directive.label "L40be9f",
  -- 1320 0x40be9f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 1321 0x40bea4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 1322 0x40bea9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1323 0x40beac
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1324 0x40beaf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 1325 0x40beb2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 1326 0x40beb7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 1327 0x40bebc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 1328 0x40bec1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1329 0x40bec5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1330 0x40bec8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1331 0x40becb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40bf50")),
  -- 1332 0x40bed1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1333 0x40bed3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1334 0x40bed5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1335 0x40bed8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.l) "L40bf1a")),
  -- 1336 0x40beda
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1337 0x40bedd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1338 0x40bee0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1339 0x40bee3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1340 0x40bee6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 1341 0x40bee9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdi, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1342 0x40bef1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 })),
  -- 1343 0x40bef5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1344 0x40bef8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1345 0x40befb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40bf1a")),
  -- 1346 0x40befd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1347 0x40bf00
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1348 0x40bf04
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1349 0x40bf07
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1350 0x40bf0a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1351 0x40bf0d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ade2") (ConstExpr.after_current_instruction))))),
  -- 1352 0x40bf12
  Kraken.Directive.label "L40bf12",
  -- 1353 0x40bf12
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1354 0x40bf15
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ade2") (ConstExpr.after_current_instruction))))),
  -- 1355 0x40bf1a
  Kraken.Directive.label "L40bf1a",
  -- 1356 0x40bf1a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1357 0x40bf1c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1358 0x40bf1e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1359 0x40bf22
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1360 0x40bf25
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1361 0x40bf28
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1362 0x40bf2b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 1363 0x40bf2e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rsi, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1364 0x40bf36
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 1365 0x40bf3a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1366 0x40bf3d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ade2") (ConstExpr.after_current_instruction))))),
  -- 1367 0x40bf42
  Kraken.Directive.label "L40bf42",
  -- 1368 0x40bf42
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 4264250)))),
  -- 1369 0x40bf47
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-23212))))),
  -- 1370 0x40bf4c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4)),
  -- 1371 0x40bf50
  Kraken.Directive.label "L40bf50",
  -- 1372 0x40bf50
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))),
  -- 1373 0x40bf53
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1374 0x40bf56
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 112 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 1375 0x40bf5b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1376 0x40bf5d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1377 0x40bf61
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 1378 0x40bf64
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1379 0x40bf68
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1380 0x40bf6d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64)))))),
  -- 1381 0x40bf72
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  -- 1382 0x40bf77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-18060))))),
  -- 1383 0x40bf7c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1384 0x40bf7e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 1385 0x40bf83
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1386 0x40bf85
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1387 0x40bf88
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  -- 1388 0x40bf8d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1389 0x40bf8f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1390 0x40bf91
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1391 0x40bf94
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 1392 0x40bf97
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1393 0x40bf9a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1394 0x40bf9d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 1395 0x40bfa2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 112 })))),
  -- 1396 0x40bfa7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1397 0x40bfab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rsi, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1398 0x40bfb3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 1399 0x40bfb7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1400 0x40bfba
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 72 })))),
  -- 1401 0x40bfbe
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40c178")),
  -- 1402 0x40bfc4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1403 0x40bfc9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.imm (ConstExpr.int64 4294967295)))),
  -- 1404 0x40bfd1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1405 0x40bfd5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40c160")),
  -- 1406 0x40bfdb
  Kraken.Directive.label "L40bfdb",
  -- 1407 0x40bfdb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 164886 })))),
  -- 1408 0x40bfe2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 })))),
  -- 1409 0x40bfe6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))),
  -- 1410 0x40bfe9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1411 0x40bfee
  Kraken.Directive.label "L40bfee",
  -- 1412 0x40bfee
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 1413 0x40bff3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))),
  -- 1414 0x40bff6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))))),
  -- 1415 0x40bff9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  -- 1416 0x40bffd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1417 0x40c002
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1418 0x40c008
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1419 0x40c00b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 1420 0x40c010
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1421 0x40c015
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 1422 0x40c01a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 1423 0x40c01d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1424 0x40c020
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1425 0x40c023
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1426 0x40c025
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1427 0x40c028
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1428 0x40c02c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 1429 0x40c031
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1430 0x40c034
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1431 0x40c038
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))),
  -- 1432 0x40c03b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.r9, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1433 0x40c043
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))),
  -- 1434 0x40c047
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r9) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 4 })),
  -- 1435 0x40c04c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))),
  -- 1436 0x40c04f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1437 0x40c052
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 1438 0x40c055
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1439 0x40c057
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := none, idx := some { reg := Reg64.r10, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1440 0x40c05f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.r10, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  -- 1441 0x40c063
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1442 0x40c067
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40c085")),
  -- 1443 0x40c069
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40c14c") (ConstExpr.after_current_instruction))))),
  -- 1444 0x40c06e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 2)),
  -- 1445 0x40c070
  Kraken.Directive.label "L40c070",
  -- 1446 0x40c070
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 1447 0x40c075
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1448 0x40c078
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rbx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1449 0x40c07b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1450 0x40c07f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 1451 0x40c083
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40c092")),
  -- 1452 0x40c085
  Kraken.Directive.label "L40c085",
  -- 1453 0x40c085
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 4 }))),
  -- 1454 0x40c08a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 1455 0x40c08c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rdi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  -- 1456 0x40c090
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40c070")),
  -- 1457 0x40c092
  Kraken.Directive.label "L40c092",
  -- 1458 0x40c092
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 1459 0x40c095
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1460 0x40c098
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1461 0x40c09b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rdx) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 1 })),
  -- 1462 0x40c09f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := none, idx := some { reg := Reg64.r9, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1463 0x40c0a7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40c14c")),
  -- 1464 0x40c0ad
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 1465 0x40c0b2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r9, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1466 0x40c0b6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 1467 0x40c0ba
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40c0c3")),
  -- 1468 0x40c0bc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 1469 0x40c0c0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 1470 0x40c0c3
  Kraken.Directive.label "L40c0c3",
  -- 1471 0x40c0c3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 1472 0x40c0c7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1473 0x40c0cb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bfee")),
  -- 1474 0x40c0d1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967295)))),
  -- 1475 0x40c0d4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40c170")),
  -- 1476 0x40c0da
  Kraken.Directive.label "L40c0da",
  -- 1477 0x40c0da
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1478 0x40c0dd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1479 0x40c0e0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 1480 0x40c0e2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 })),
  -- 1481 0x40c0e6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1482 0x40c0e9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1483 0x40c0ec
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1484 0x40c0f4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1485 0x40c0f7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1486 0x40c0fa
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40c170")),
  -- 1487 0x40c0fc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })))),
  -- 1488 0x40c101
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))),
  -- 1489 0x40c104
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 48 })))),
  -- 1490 0x40c109
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1491 0x40c110
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 1492 0x40c114
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1493 0x40c117
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 32767)))),
  -- 1494 0x40c11d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1495 0x40c122
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1496 0x40c125
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 1497 0x40c127
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63)))),
  -- 1498 0x40c12a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266656 })))),
  -- 1499 0x40c132
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6)))),
  -- 1500 0x40c135
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw)),
  -- 1501 0x40c137
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.not (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))),
  -- 1502 0x40c13a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1503 0x40c13e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  -- 1504 0x40c141
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  -- 1505 0x40c144
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1506 0x40c147
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ade2") (ConstExpr.after_current_instruction))))),
  -- 1507 0x40c14c
  Kraken.Directive.label "L40c14c",
  -- 1508 0x40c14c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 56 })))),
  -- 1509 0x40c151
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 216 })))),
  -- 1510 0x40c158
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  -- 1511 0x40c15b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40c0c3") (ConstExpr.after_current_instruction))))),
  -- 1512 0x40c160
  Kraken.Directive.label "L40c160",
  -- 1513 0x40c160
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1514 0x40c164
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1515 0x40c167
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ade2") (ConstExpr.after_current_instruction))))),
  -- 1516 0x40c16c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4)),
  -- 1517 0x40c170
  Kraken.Directive.label "L40c170",
  -- 1518 0x40c170
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32)))))),
  -- 1519 0x40c173
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ade2") (ConstExpr.after_current_instruction))))),
  -- 1520 0x40c178
  Kraken.Directive.label "L40c178",
  -- 1521 0x40c178
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1522 0x40c17c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40bfdb")),
  -- 1523 0x40c182
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 })))),
  -- 1524 0x40c186
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 36 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  -- 1525 0x40c18a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40c0da") (ConstExpr.after_current_instruction))))),
  -- 1526 0x40c18f
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 1)),
  -- 1527 0x40c190
  Kraken.Directive.label "L40c190",
  -- 1528 0x40c190
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32)))))),
  -- 1529 0x40c192
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40be9f")),
  -- 1530 0x40c198
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 (-1) })),
  -- 1531 0x40c19b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 164438 })))),
  -- 1532 0x40c1a2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 1533 0x40c1a6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1534 0x40c1a8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 1535 0x40c1ab
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 4 })),
  -- 1536 0x40c1b0
  Kraken.Directive.label "L40c1b0",
  -- 1537 0x40c1b0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 1538 0x40c1b3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 1539 0x40c1b7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))),
  -- 1540 0x40c1bb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  -- 1541 0x40c1be
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40c1b0")),
  -- 1542 0x40c1c0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40be9f") (ConstExpr.after_current_instruction))))),
  -- 1543 0x40c1c5
  Kraken.Directive.label "L40c1c5",
  -- 1544 0x40c1c5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 4264286)))),
  -- 1545 0x40c1ca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-23855))))),
  -- 1546 0x40c1cf
  Kraken.Directive.label "L40c1cf",
  -- 1547 0x40c1cf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 })))),
  -- 1548 0x40c1d4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.imm (ConstExpr.int64 27421)))),
  -- 1549 0x40c1db
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))))),
  -- 1550 0x40c1de
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  -- 1551 0x40c1e3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 96 })))),
  -- 1552 0x40c1e8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 })))),
  -- 1553 0x40c1ea
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b518") (ConstExpr.after_current_instruction))))),
  -- 1554 0x40c1ef
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 1))]

end Track4.Sp.Fn.RefineSg
