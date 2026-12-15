# Supplementary exact-form instruction tests (track 2, check35 and check37)

These tests exercise operand forms used by the track 2 asm routines that Kraken's pinned asm test
suite (`Kraken/X64/Test/asm` at `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21`) does not test in that exact form.
They were run with `asm_tests.py` and its runner from Kraken commit `3ed6ee76`, natively and under
Intel SDE 10.13.1; `run.log` records the result (7/7 PASS on native and SDE; sha256
`40c451a44de484ea12673fa0f39740dea1bcbcf7b2656df7d1f151ec1d8d32ef`).

Clause identity: `Kraken/X64/Semantics.lean` at the pin and at `3ed6ee76` differ only by a new `bsf` clause
and the SIMD `packedBinOp`/`mapLanes` width edits (`32` to `.W32`). Every clause these tests rely on is
byte-identical: `.inc` (line 506), `.sub` (530), `.cmovcc` (469), `Reg64s.set` with its W32 zero-extension
(96), `AddrExpr.interp` (310), `RegOrMem.interp` (320), `MachineData.load`/`store`/`set`, `from_result` and
`CondCode.interp`. So a pass under `3ed6ee76` is evidence for the pinned semantics of these forms.

| test | forms | used by |
|---|---|---|
| `t37_cmov32_rex.S` | `cmovg %r12d,%ebp`, `cmovl %eax,%ebp`, `cmovg %eax,%esi`, taken and not taken, upper 32 bits of the destination zeroed when not taken | `refine_cells` (check35) |
| `t37_subl_rex_a.S`, `t37_subl_rex_b.S` | `subl r32,r32` with REX.R/REX.B (`%r14d,%eax`, `%ebp,%ecx`, `%edx,%eax`, `%ecx,%edx`, ...), all six flags | `refine_cells` (check35) |
| `t37_incl_misc.S` | `incl %eax`, `incl %ebp`, `incl (%rax)`, `incl (%r15,%rdx,4)` | `refine_cells` |
| `t37_incq_reg.S` | `incq r64` | several routines |
| `t37_incl_mem_idx.S`, `t37_incl_r15d.S` | `incl (%r14,%rcx,4)`, `incl 4(%r14,%rcx,4)`, `incl (%r14,%r11,4)`, `incl %r15d` | `bestcell_core` (check37) |

The `inc` tests check that CF is unchanged (preset to 0 and to 1), OF on `0x7fffffff`, ZF on `0xffffffff`,
SF, PF and AF, and that only the target 32-bit word changes. The pinned suite has no `inc` test of any kind.
