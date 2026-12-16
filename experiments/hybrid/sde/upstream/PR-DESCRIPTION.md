# X64 tests: exact-form tests for inc, 32-bit cmov/sub, SIB stores, REX.X addressing, vmovdqu ymm SIB stores

This PR adds 17 asm tests under `Kraken/X64/Test/asm/`. Each one covers an operand form that the suite at
`1d603332` does not test in exactly that form. Only test files change.

| test | forms |
|---|---|
| `test_incl.S`, `test_incl_mem_sib.S`, `test_incl_r15d.S`, `test_incq.S` | `incl`/`incq` on registers (incl. REX.B) and on `(%rax)`, `(%r15,%rdx,4)`, `d(%r14,%rcx,4)`, `(%r14,%r11,4)`; CF preserved (preset 0 and 1), OF/ZF/SF/PF/AF; 32-bit destinations zero their upper half |
| `test_cmovcc_r32.S` | `cmovg`/`cmovl` r32,r32 (incl. `%r12d` source), taken and not taken, upper half zeroed in both cases |
| `test_subl_r32.S`, `test_subl_r32_rexb.S` | `subl` r32,r32 with no REX, REX.R, REX.B and REX.R+B; all six flags |
| `test_movl_store_sib.S` | `movl r32,d(%rsi,%rcx,4)` (d = 0, 4, 8, 12), positive and negative index; neighbours and flags unchanged |
| `test_lea_rexx.S` | `leaq (%rdx,%r9,4),%rsi` (REX.X), negative index, 64-bit wraparound; `leal` truncation; flags unchanged |
| `test_movslq_sib.S` | `movslq d(base,index,4),r64` with REX.B base and REX.X index |
| `test_vmovq_xmm8.S` | `vmovq` r64 <-> `%xmm8`/`%xmm9` (VEX3), zeroing bits 64 and up |
| `test_shlq_shrq_r64.S` | `shlq`/`shrq` by `%cl` (masked count; counts 0, 1, 5, 6, 63) and by immediate; OF recorded only where defined |
| `test_cmp_jcc.S`, `test_addq_imm_jcc.S`, `test_testq_jcc.S`, `test_decq_jcc.S` | `cmpl r32,d(b,i,4)`, `cmpq`, `addq $imm8`, `testq r64,(b,i,8)`, `testq $1`, `decq`, each followed by `jg`/`jl`/`jge`/`jne`/`je`/`jb`/`js`/`jns`, taken and not taken |
| `test_vmovdqu_ymm_store_sib.S` | `vmovdqu %ymm0,(base,index,1)` (VEX2) after `vmovq r64,%xmm0`, and `vmovdqu %ymm0,(%rsi,%r8,8)` (VEX3, REX.X); stale upper bits and clobbered neighbours would both show |

None of these instructions leaves a flag undefined in the final state. Every test ends with an instruction that
defines all six flags, or with no flag-setting instruction after the forms under test, so no
`# Undefined flags:` preamble is needed. Intermediate flags are saved with `setcc` into slots below `rsp` and
read back into registers.

The forms come from a verified x86-64 routine that relies on Kraken's semantics of these instructions.

## Results

- On upstream/main `1d603332` with this patch (`lake build krakenrunner_x64 att2intel`, v4.37.0):
  `python3 Kraken/X64/Test/asm_tests.py` passed 17/17 natively and under Intel SDE 10.13.1.
- On the runner built from `7e805ea8`, the same 17 files also passed 17/17 natively and under SDE.
