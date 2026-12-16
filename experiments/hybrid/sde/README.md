# Supplementary exact-form instruction tests (track 2, check35, check37 and check40)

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
| `t37f_movl_store_sib8.S` | `movl r32,d(b,i,4)` for d = 4, 8, 12, positive and negative indices, sources with nonzero upper halves; neighbouring bytes and flags unchanged | `refine_core` (check37) |
| `t37f_lea_rexx.S` | `leaq (%rdx,%r9,4),%rsi` (REX.X index): positive and negative indices, 64-bit wraparound, index with upper bits set; flags unchanged | `bestcell_core` (check37) |
| `t37f_cmp_test_jcc.S` | the production instances of `cmpl`/`cmpq`/`testq`/`addq`/`decq` with `jg`/`jl`/`jge`/`jne`/`je`/`jb`/`js`/`jns` | `refine_core`, `bestcell_core` (check37) |
| `t37f_shift_movslq_vmovq.S` | `shlq`/`shrq` by `%cl` (masked, zero and one counts) and by immediate, `movslq` with scaled index, `vmovq` xmm8/xmm9 <-> r64 | `refine_core`, `bestcell_core` (check37) |

The `inc` tests check that CF is unchanged (preset to 0 and to 1), OF on `0x7fffffff`, ZF on `0xffffffff`,
SF, PF and AF, and that only the target 32-bit word changes. The pinned suite has no `inc` test of any kind.

The four `t37f_*` tests (check37, from the F37 census of check37's `refine_core` and `bestcell_core` against every
routine at e902fed8) were run the same way; `run-f37.log` records 4/4 PASS on native and SDE (sha256
`8b09bd469d29a0a5f89b3f94def5ae0c52cd059cc0a3db3dc4f9b6a74d98e3fc`). The clauses they rely on, `.lea` (474),
`.mov` (439), `MachineData.set`/`store`, `AddrExpr.interp` (310) and `Reg64s.set` (96), are among those byte-identical
between the pin and `3ed6ee76`.

All eleven tests were re-run on a runner built from the pinned tree itself. `check.sh` compiles the proofs
against `git archive 7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21` (git tree `6c720dbb4e25c41bd7837e5f43601e2ac04abb61`)
with no patches; only the project's `lean-toolchain` is copied in. The runner was built from a `git archive` of
that commit with `lake build krakenrunner_x64 att2intel` (`leanprover/lean4:nightly-2026-09-21`). The pinned
`Kraken/X64/Test/asm_tests.py` is byte-identical to `3ed6ee76`'s. It was run natively and under Intel SDE 10.13.1
(external, 2026-07-28). `run-pin.log` records 11/11 PASS on native and SDE (sha256
`813dc945d8bb40cd99a99290f2d1114c2161e0733955ad05f75fef41b0bcd2bc`). The clause-identity argument above is
therefore no longer needed: the tests check the pinned semantics directly. The `3ed6ee76` runs (`run.log`,
`run-f37.log`) are kept.

`t40_vmovdqu_ymm_store.S` (check40) tests the one new encoding class of check40's `refine_core` and
`bestcell_core`, the VEX.256 store `vmovdqu %ymm0,(b,i,1)` (`c5 fe 7f 04 0f/0e/0a/16/10`, the five production
instances), after the production `vmovq r64,%xmm0` (`c4 e1 f9 6e c0`, `c4 c1 f9 6e c3`). Before each `vmovq`,
ymm0 is loaded with four distinct nonzero qwords, so a store of stale upper bits would show. The region is read
back: bytes 16..31 of every block are zero (OR of them is 0), bytes 8..15 too, the low qwords are the sources
(0 for the production value and nonzero values that make the placement visible), and every neighbouring byte
is unchanged (AND of them is all ones); a final `cmpq` defines every flag. It also stores a full ymm with the
VEX3 form `(%rsi,%r8,8)`, which no routine uses. It was run on `asm_tests.py` from `3ed6ee76` (`run-t40-3ed6.log`,
sha256 `b7e63fb7221cea9bd66546c179433d8199b9388cf6050c30fe3b3ef64ef2f864`) and on the runner built from the
pinned tree as above (`run-t40-pin.log`, sha256 `8ade1b7ccf1315940f1d8a4740e9e735014b80842671eea50f1af8536f8eb90b`),
natively and under Intel SDE 10.13.1: 1/1 PASS on both, with native, SDE and Kraken agreeing on every value.

`upstream/` packages these twelve tests for submission to Kraken (`AeneasVerif/kraken`). Nothing has been submitted yet.
None of them is redundant at upstream/main `1d6033323b15cdf3d822d5493a1f1292ce09817a`: its asm suite still has no `inc`
test, no 32-bit `cmovcc` or `subl r32,r32` test, no REX.X index and no `vmovdqu` ymm store to a SIB address. The
tests are renamed to `test_*.S`, given neutral headers, and split into 17 atomic files following Kraken's test README:
`t37f_cmp_test_jcc.S` becomes four files (cmp, add, test, dec, each followed by jcc) and `t37f_shift_movslq_vmovq.S`
becomes three (shifts, `movslq`, `vmovq`). Every instruction under test is kept byte for byte; only comments and the
final read-backs of the split files differ. `kraken-tests.patch` (`git format-patch` against `1d603332`) adds the 17
files. `PR-DESCRIPTION.md` is the draft PR text. On upstream/main with the patch applied, `run-upstream.log` records
17/17 PASS natively and under Intel SDE 10.13.1. On the runner built from the pinned tree `7e805ea8`,
`run-pin-adapted.log` records 17/17 PASS.
