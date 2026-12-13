# TA: `t3_targetcell` (assembly) — handoff

Status: FINAL (build-1 is the delivered ELF; build-2, rebuilt from the commit, is byte-identical).
Source: git worktree `~/track3-scratch/wt-ta`, branch `t3/ta`, commit
`d8843174c3f20d36a3651352c1faf789673d98bd` (on top of the lead's `05d157e8`). Files:
`T3/asm/t3.s` (new block after `.size t3_refine`: `t3_pad0`, `t3_targetcell`; `t3_free`
unchanged and still ends the code segment at 0x40ce15) and `T3/asm/naugraph.s` line 2593
(`dispatch_graph`'s targetcell slot) `.quad targetcell` -> `.quad t3_targetcell`.
The header comment of `t3_targetcell` in `t3.s` is the authoritative register/frame map.

## 1. Label / loop structure (reference C = `lead/iter2-design.md` §2)

| Label | C | What |
|---|---|---|
| `t3_targetcell` | G | guard: n (movslq 24(rsp)) vs workperm_sz, m (movslq 16(rsp)) vs workset_sz, n+2 vs bucket_sz, unsigned 64 (`cmpq abs, reg; ja .Ltc_old`), same order and shape as t3_refine's |
| (after G), `.Ltc_H_yes`, `.Ltc_H_no` | H | r9 = hint (movslq 8(rsp)); `js`; `ptn[hint] > level`; `hint == 0`; `ptn[hint-1] <= level`; return hint (`movq r9, rax; ret`, no prologue) |
| `.Ltc_H_no` | F test | `level > tc_level` (signed 32-bit `cmpl r8d, ecx; jle .Ltc_Sentry`) |
| `.Ltc_F` (head), `.Ltc_F_none`, `.Ltc_F_found` | F | scan, returns 0 (i == n) or i, no prologue |
| `.Ltc_Sentry` | — | prologue: 6 pushes, `subq $72`, frame slots, workperm/workset/bucket loaded (absolute disp32) |
| `.Ltc_S` (head), `.Ltc_Sscan` (head), `.Ltc_S_next` | S | outer while / inner while, `workperm[nnt++] = i` |
| `.Ltc_S_done` | S | nnt == 0: return n (via `.Ltc_ret`) |
| `.Ltc_Iinit`, `.Ltc_I` (head) | I | T_NNT, T_WPC = workperm + 4 nnt; `bucket[i] = 0` then `workperm[nnt+i] = lab[workperm[i]]` |
| `.Ltc_I_done`, `.Ltc_R` (head) | R | v2 = 1 ..; s = workperm[v2], c2 = 0, test `ptn[s+1] > level` -> `.Ltc_W` |
| (P setup), `.Ltc_P` (head) | P | a, b, maskA/B, ga/gb; per v1: d = ISELEMENT(gp,a) xor ISELEMENT(gp,b) (setne/setne/xor) |
| `.Ltc_W`, `.Ltc_W1` (head) | W1 | wlo = whi = lab[s] >> 6; do-while with cmov min/max |
| `.Ltc_W2` (head), `.Ltc_W2_done` | W2 | workset[w] = 0, w = wlo..whi |
| `.Ltc_W3` (head) | W3 | do { workset[lab[j]>>6] \|= mask(lab[j]) } while (ptn[j++] > level) |
| `.Ltc_W4` (head) | W4 | gp, s1 = s2 = 0 |
| `.Ltc_W5` (head) | W5 | s1 \|= ws & gp; s2 \|= ws & ~gp (computed as ws ^ (ws & gp)) |
| (after W5) | W4 tail | d = (s1 != 0) & (s2 != 0) by setne/setne/and; `bucket[v1] += d; c2 += d` |
| `.Ltc_R_store` | R | `bucket[v2] = c2`, ++v2 |
| `.Ltc_A0`, `.Ltc_A` (head), `.Ltc_A_done` | A | first greatest by cmovg (64-bit, sign-extended bucket values); return workperm[v1] |
| `.Ltc_ret` | — | epilogue (eax = result) |
| `.Ltc_old` | G fail | `jmp 0x4091b0` (old targetcell), tail jump with the entry state |

Every loop has exactly one head (marked). Loop shapes: top-tested `cmp; jcc out; body; jmp head`
for F, S, Sscan, I, R, W2, A; bottom-tested (body first, `inc; cmp; jcc head`) for P and W4
(v1 = 0 .. v2-1 with v2 >= 1) and W5 (w = wlo .. whi with wlo <= whi); do-while as in the C
for W1 and W3. No jcc leaves the routine's chunk (`.Ltc_old` is inside it; the only out-of-chunk
transfer is `jmp 0x4091b0`).

## 2. Register map and frame at every loop head

Frame (from rsp after the prologue; every slot 8 bytes): T_G 0 g, T_M 8 m (sign-extended),
T_LEV 16 level (zero-extended from ecx), T_LAB 24 lab, T_PTN 32 ptn, T_WP 40 workperm,
T_NNT 48 nnt, T_WS 56 workset, T_WPC 64 workperm + 4 nnt. Saved registers: r15 at 72, r14 80,
r13 88, r12 96, rbp 104, rbx 112; return address at 120; hint 128, m 136, n 144
(entry rsp = rsp + 120). T_NNT and T_WPC are written at `.Ltc_Iinit`; all other slots in the
prologue. Slots are never rewritten.

| Head | Registers (all others dead) |
|---|---|
| `.Ltc_F` | r9 i, rax n (sign-ext), rdx ptn, ecx level (no prologue; rdi, rsi, r8, r10, r11 as at entry/guard) |
| `.Ltc_S`, `.Ltc_Sscan` | rax i, rbp nnt, r9 n, r13 ptn, ecx level, r14 workperm, r15 bucket, r12 lab |
| `.Ltc_I` | rax i, rbp nnt, r11 wpc, r12 lab, r14 workperm, r15 bucket |
| `.Ltc_R` | rbx v2, r15 bucket; everything else from the frame (the body reloads r14 workperm, r12 lab, r13 ptn, r11 level) |
| `.Ltc_P` | rcx v1, rdx c2, rsi maskA = mask(a), rdi ga = g + 8 (a >> 6), r8 maskB, r9 gb = g + 8 (b >> 6), r11 wpc, rbp m, rbx v2, r15 bucket (r12 lab, r13 ptn, r14 workperm still hold their values but are not used) |
| `.Ltc_W1` | rsi j, rdi wlo, r8 whi, rax s, r11d level, r12 lab, r13 ptn, rdx c2 = 0, rbx v2, r15 bucket |
| `.Ltc_W2` | r9 w, rdi wlo, r8 whi, r10 workset, + W1's rax s, r11d, r12, r13, rdx, rbx, r15 |
| `.Ltc_W3` | rsi j, rax s (dead after), r10 workset, r11d level, r12 lab, r13 ptn, rdi wlo, r8 whi, rdx c2 = 0, rbx v2, r15 bucket |
| `.Ltc_W4` | rcx v1, rdx c2, rdi wlo, r8 whi, r11 wpc, r12 workset, rbp m, rbx v2, r15 bucket |
| `.Ltc_W5` | W4's + rax gp = g + 8 m workperm[nnt+v1], rsi w, r9 s1, r10 s2 (r13, r14 scratch) |
| `.Ltc_A` | rcx i, rax v1, rdx best (sign-extended), rsi nnt, r15 bucket |

mask(v) = 0x8000000000000000 >> (v & 63) (`movabsq $MIN, r; shrq %cl, r`; no flags read after
it); word index v >> 6 (`shrq $6`). Every index and pointer computation is 64-bit; all indices
are non-negative (hint after the `js` test; ptn/lab entries by PartOk). Row offset: `movslq` of
the cached vertex, `imulq rbp(m)`, address `(base, off, 8)`.

## 3. Deviations from the reference C (none changes a memory write, its value or its order)

1. H and F run before the prologue (no frame, only caller-saved registers written: rax, r9,
   r10, r11 and flags; r10/r11 from the guard).
2. F: `return i == n ? 0 : i` is folded into the two loop exits (i >= n exit returns 0; since
   i counts up from 0 by 1 and n > 0, that exit has i == n).
3. P: d computed branchless (`setne`, `setne`, `xor`); c2 kept in rdx (64-bit), stored by
   `movl %edx` at `.Ltc_R_store`. `bucket[v1] += d` is a 32-bit `addl` to memory (written also
   when d = 0, as the C).
4. W1: the two `if`s are `cmovl`/`cmovg` (64-bit, signed; word indices are non-negative).
5. W3: `ptn[j++] > level` as `cmpl` then `leaq 1(%rsi), %rsi` (lea keeps the flags) then `jg`.
6. W5: `workset[w] & ~gp[w]` computed as `t ^ (t & gp[w])` with t = workset[w] (no andn).
7. W4 tail: d = (s1 != 0) & (s2 != 0) via setne/setne/and (branchless).
8. A: the `if` is two `cmovg` on 64-bit sign-extended values (`movslq` of bucket[i]); i, v1
   are 64-bit.
9. P, W4, W5 are bottom-tested (first test skipped: v2 >= 1, wlo <= whi). Same iterations.
10. level is read as `cmpl %ecx/%r11d` (32-bit signed), as gcc; at R head reloaded from T_LEV.
No loop is unrolled, fused or split; no fast path beyond the reference C.

## 4. Guard, statics, callees

- Guard: identical shape to t3_refine's (`Plumb.GuardMem n M`): `movslq 24(%rsp),%rax;
  cmpq 0x4303b0,%rax; ja`; `movslq 16(%rsp),%r10; cmpq 0x4303c0,%r10; ja`;
  `leaq 2(%rax),%r11; cmpq 0x4303a0,%r11; ja` -> `.Ltc_old: jmp 0x4091b0`. Only rax, r10, r11
  and the flags are written before the jump; no memory. (Note the stack offsets differ from
  t3_refine's: n at 24, m at 16.)
- Statics read (absolute disp32): workperm 0x4303b8, workset 0x4303c8, bucket 0x4303a8.
  Memory written: workperm[0, 2 nnt) (2 nnt <= n <= workperm_sz), bucket[0, nnt)
  (nnt <= n < bucket_sz), workset[wlo, whi] (whi < M <= workset_sz), the frame and the 6
  saved-register slots. Nothing else (no lab/ptn/g writes, no .rodata reads).
- No calls (the fast path calls nothing; the slow path is the tail jump).

## 5. Stack

6 pushes (48) + 72-byte frame = 120 bytes below the entry rsp (of the contract's 200). H and F
use no stack.

## 6. Tests

- Build: `bash T3/build.sh ~/track3-scratch/ta/build-1` (and build-2 from the commit: same
  sha256). layout.txt vs `T3/layout-iter1.txt`: differences only in F (0x4098c0..0x40ce15), the
  .data slot 0x4100b0..0x4100b2 (targetcell's dispatch slot; the refine slot 0x410098 as
  before), the .eh_frame tail (unchanged ranges), and the ELF header (0x400028..0x40002a now 2
  bytes, section-table fields). t3_refine's bytes identical (objdump of 0x4098c0..0x409ffc of
  both ELFs hash-equal; chunk054 = [0x4098c0, 0x409ffc) t3_refine).
- Decoder: `check_decoder_to.sh .../build-1/dense ~/track3-scratch/ta/dc-1`: 10384 instructions,
  0 disagreements whole and per chunk; 58 chunks, 0 symbol boundaries merged because of jcc;
  chunk055 = t3_pad0 [0x409ffc, 0x40a000) (`nopl 0(%rax)`), chunk056 = t3_targetcell
  [0x40a000, 0x40a2fd), then t3_free [0x40a2fd, 0x40ce15).
- outcheck: OK 149/149.
- Random vs iteration-1 ELF (dd34893a): `~/track3-scratch/ta/randtest.py` (A1's generator plus
  kinds `matching` (disjoint K2s: many two-position cells), `twins`/`cotwins` (each vertex of a
  random graph doubled, non-adjacent/adjacent twins), `prism` (copies of C_k x K2); n: 40% from
  A1's list, 45% uniform 1..300, 15% uniform 301..900): seeds 1..4 x 120 = 480 instances, all
  byte-identical (logs `~/track3-scratch/ta/rt-b1-s{1,2,3,4}.log`).
- Return values on real calls: `~/track3-scratch/ta/tc/tccheck.c` (ptrace; at each entry of
  0x40a000 computes naugraph.c's original targetcell/bestcell (full-m loop) in C from the
  process's memory, runs to the return address, compares eax). All 149 inputs: 110045 calls,
  0 mismatches (hint 167, F 29296, bestcell 80582; 2792072 pair rows, 2039491 window rows;
  guard never fails on these inputs). With `-g` (every 7th call one of the three sizes is
  zeroed first, forcing the guard path to the old targetcell): 15749 guard-path calls, 0
  mismatches. Logs `~/track3-scratch/ta/tc/check-1.log`, `check-1g.log`.

## 7. Result

- ELF `~/track3-scratch/ta/build-1/dense`, sha256
  `c6b654f965e9dcd08cf4eaab8cc2986f17fd9eda8e9a7e30912bb785038234f2`.
- counts (`~/track3-scratch/ta/counts-1.json`, base = iteration-1 dd34893a, cand = build-1):
  instructions 117.84 G -> 76.82 G, total 1.534, paired geomean 1.211;
  cycles 31.21 G -> 24.54 G, total 1.272, paired geomean 1.123.
- perf (cycles:u, all 149, build-1, `~/track3-scratch/ta/perf-1.data`): t3_refine 71.2%,
  t3_targetcell 9.6% (was targetcell 29.4%), isautom 8.9%, nextelement 3.5%, cheapautom 1.3%,
  permset 1.2%, old refine 1.2%. Inside t3_targetcell: P loop 45%, W5 20%, W4 (head + tail)
  13%, S 9%, W3 5%, W1 3%, rest < 2% each. The P loop is dominated by the two row-word loads
  (random rows: cache misses), not by its 13 instructions.
- Variants considered, not adopted: SSE2 two-word W5 step (W5 is ~2% of all cycles; it would
  need a scalar tail loop, i.e. a second loop head); a one-test P step for a, b in the same word
  (needs a hoisted mode, i.e. a second P loop); `d = popcnt((wA & mA) ^ (wB & mB)) & 1` (correct
  but one instruction more than setne/setne/xor).

### Label addresses (build-1; `~/track3-scratch/ta/labels-1.txt`)

```
0x409ffc t3_pad0
0x40a000 t3_targetcell
0x40a054 .Ltc_H_yes
0x40a058 .Ltc_H_no
0x40a060 .Ltc_F
0x40a070 .Ltc_F_none
0x40a073 .Ltc_F_found
0x40a077 .Ltc_Sentry
0x40a0cf .Ltc_S
0x40a0e2 .Ltc_Sscan
0x40a0ee .Ltc_S_next
0x40a0f3 .Ltc_S_done
0x40a100 .Ltc_Iinit
0x40a110 .Ltc_I
0x40a12e .Ltc_I_done
0x40a133 .Ltc_R
0x40a1a2 .Ltc_P
0x40a1d6 .Ltc_W
0x40a1e4 .Ltc_W1
0x40a20c .Ltc_W2
0x40a21e .Ltc_W2_done
0x40a221 .Ltc_W3
0x40a254 .Ltc_W4
0x40a26d .Ltc_W5
0x40a2ad .Ltc_R_store
0x40a2b9 .Ltc_A0
0x40a2c8 .Ltc_A
0x40a2e1 .Ltc_A_done
0x40a2e9 .Ltc_ret
0x40a2f8 .Ltc_old
0x40a2fd t3_free
```

## 8. Notes for the model/proof agents

- `t3_isautom` (iteration 3) is to go after `t3_targetcell`; currently t3_targetcell is
  followed directly by `t3_free` (no trailing alignment inside chunk056).
- After `.Ltc_S_done` with nnt == 0 the result is n via `movq %r9, %rax` (64-bit n).
- H returns the 64-bit sign-extended hint in rax (low 32 bits = hint); F returns 0 or i (< n).
