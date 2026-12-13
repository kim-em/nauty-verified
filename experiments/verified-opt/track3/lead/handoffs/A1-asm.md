# A1: `t3_refine` (assembly) — handoff

Status: FINAL (build-1 is the delivered ELF; no edits after it).
Source: `T3/asm/t3.s` (the comments there are the authoritative register/stack map);
`T3/asm/naugraph.s` line 2590 `.quad refine` -> `.quad t3_refine` (refine1 slot untouched).

## 1. Label / loop structure (C = `opt-track1/c/opt/naugraph.c`)

Addresses: see §7 (build-1, final).

| Label | C lines | What |
|---|---|---|
| `t3_refine` | 220-224 (DYNALLOC1) | entry guard: n > workperm_sz, m > workset_sz, n+2 > bucket_sz (unsigned 64) -> `.Lold`; then prologue (6 pushes, frame 136), frame slots |
| `.Linit` (head), `.Linit_scan`, `.Linit_cell`, `.Linit_next` | 225-241 | cell list build; `.Linit` head: rax cell1, rdx prev; `.Linit_scan` head: rcx cell2 |
| `.Linit_done` | 243-246 | longcode = *numcells, hint = 0, maxpos = 0 (split1 = -1 is dead) |
| `.Lmain` (head) | 247-249 | `*numcells < n`; hint test; `call nextelement(active,m,hint)`; `call nextelement(active,m,-1)`; `.Lfound`: split1 = eax |
| `.Lpicked`, `.Lsplit2` (head), `.Lsplit2_done` | 251-253 | DELELEMENT(active,split1); split2 scan (rsi); MASH(split1+split2); split1 == split2 -> fall into T, else `.Lnt` |
| (T setup), `.Lt_cell` (head) | 409-415 | gptr in rdi; head: r8 cell1, r11 prev |
| `.Lt_scan`, `.Lt_scanned`, `.Lt_single` | 416-421 | next (r10) = count[cell1]; cell2 (r9); singleton: count[prev] = next if cell1 != 0 |
| `.Lt_split`, `.Lt_part` (head), `.Lt_out` | 422-436 | partition loop, head: rsi c1, rdx c2; in -> ++c1; out -> swap lab[c1], lab[c2], --c2 |
| `.Lt_parted`, `.Lt_addc1`, `.Lt_link`, `.Lt_next` | 437-452 | prev = cell1; if (cell1 <= c2 && c1 <= cell2): ptn[c2], MASH(c2), ++*numcells, active/hint choice, count[c1] = next, count[cell1] = c1, prev = c1 |
| `.Lnt`, `.Lnt_clear` (head) | 268 | EMPTYSET(workset,m): k = m; while (k != 0) { --k; workset[k] = 0 } (top word first, as EMPTYSET0) |
| `.Lnt_cleared`, `.Lnt_add` (head) | 269-270 | ADDELEMENT(workset, lab[i]) for i = split1..split2 (r8) |
| `.Lnt_added`, `.Lnt_wlo` (head) | 271 | wlo (r8) |
| `.Lnt_wlo_done`, `.Lnt_wn` (head), `.Lnt_wn_done` | 272-276 | wn (r9), wn -= wlo; v1 r10, v2 r11; MASH(split2-split1+1); mode |
| (pair setup) / `.Lnt_window` | (hoisted test of 283/305) | pair: rbx = g+8(v1>>6), r13 = bit v1, r15 = g+8(v2>>6), rbp = v1 != v2 ? bit v2 : 0, S_MODE = 1; window: rbx = g+8(wlo+wn), r13 = workset+8(wlo+wn), r15 = -wn, S_MODE = 0 |
| `.Lnt_go`, `.Ln_cell` (head) | 278-280 | cell1 r8 = 0, prev r11 = 0 |
| `.Ln_scan`, `.Ln_scanned`, `.Ln_single` | 281-288 | next (r10), cell2 (r9); singleton unlink |
| `.Ln_split` | 289 | S_CELL1 = cell1, S_NEXT = next, rdi = bucket |
| `.Ln_elem` (head) .. `.Ln_enext` | 291-339 | count loop over i = cell1..cell2 (r8), ONE loop for the C's peeled first element and the rest: the first element is the branch `i == S_CELL1` at `.Ln_counted`. cnt (rax) by pair bits (setne) or `.Ln_window`/`.Ln_word` (head: rcx k from -wn to 0) |
| `.Ln_bmin` (head), `.Ln_bmax` (head), `.Ln_bump` | 333-337 | bucket zeroing loops, ++bucket[cnt], count[i] = cnt |
| after `.Ln_enext` | 340-344 | bmin == bmax: MASH(bmin+cell1), -> `.Ln_tail` |
| `.Ln_groups`, `.Ln_grp` (head), `.Ln_g1`..`.Ln_gnext` | 345-365 | group loop: r10 i, r11 bmax, r8 c1, rax bucket[i] (= c2-c1), rdx c2 |
| `.Ln_grouped`, `.Ln_place` (head) | 366 | workperm[bucket[count[i]]++] = lab[i] (bucket store, then workperm store) |
| `.Ln_placed`, `.Ln_copy` (head) | 367 | lab[i] = workperm[i] |
| `.Ln_copied` | 368-372 | if (!ISELEMENT(active,cell1)) { ADD cell1; DEL maxpos } |
| `.Ln_tail`, `.Ln_sub` (head), `.Ln_subscan` (head), `.Ln_subcell`, `.Ln_subnext`, `.Ln_subdone` | 374-387 | count[cell1] = next; prev = cell1; sub-cell relinking; cell1 = next |
| `.Ln_done` | — | restore Map T (r13 ptn, r15 level, rbp n from the frame), -> `.Lmain` |
| `.Lfinish` | 401-402 | MASH(*numcells); *code = (l == 32767 ? 0 : l) (= l % 32767 for l <= 32767); epilogue |
| `.Lold` | — | `jmp 0x407d10` (old refine) |

Every loop has exactly one head (marked above). All loops are top-tested `cmp; jcc out; body;
jmp head`, except `.Ln_word` (bottom-tested `incq; jne`, wn >= 1) and `.Ln_elem` (bottom-tested,
cell1 < cell2).

## 2. Register / stack map

See the header comment of `t3.s`. Map T: r12 lab, r13 ptn, r14 count, r15d level, rbp n, rbx
scratch. Map N (nontrivial pass): r12 lab, r14 count, rbx/r13/r15/rbp = mode constants; ptn,
level, n, g in frame slots. Frame offsets: S_PNC 0, S_LC 8, S_HINT 16, S_MAXPOS 24, S_M 32,
S_STRIDE 40 (8m), S_WS 48, S_BUCKET 56, S_WP 64, S_G 72, S_PTN 80, S_LEV 88, S_N 96, S_CELL1 104,
S_NEXT 112, S_MAXCELL 120, S_MODE 128; saved r15..rbx at 136..176; return address 184; args
active 192, code 200, m 208, n 216.

Stack: 48 + 136 = 184 bytes, + 8 for the call to nextelement = 192 <= 280.

## 3. Deviations from the C (none changes a memory write or its order)

1. refine_trivial inlined; packed return not formed (hint, longcode stay in slots).
2. The C's per-element test `split2 == split1 + 1` hoisted to a mode chosen once per pass
   (S_MODE plus the mode registers); the C's `if (v2 != v1)` is folded into mask2 = 0.
3. The C's peeled first element of the count loop is one loop with a branch on `i == cell1`
   after the count (same writes in the same order).
4. In the popcount loop, the C's `if (x != 0)` is dropped (POPCOUNT(0) = 0).
5. The trivial pass's two identical conditions `c2 >= cell1 && c1 <= cell2` (C 438 and 448)
   are tested once; `prev = cell1` (a register) is set before; memory writes keep the C order.
6. CLEANUP(l) computed as l == 32767 ? 0 : l (l <= 32767 after MASH).
7. MASH computed in 64 bits then `andl $32767`; the C's `long` arithmetic gives the same low
   15 bits.
8. Loop counters run as in the C except the popcount loop, which uses a negative index k from
   -wn up to 0 over pointers pre-offset by wlo + wn (the C's set1/set2 walk, c1 = wn .. 1).
None of these is a speed fast path beyond the C's own (clpair); no fused loops, no skipped
loops (the sub-cell loop runs also when bmin == bmax, as in the C). nextelement is CALLED
(not inlined).

## 4. Callees, guard, statics

- `nextelement` at 0x4058f0 (`call nextelement`, rel32), contract `dense_nextelement_spec`
  (`P/Track4/Fn/DenseNextelement.lean`): `SysV.Call 0`, rdi active, esi m, edx pos with
  -1 <= pos < 64m (pos = hint < n <= 64M, or -1); 1 <= m, 64m < 2^31 from RefinePre. It
  clobbers caller-saved registers only; all of t3_refine's live state at the two calls is in
  callee-saved registers (Map T) and the frame. rsp is 16-aligned at the call.
- Old `refine` at 0x407d10: `jmp 0x407d10` from `.Lold` (tail jump, entry state unchanged
  except rax, r10, r11 and flags; no memory written). Taken iff (unsigned 64) n > workperm_sz
  or m > workset_sz or n + 2 > bucket_sz, with n, m sign-extended from the int stack args.
- DYNALLSTAT (naugraph.c, `NaugraphAt`, base 0x430390): bucket_sz 0x4303a0, bucket 0x4303a8,
  workperm_sz 0x4303b0, workperm 0x4303b8, workset_sz 0x4303c0, workset 0x4303c8; read by
  absolute disp32 addressing (`cmpq 0x4303b0, %rax`, `movq 0x4303c8, %rax`), no RIP-relative
  operands. Written: workset[0, m), bucket[0, n+1], workperm[0, n) (all within the sizes the
  guard checked); no other memory than lab, ptn, *numcells, count, active, *code, the frame.
- No .rodata read (bit(v) is computed as 0x8000000000000000 >> (v & 63)).

## 5. Stack

6 pushes (48) + `subq $136` = 184 bytes below the return address, + 8 for nextelement's
return address = 192 bytes of the 280 budget.

## 6. Tests

- Build: `bash T3/build.sh ~/track3-scratch/a1/build-1`; layout.txt vs iteration 0
  (`T3/layout-iter0.txt`): differences only in F (0x4098c0..0x40ce15), the .data slot
  0x410098..0x41009a (dispatch_graph's refine slot, now 0x4098c0), the .eh_frame tail, and the
  ELF header (0x400028.. section-table fields).
- `bash T3/check_decoder.sh ~/track3-scratch/a1/build-1/dense`: 10242 instructions, 0
  disagreements (whole and 55 chunks; F is one chunk, t3_refine + filler, 1608 directives).
- `python3 -I T3/tools/outcheck.py`: OK 149/149.
- Random: `~/track3-scratch/a1/randtest.py` (G(n,p) at 7 densities, unions of random
  permutations, cycle unions, grids, rook graphs, disjoint circulants, complete, complete
  k-partite; n from a list with 1, 63..66, 127..130, 191..193, 255..257, 300 or uniform
  1..300; 1..5 random colours; random relabelling): seeds 1, 2, 3 x 120 = 360 instances, all
  byte-identical to the iteration-0 ELF (logs `~/track3-scratch/a1/rt-1-s*.log`). The input
  format is undirected only (ADDONEEDGE), so no digraphs.

## 7. Result

- ELF `~/track3-scratch/a1/build-1/dense`, sha256
  `6cad5e06770ea052cfc7b2652a6b1a3a6e6289a9caec727709b4d48c46e156bc`.
- t3_refine 0x4098c0..0x409ffc (1852 bytes); label addresses in
  `~/track3-scratch/a1/labels-1.txt`.
- counts (`~/track3-scratch/a1/counts-1.json`, pinned `taskset -c 7`, load ~70), base/cand:
  instructions total 1.810, paired geomean 1.762; cycles total 1.621, paired geomean 1.525
  (50.74 G -> 31.30 G cycles). Track 2's 14 / 8.75 = 1.60.
- perf (cycles:u, all 149, build-1): t3_refine 55.4%, targetcell 28.8%, isautom 7.9%,
  nextelement 2.2% (same absolute time as before; inlining could save at most about 1%, so
  it stays a call), old refine 1.1% (the first call of each process takes the guard path,
  since the blocks start empty). Hot spots in t3_refine: the trivial partition branch
  (`.Lt_part`, data-dependent, ~30% of the routine), the bucket increment / count store
  (~10%), the ptn scans (~13% together), the popcount loop (~8%).

## 8. Open points

- The guard path makes the first refine of every process run the old refine (1.1% of cycles).
  Allocating in t3_refine would need a nauty_zalloc call and its contract; not done (decided).
- nextelement could be inlined (bsr) for <= ~1%.

### Label addresses (build-1)

```
0x4098c0 t3_refine
0x409979 .Linit
0x409981 .Linit_scan
0x40998d .Linit_cell
0x4099a2 .Linit_next
0x4099a8 .Linit_done
0x4099c2 .Lmain
0x409a23 .Lfound
0x409a26 .Lpicked
0x409a52 .Lsplit2
0x409a5e .Lsplit2_done
0x409a98 .Lt_cell
0x409aa8 .Lt_scan
0x409ab4 .Lt_scanned
0x409ac2 .Lt_single
0x409ac7 .Lt_split
0x409acd .Lt_part
0x409af5 .Lt_out
0x409b06 .Lt_parted
0x409ba9 .Lt_addc1
0x409bd9 .Lt_link
0x409be4 .Lt_next
0x409bec .Lnt
0x409bf6 .Lnt_clear
0x409c08 .Lnt_cleared
0x409c0b .Lnt_add
0x409c34 .Lnt_added
0x409c37 .Lnt_wlo
0x409c43 .Lnt_wlo_done
0x409c48 .Lnt_wn
0x409c55 .Lnt_wn_done
0x409cdd .Lnt_window
0x409d00 .Lnt_go
0x409d06 .Ln_cell
0x409d21 .Ln_scan
0x409d2c .Ln_scanned
0x409d3a .Ln_single
0x409d3f .Ln_split
0x409d4e .Ln_elem
0x409d7a .Ln_window
0x409d80 .Ln_word
0x409d96 .Ln_counted
0x409db0 .Ln_bmin
0x409dc2 .Ln_bmax
0x409dd4 .Ln_bump
0x409ddb .Ln_enext
0x409e12 .Ln_groups
0x409e1b .Ln_grp
0x409e63 .Ln_g1
0x409e9b .Ln_g3
0x409ea1 .Ln_g2
0x409eb7 .Ln_g4
0x409eba .Ln_gnext
0x409ec2 .Ln_grouped
0x409ecc .Ln_place
0x409eec .Ln_placed
0x409ef1 .Ln_copy
0x409f03 .Ln_copied
0x409f56 .Ln_tail
0x409f6e .Ln_sub
0x409f76 .Ln_subscan
0x409f80 .Ln_subcell
0x409f95 .Ln_subnext
0x409f9b .Ln_subdone
0x409fa3 .Ln_done
0x409fb7 .Lfinish
0x409ff7 .Lold
```
