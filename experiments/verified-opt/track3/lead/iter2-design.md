# Iterations 2 and 3: `t3_targetcell` and `t3_isautom` (lead's design, binding for all agents)

Written by the third track-3 lead, 2026-12-13. Read `lead/BRIEF.md` first; its rules apply.
`T3` = `experiments/verified-opt/track3`, `P` = `experiments/verified-opt/track4/proof`.

## 0. Measurements behind the design (iteration-1 ELF `dd34893a`)

`perf record -e cycles:u` over the 149 inputs: t3_refine 55.0%, targetcell 29.4%, isautom
7.5%, nextelement 2.6%. In gcc's targetcell almost all cycles are the full-`m` SSE word loop of
`bestcell` (0x409510..0x409543). A ptrace census of all 110k targetcell calls (80.6k reach
bestcell; tool `~/track3-scratch/lead3/tc/tcstats.c`) gives, in (v1, v2) pairs:
- gcc's loop: 6.34e9 word steps; window `[wlo, whi]` only: 1.51e9;
- 77% of all (v1, v2) pairs (2.23e8) have a two-position cell v2;
- pair cells by two bit tests + window for the rest: 4.6e8 word steps (chosen design);
  bit-test-per-element for small cells instead of the window: 5.7e8 (rejected).

## 1. Placement in F (both routines)

`t3.s` keeps `t3_refine` byte-identical (chunk054 must not change: `T3Prog.lean`,
`chunk054_eq`). New code goes after `.size t3_refine` and before `t3_free`, each routine a
`.globl` `@function` symbol (so each is its own chunk):
```
	.globl t3_pad0            /* 4 bytes 0x409ffc..0x40a000: its own chunk, so chunk054 */
	.type t3_pad0,@function   /* stays exactly t3_refine */
t3_pad0:
	.p2align 6
	.globl t3_targetcell ... t3_targetcell:   (at 0x40a000)
	.p2align 6 (inside t3_targetcell's chunk, after its last instruction, is fine)
	.globl t3_isautom ... t3_isautom:
	.globl t3_free ...
```
Padding nops between two routines belong to the earlier routine's chunk; that is fine for the
new routines (their literal programs are generated after the asm is frozen), never for
`t3_refine`. Iteration 3 (isautom) is developed in parallel against an ELF without
`t3_targetcell`; its proofs must be layout-generic (rule 3) so that only the Tier-C wrapper
changes when it moves behind `t3_targetcell`.

Assembly rules (from `BRIEF.md` and `A1-asm.md`): only the decoder's encodings
(`P/Track4/Decode.lean` header: no `bt r,r`, no `bsf/tzcnt/lzcnt`, no VEX, no `ptest`,
no `pmovmskb`); `jcc` only to targets inside the same chunk; out-of-chunk `jmp` by absolute
target (`jmp 0x4091b0`); statics by absolute disp32 (never RIP-relative); 64-bit index and
pointer arithmetic; no flags read after a shift by `cl`; one documented register map per loop
head; membership tests as `test mask, word` with `mask = 0x8000000000000000 >> (v & 63)`.

## 2. `t3_targetcell` (iteration 2)

Signature and contract as naugraph.c's `targetcell` (`NautyState.targetcellContract`,
`P/Track4/Lib/Target.lean`): `rdi g, rsi lab, rdx ptn, ecx level, r8d tc_level, r9d digraph
(ignored), 8(%rsp) hint, 16(%rsp) m, 24(%rsp) n` (stack ints: read the low 4 bytes, as gcc).
Stack budget: the contract reserves 200 bytes below the entry rsp, callees included; the fast
path calls nothing. naugraph.c statics (absolute): `bucket_sz 0x4303a0, bucket 0x4303a8,
workperm_sz 0x4303b0, workperm 0x4303b8, workset_sz 0x4303c0, workset 0x4303c8`.

Reference C (the asm implements exactly this; the Lean model mirrors it loop by loop):
```c
int t3_targetcell(graph *g, int *lab, int *ptn, int level, int tc_level, boolean digraph,
                  int hint, int m, int n)
{
    /* G: guard, before any memory write or callee-saved register write; same compares as
       t3_refine's (unsigned 64-bit, sign-extended n and m): on failure tail-jump to the old
       targetcell 0x4091b0 with the entry state (only rax, r10, r11 and flags written). */
    if (!(workperm_sz >= n && bucket_sz >= n + 2 && workset_sz >= m)) goto old_targetcell;
    /* H: hint */
    if (hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level)) return hint;
    /* F: deeper than tc_level: first nonsingleton cell */
    if (level > tc_level) {
        for (i = 0; i < n && ptn[i] <= level; ++i) {}
        return i == n ? 0 : i;
    }
    /* S: starts of the nonsingleton cells into workperm[0 .. nnt-1] */
    i = nnt = 0;
    while (i < n) {
        if (ptn[i] > level) { workperm[nnt++] = i; while (ptn[i] > level) ++i; }
        ++i;
    }
    if (nnt == 0) return n;
    /* I: zero the counts; cache each cell's first vertex (2 nnt <= n, so it fits) */
    for (i = 0; i < nnt; ++i) { bucket[i] = 0; workperm[nnt + i] = lab[workperm[i]]; }
    /* R: rows */
    for (v2 = 1; v2 < nnt; ++v2) {
        s = workperm[v2]; c2 = 0;
        if (ptn[s + 1] <= level) {                      /* P: two-position cell {a, b} */
            a = lab[s]; b = lab[s + 1];
            for (v1 = 0; v1 < v2; ++v1) {
                gp = g + (long)m * workperm[nnt + v1];
                d = (ISELEMENT(gp, a) != 0) != (ISELEMENT(gp, b) != 0);
                bucket[v1] += d; c2 += d;
            }
        } else {                                        /* W: window */
            wlo = whi = SETWD(lab[s]); j = s;           /* W1: word range of the cell */
            do { ++j; w = SETWD(lab[j]); if (w < wlo) wlo = w; if (w > whi) whi = w; }
            while (ptn[j] > level);
            for (w = wlo; w <= whi; ++w) workset[w] = 0;            /* W2 */
            j = s; do { ADDELEMENT(workset, lab[j]); } while (ptn[j++] > level);   /* W3 */
            for (v1 = 0; v1 < v2; ++v1) {                           /* W4 */
                gp = g + (long)m * workperm[nnt + v1]; s1 = s2 = 0;
                for (w = wlo; w <= whi; ++w) {                      /* W5 */
                    s1 |= workset[w] & gp[w]; s2 |= workset[w] & ~gp[w];
                }
                d = (s1 != 0 && s2 != 0);
                bucket[v1] += d; c2 += d;
            }
        }
        bucket[v2] = c2;           /* bucket[v2] is still 0 here: rows < v2 touch only v1 < v2' */
    }
    /* A: first greatest count */
    v1 = 0; best = bucket[0];
    for (i = 1; i < nnt; ++i) if (bucket[i] > best) { v1 = i; best = bucket[i]; }
    return workperm[v1];
}
```
Notes for the proofs: the result equals Hex's `targetcell ⟨rows⟩ labv ptnv level tcLevel hint`
because (i) `worksetOf` has no words outside `[wlo, whi]`, so the window test is the full test;
(ii) for a two-position cell the test "meets but is not contained in the row" is the XOR of the
two memberships (also when `a = b`, which `PartOk` excludes anyway); (iii) `lab[workperm[v1]]`
is cached; (iv) `bucket[v2]` is 0 before its row, and the per-row increments commute.
The asm author may reorder or unroll *inside* a loop body (e.g. branchless `setcc` for `d`,
`c2` in a register, row pointer by `imul`), but not change the loop structure or the
memory writes' values; any deviation goes in the asm handoff, and the model follows the asm.

The guard path is `t3_refine`'s pattern: `Plumb.GuardMem`, `GuardOk`, `contract_of_guard`
(`P/Track4/Fn/T3Refine/Plumb*.lean`), restated for `targetcellContract`. After the first
`refine` of a process (old refine allocates all three blocks to `n`, `m`, `n + 2`) the guard
always passes; the very first targetcell call may come before that only if refine never ran,
which the fallback covers.

### Rule-2 edits for targetcell (the plumbing agent prepares them; the lead commits)
`targetcellContract` is not parametrised by its entry (it is `ProcSpec denseImage
denseTargetcell …`), and the search reaches targetcell only through `maketargetcell`'s
function-pointer argument (`targetcellA`, `Maketargetcell.targetcellA_entry`,
`Targetcell.dense_maketargetcell_spec`, used by `Fn/Search/Firstpath/ChooseCall.lean`). The
edits: (1) `Lib/Target.lean`: `targetcellContractAt (entry : Int64) …` with
`targetcellContract := targetcellContractAt denseTargetcell` (old proofs unchanged);
(2) `Lib/NautyState.lean`: `targetcellA := 0x40a000`; (3) `Fn/Maketargetcell.lean`:
`maketargetcell_of_targetcell`'s hypothesis at `targetcellContractAt (Int64.ofInt targetcellA)`
(or the `ofBitVec` form), dropping `targetcellA_entry`; (4) a new
`dense_maketargetcell_spec` from `Track3.Targetcell.dense_t3_targetcell_spec`, used by
`ChooseCall.lean` (and the bundle's `targetcell` field at the new entry); (5)
`asm/naugraph.s`: `.quad t3_targetcell` in `dispatch_graph`. Each touched file is listed with
its exact diff in the plumbing handoff.

## 3. `t3_isautom` (iteration 3)

Contract `Dispatch.IsautomC entry …` (`P/Track4/Lib/Dispatch.lean`): `rdi g, rsi perm, edx
digraph = 0, ecx m, r8d n`; `SysV.Call 96`; no statics, no heap, no calls. Reference C (track
1's `isautomw2` with `bsr` for the bit search):
```c
boolean t3_isautom(graph *g, int *perm, boolean digraph, int m, int n)
{
    for (i = 0; i < n; ++i) {                                   /* I: rows */
        pg = g + (long)m * i; pgp = g + (long)m * perm[i];
        w = SETWD(i); x = pg[w] & (0x7fffffffffffffff >> SETBT(i));   /* the bits after i */
        for (;;) {                                              /* B: bits, then next word */
            while (x != 0) {
                b = 63 - bsr(x); x ^= 0x8000000000000000 >> b;  /* or x ^= 1 << bsr(x) */
                pj = perm[64 * w + b];
                if (!ISELEMENT(pgp, pj)) return FALSE;
            }
            if (++w == m) break;
            x = pg[w];
        }
    }
    return TRUE;
}
```
Equal to Hex's `isautom ⟨rows⟩ perm` (the set of checks is the same; the result is a Bool,
so order does not matter). Rule-2 edits: `isautomA := <new entry>`, the bundle's `isautom`
field, and every direct user of `Fn.dense_isautom_spec` at the slot's address (e.g.
`Fn/Search/Othernode/AutoProcL.lean`), found by grep; listed exactly in the handoff.

## 4. Agents and files (each writes only its own paths; handoffs in `T3/lead/handoffs/`)

| agent | task | worktree / scratch | files | handoff |
|---|---|---|---|---|
| TA | t3_targetcell asm | git worktree `~/track3-scratch/wt-ta` (branch `t3/ta`) | `T3/asm/t3.s`, `naugraph.s` slot | `TA-asm.md` |
| TM | targetcell model, tracer, model = Hex | `~/track3-scratch/tm` (+ scratch tools) | `P/Track4/Fn/T3Targetcell/{Model,Pure*}.lean` | `TM-model.md` |
| TK0 | targetcell plumbing, rule-2 edits, state/Seg statements | git worktree `~/track3-scratch/wt-tk0` (branch `t3/tk0`) + scratch | `P/Track4/Fn/T3Targetcell/{Plumb*,State*,Segs}.lean`, the rule-2 diffs | `TK0-plumbing.md` |
| IA | t3_isautom asm, model, tracer, model = Hex | git worktree `~/track3-scratch/wt-ia` (branch `t3/ia`) + scratch | `T3/asm/t3.s`, `P/Track4/Fn/T3Isautom/{Model,Pure*}.lean` | `IA-isautom.md` |

Namespaces: `Track3.Targetcell`, `Track3.Isautom`. Agents never commit to `opt/track3`
(agents in their own git worktree may commit on their own branch there); the lead merges.
Interim updates go into the agent's handoff file, never by SendMessage to `main`.
