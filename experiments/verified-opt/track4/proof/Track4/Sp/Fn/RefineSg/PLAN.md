# refine_sg (sparse chunk 060, 0x40aa40, 1555 directives): segment plan

Author spRefA. The Lean interfaces are in `Iface.lean` (builds). Generated files are
`Prog.lean`, `RipA/B/C.lean` and `Calls.lean`. The listing "index address instruction", which
every directive number below refers to, is `~/track4-scratch/spRefA/rsg.lst`. Its generators are
in `~/track4-scratch/spRefA/gen/`.

C source: `.lake/verified-opt/track4/release/nauty2_9_3/nausparse.c`, lines 647-1128. This
version has **no digraph or weights code** in refine_sg.

Model: `Hex.GraphIso.Nauty.Sparse.refineWith`/`refine` (HexGraphIso `Nauty/Sparse/Refine.lean`).
The parts are in `RefineParts.lean` (`Refinement.start/indexed/distanceStart/distance/loop/finish`,
`refineWith_parts`) and `RefineSelect.lean` (`RefineSt.position`, `selected`, `Valid.selected`).
The importable Clight models are `NautyVerified.Proofs.Sparse.Refine.Model`:

- `loopStep`/`loop_eq` (the main loop as `iterF`).
- `distStep`/`distance_eq`.
- `queueStep`/`queue_eq`.
- `indexStep`/`indexCells_eq`.
- `Same`, `loop_same`.
- `entry`, `refineWith_entry`, `entry_saturated` (the loop stops by its own test within `n` turns).

The other importable models are `.Count.Model` (splitCounts as `firstRun`/`minima`/`fragLit`/
`finishM`/`tail`), `.Trivial.Model` (splitSingleton as `markScan`/`cellT`/`partStep`/`revStep`)
and `.Nontrivial.Model`/`.Nontrivial.Scan` (splitNontrivial as `countPhase`/`countVertex`/`Fold`).
The Clight proof (`NautyVerified/Proofs/Sparse/Refine/*`, not importable) has the same pass
decomposition. Reuse its invariants: `MainLoop.LoopInv`, `Pieces.Budget`/`Budget.step`,
`State.Rep`, and `withScr` (here `withScrX`).

## Frame, arguments, registers

- **Pushes and stack.** The function pushes r15, r14, r13, r12, rbp, rbx, then does
  `sub $0x88`. The body's rsp is `r - 184` (`r` = entry rsp). The callees need
  `refineSgD - 184 = 728` bytes below it (`sortD` 720 + 8). This is item 0 of `Body`.
- **Stack args** (offsets from the body rsp):
  - `0xc0` = active (r+8)
  - `0xc8` = code (r+16)
  - `0xd0` = m (r+24, 32-bit)
  - `0xd8` = n (r+32, read 32-bit, and `movslq` at 1)
- **Entry registers.** r12 = g, r11 = lab (rsi), r14 = ptn (rdx), r15d = level (ecx),
  rbp = n (movslq), ebx = m.
- **Slots constant from directive 16 on (`FrOk`).** 0x50 = g->v, 0x58 = g->d, 0x68 = g->e,
  0x60 = numcells pointer (r8). Saved registers are at 0x88..0xb0, the return address at 0xb8.
- **Slots with mixed widths.** 0x08, 0x10, 0x28, 0x38, 0x40 and 0x48 are 8-byte slots that the
  code also stores and loads as 4 bytes. Example: 124 `mov %eax,0x28(%rsp)` with 1547
  `mov 0x28(%rsp),%r13d`; 0x10, 0x38, 0x40 and 0x48 similarly. `frameS` makes them 8-byte fields.
  - **A missing Lib lemma** (first job of the frame agent): a 4-byte store at the base of an
    8-byte `cell`/region field gives the field the value whose low 4 bytes are the stored ones,
    and a 4-byte load from an 8-byte field reads its low 4 bytes. Example:
    `(frameS r).store4 : m =⋆ R.At b ⋆ F → R.width f = 8 → m.storeInt (R.addr f) 4 v =⋆ R.At (setF b f (lo32 (b f) v)) ⋆ F`.
  - 0x24 (nactive), 0x70 and 0x74 are always 32-bit. 0x20 is never used.
- **Slot roles.**
  - 0x08 = longcode in the main loop. Before the loop it is `(long)*numcells` (125).
  - 0x28 = longcode xor 0x6b1d, or MASH(longcode, split) at a pass entry (see `PassIn`/`FinEntry`).
  - 0x24 = nactive.
- **Main-loop registers (`LoopRegs`).** r15 = lab, r12 = ptn, r11d = level.
- **Distance-phase registers (226-310).** r12 = lab, 0x18 = ptn, r8d = level, rcx = HITS,
  r15 = active, r13d = v1.
- **MASH and CLEANUP.** MASH(l,i) = `((l xor 0x6b1d) + i) and 0x7fff`. CLEANUP (`% 077777`) is
  a magic `imul 0x8001000200040009` at 693-704 and 1213-1225.

## Static work arrays (nausparse.c `.bss`, 0x4343b0, `nausparseR`)

DYNALLOC1(int, workK, workK_sz, n) for K = 1, 2, 3, 4, then PREPAREMARKS1(n) and
PREPAREMARKS2(n), which are inlined DYNALLOC1(short, vmarkK, vmarkK_sz, n).

| block | directives | free (old size ≠ 0 and < n) | zalloc call | alloc_error je |
|---|---|---|---|---|
| work1 | 20-34 | 1239-1244 (back to 26) | 29 | 34 → 1543 |
| work2 | 35-49 | 1245-1250 | 44 | 49 → 1543 |
| work3 | 50-64 | 1251-1256 | 59 | 64 → 1543 |
| work4 | 65-78 | 311-316 | 74 | 78 → 1543 |
| vmark1 | 79-96 | 1257-1261 | 90 | 94 → 1367 |
| vmark2 | 97-114 | 1262-1266 | 108 | 111 → 1367 |

- **The jumps.** The size test is `cmp %rax(sz),%rbp(n); jbe` (unsigned). `test sz; jne` goes
  to the free block.
- **Mark stamps.** A reallocated mark array also gets stamp 32000 (95-96, 112-113:
  `mov $0x7d00,…; mov …w, vmarkK_val`).
- **Allocation size.** The size is 4n, or 2n for marks. `nauty_zalloc`'s contract needs
  `sz ≤ 2^40`, which `n < 2^30` gives.
- **alloc_error (1367-1369, 1543-1545) is unreached.** `sparse_nauty_zalloc_spec`'s post gives
  `0 < p`, so the `je` after `test %rax,%rax` is not taken. Discharge it like the dense
  `pr_s23`. These are the only `alloc_error` sites. **The 0x40c1cf block (1546-1553) is also
  unreached**: 215-216 `test n; jle` is not taken because `0 < n` (`NM.n0`).
- **The old block.** `free` is a no-op (`sparse_free_spec`). The old block's `Owned` region goes
  into the heap via `Heap.absorb`.
- **Two heap definitions.** `HeapS` (SparseDispatch) and `Track4.Sp.Heap` (Sp/Lib/Heap.lean,
  used by `sparse_nauty_zalloc_spec`) are separate definitions with identical bodies (arena
  0x414140/0x414138). `HeapS = Track4.Sp.Heap` should hold by `rfl`/unfolding; prove it in the
  prologue (`Junk` too: `Track4.Junk` vs `Track4.Sp.Junk`, both `fun _ => True`).
- **After the prologue.** Every capacity is ≥ n. `Fixed.c1..mc2` hold, and so do the no-wrap
  bounds `b1..bm2`: from `DynBlock`/`MarksAt`/`HitsAt` when the block is kept, and from
  zalloc's `p + sz ≤ 2^47` when it is reallocated.
- **Contents after the prologue.**
  - A fresh block is all zeros. That gives `MarksOk.hits` (zeros < 2^31) and `MarksOk.mk*`
    (0 ≤ 0 ≤ 32000).
  - A kept block keeps its contents and bound (`HitsAt`, `MarksAt`).
  - work1, work2 and work4 are `DynBlock`s (Owned). Convert them to `CellsAt 4 p vs c` with
    arbitrary `vs`. This needs the lemma `Owned (4c) p ↔ ∃ vs, CellsAt 4 p vs c`.
  - `CellsAt.owned_sep` (Lib/Heap.lean) goes the other way, for the post.

### Changes to `NausparseAt`/`RefineSgC`

None needed. `NausparseAt snSz sn` quantifies the statics `b` existentially and pins only
`snwork`'s pair. refine_sg never touches snwork, so the post's `NausparseAt snSz sn` already
allows the reallocated work and mark blocks. `HitsAt` is kept: Clight needed `HitsOk` too. It
lets memory's HITS be the ghost `hits` of `withScrX`. The post must re-establish it. The values
written to HITS are:

- distances ≤ n (distvals);
- vertices < n (trivial pass);
- hit counts (nontrivial pass), at most the edges into one vertex from the splitting cell
  (`Nontrivial.Scan.count_le`, which is < 2^31 by `SgBounds.ndeLt`... check this: Clight bounds
  them by `Budget`/`count_le`).

**No `Junk` is needed in the post.** The old blocks go into `HeapS`. I made no edits to
SparseDispatch.lean.

## Segments (directive ranges; the `Seg*` Props are in Iface.lean)

| seg | file | entry → exits | directives |
|---|---|---|---|
| `SegPrologue` | Prologue*.lean | `sA 0` → `sA 116` (`ProOut`) | 0-115, 311-316, 1239-1266; unreached 1367-1369, 1543-1545 |
| `SegStart` | Start*.lean | 116 → 705 (`EpiIn`, queue empty) / 335 (`Head`) / 196 (`DistIn`) | 116-195, 1210-1226, 329-334 (to 335), 1232-1238 |
| `SegDist` | Dist*.lean | 196 → 335 / 692 | 196-310, 317-328, 1274-1366, 1371-1542; unreached 1546-1553 |
| `SegPick` | Pick*.lean | 335 → 692 / 770 / 443 | 335-442, 748-769, 1227-1231 |
| `SegTrivial` | Triv*.lean | 770 → 683 / 686 | 770-959 (cell loop 830-959), 960-981, 1140-1146 (sortints), 1165-1194 (RESETMARKS overflow: `memset`) |
| `SegNontrivial` | Nt*.lean | 443 → 683 / 686 (no 686 exit in the code; the disjunct is unused) | 443-680, 717-747, 982-1139, 1147-1164, 1195-1209, 1267-1273 (`L40bdd5`/`L40bde4`, targets of 1036 and 1162) |
| `SegBottom` | Bottom.lean | 683 (`PassEnd`) or 686 (`BotIn`) → 335 / 692 | 683-691 |
| `SegFinish`, `SegEpi` | Finish.lean | 692 → ret, 705 → ret | 692-716 |
| assembly | Main.lean, ../RefineSg.lean | `sparse_refine_sg_spec` | |

Statements go through `sparseProg` via `sA k = sparseProg.toExecutable.addrOf (10982 + k)`.
Each kstep proof runs on `refineSgProg` under `[WellFormedLayout refineSgProg]` with `RipX`
hypotheses. Port the dense transfer `Fn/Refine/State.lean` `xfer`, replacing chunk048 with
chunk060, 709 with 1555, and `chunk048_eq` with `RefineSg.chunk060_eq`. `RipA/B/C sgA` and
`Calls sgA` are proved by `decide +kernel` on `chunk060_layout`. The entry address needs a small
`decide` lemma: `Int64.ofInt refineSgA = sA 0`, from `chunk060_addrOf' 0` and `chunk060_start`.

### Callees (use only via `ProcSpec.call`/`call_step1`)

| callee | sites | contract |
|---|---|---|
| nauty_zalloc | 29, 44, 59, 74, 90, 108 | `Track4.Sp.Fn.sparse_nauty_zalloc_spec`/`_cells` (Sp/Fn/Calloc.lean) |
| free | 314, 1242, 1248, 1254, 1259, 1264 | `sparse_free_spec` (Sp/Fn/Free.lean) |
| nextelement | 136 | `sparse_nextelement_spec` (Sp/Fn/Nextelement.lean) |
| memset | 1173, 1188, 1203 (vmarkK, 2·vmarkK_sz bytes, value 0) | `sparse_memset_spec` |
| distvals | 211 (`g`, `lab[isplit]`, HITS, n) | spSmall's `DistvalsC` (Sp/Fn/DistvalsStmt.lean). Requirement: it may reallocate work4; refine_sg reloads work4 from `.bss` afterwards (447, 792), so a post `∃ work4' ≥ n` is fine. HITS (= work3) must come back as `distvals g lab[isplit]`, bounded. |
| sortints | 1144, 1151 (HITCELL, hitcells) | spSort's statement (Sp/Fn/SortStmt.lean) = HexGraphIso `sortCells` |
| sortindirect | 1013, 1382 (lab+v3, HITS, j-v3) | spSort's, = HexGraphIso `Sort.indirect` |

- **Budget.** With sortD = 720 and 0x78 bytes of red zone, refineSgD = 912 is exact (see
  SparseDispatch).
- **Until spSort/spSmall's files exist.** `SegDist`/`SegTrivial`/`SegNontrivial` take the
  callee contracts as Prop parameters (`SortintsSpec`, …). Instantiate them with the real
  theorems in Main.lean.

## The loops and their invariants

Model loop names are from `NautyVerified.Proofs.Sparse.Refine.Model` (M) and the Count, Trivial
and Nontrivial models (C, T, N).

**1. Active scan** (116-142). The `nextelement` loop runs over `active`. The counter is r12
(ebp = nactive, 32-bit). Invariant: after k turns, `ACTIVE[0..k) = (iterF (queueStep active) k
(#[], none-start)).1`, and `edx` is the last `nextelement` result (M `queueStep`, `queue_eq`).
The loop ends when it returns -1. A fuel argument gives at most n turns
(`SetRep`/nextelement post). Exit 143-144: nactive = 0 → 1210 (`L40bcef`): CLEANUP(longcode),
no MASH, then 705.

**2. CELLSTART** (145-174). The outer loop at `L40acda` (157) has `edx = i` (a cell start); it
uses `edi = n`, `rsi = work1`, r11 = lab, r14 = ptn and r15d = level. The inner loop
`L40acf0` (165-171) runs over the cell. Invariant: M `indexStep` on `(starts, ends, i)`. The
memory holds `starts` on [0, n). `ends` is ghost: the C has no CELLEND, and `Index.Valid`
relates the model's `cellend` to `ptn`.

**3. Distance cell scan** (226-310 and the out-of-line blocks 1274-1366, 1371-1542). The head is
`L40ade2` (226), `r13d = v1`. Invariant: M `distStep level` iterated, state `(s, v1)`.
`splitCounts level v1 true s` is inlined:
- the first run of equal HITS, `L40ae4f` (255-258) (C `firstRun`);
- the three-way insertion loop at `L40aecc` (291-310, 269-290, 1274-1291) (C `minima`; the
  `minStep` state is `(w1,v2,w2,v3,lab)` in esi, ebp/ebx, r9d, …);
- the fragment install and `sortindirect` (1292-1401);
- the extra-fragment loop `L40bfee` (1411-1473) with the inner run `L40c085`;
- `bigpos` (1474-1506).

Follow C `fragLit`/`finishM`/`tail` (Count/Model.lean). gcc emits this splitCounts copy
(distance = true) separately from the nontrivial one (distance = false).

**4. Main loop** (rotated). The head is 335; the bottom test is 683-691 (`nactive ≠ 0` → 335).
`*numcells < n` is tested at the head (336-337 → 1227 → 692). Invariant (Clight
`MainLoop.LoopInv`): `∃ t, Head … t ∧ StI t ∧ Same fin (iterF (loopStep g level) F t)`. Induct on
F (dense `mn_loop`). F starts at n by `entry_saturated` and M `loop_eq`. A pass's result is
related back by `withScrX_same : Same t (withScrX t w3)` and `loop_same` (needs `Valid` of
both). Proofs:
- `Valid.selected` (HexGraphIso) and Clight `Budget.step` re-establish `StI` after a pass.
- `longcode < 2^15` after any MASH. Before the first one it is ≤ n.

**5. Pick** (336-442, 748-769). The first-ten scan is unrolled 10× (343-417). Each probe `i`
checks `ptn[ACTIVE[i]] ≤ level` (jge → 750 `L40b5e6` with rcx = &ACTIVE[i], edx = ACTIVE[i],
rbp = 4·ACTIVE[i]) or `i+1 ≥ nactive` (jle → 418 `L40b0df`, the last entry). That is
`RefineSt.position` by cases on `min size 10`.
- Path 418-442: `--nactive`, DELELEMENT, MASH into 0x28, `movzwl vmark1_val`, then
  `ptn[isplit] ≤ level` → 770 (trivial), else 443 (nontrivial).
- Path 750-769: `ACTIVE[i] = ACTIVE[--nactive]`, DELELEMENT, MASH, `movzwl vmark1_val`, then
  770 (trivial).

Model: `preSplit (position level st) st` (Iface). DELELEMENT reads `bit[]` at 0x411aa0 (RomInv).

**6. Trivial pass** (770-959).
- RESETMARKS1 (770-774; overflow `L40bc72` 1180-1194: `memset(vmark1, 0, 2·sz)`, stamp 1) and
  RESETMARKS2 (775-780, overflow 1165-1179). With marks ≤ stamp, after `stamp+1` no mark equals
  the new stamp. That is the model's fresh `marks = 0, stamp = 0 → 1` of `withScrX`.
- The neighbour scan `L40b6e0` (804-821) runs over `e[v[split] .. +d[split])`. di = 0 → 791
  → 686 (`L40b505`), with 0x8 = MASH(lc', 0) and 0x28 = lc'. The Iface handles this exit:
  `SegTrivial`/`SegNontrivial` end at 683 (`PassEnd`) or 686 (`BotIn`), and `SegBottom`
  starts from either.
- T `markScan` and `markStep`; MARK2 every neighbour. HITCELL gets each new cell start.
- hitcells > 1 → sortints (1140-1146).
- hitcells = 0 → 829 `jne 40b4f5` (681 → 683).
- The cell loop `L40b760` (836-959) splits each hit cell:
  - T `cellT`;
  - the `partStep` loop `L40b795`/`L40b7a3` (849-873);
  - the reversed copy `L40b830` (892-899, T `revStep`);
  - install (900-952, ADDELEMENT/`ACTIVE[nactive++]`).

**7. Nontrivial pass** (443-680).
- RESETMARKS1 (443-445, overflow `L40bcb0` 1195-1209).
- The count scan: outer loop `L40b198` (456-509) over the cell's vertices, inner loop `L40b1e5`
  (472-502). On a first touch it clears the hit cell's HITS (`L40b220` 494-499). N
  `countVertex`/`countEdge`; the bound is N `count_le`.
- hitcells > 1 → sortints (1147-1153). hitcells = 0 → 518 `jne 40b4fa` (683, rax = 0x8).
- The cell loop `L40b2a0` (525-678) runs `splitCounts level first false` (C):
  - firstRun 548-557;
  - the minima loop `L40b39b` (591-613, 569-585, 717-735);
  - install 615-672 (incl. 982-997);
  - sortindirect + tail 998-1139;
  - bigpos 1104-1135.

**8. Finish** (692-716). `MASH(longcode, *numcells)`, CLEANUP, store at `*code`, then the
epilogue. The `nactive == 0` exit (1210-1226) is CLEANUP without MASH, then 705.

## Assembly (Main.lean)

Follow dense `Fn/Refine/Main.lean`: `mn_loop` (induction on fuel), `mn_run`, `mn_contract`.
1. Compose `SegPrologue` → `SegStart`.
2. Take the three exits:
   - empty queue: `refineWith` returns `cleanup longcode`, and `refineWith_parts`'s empty branch
     matches;
   - no distance split: `entry` = `indexed`;
   - distance split: `entry` = `distance (distanceStart …)`.
3. The loop gives `Same fin (iterF (loopStep g level) n (entry …))`. Then
   `refineWith_entry` gives `Sparse.refine … = Refinement.finish (iterF …)` (fresh scratch:
   `Sparse.refine = refineWith … (.fresh n)`).
4. Final memory: convert `Body` back to `RefineMemS … r.lab r.ptn r.active r.numcells snSz sn ⋆
   cell 4 pcode r.longcode ⋆ HeapS ⋆ R`:
   - CELLSTART/ACTIVE/HITCELL → `DynBlock` (`CellsAt.owned_sep`);
   - HITS → `HitsAt` (MarksOk.hits);
   - marks + stamps → `MarksAt`;
   - `b` with `b .snwork* = snSz, sn` → `NausparseAt`.

## Unreached branches (each discharged from facts in force, never assumed)

| site | guard | discharge |
|---|---|---|
| 34, 49, 64, 78 `je 40c1c5` (alloc_error) | rax = 0 after zalloc | zalloc post `0 < p` |
| 94, 111 `je 40bf42` (alloc_error) | rax = 0 | same |
| 216 `jle 40c1cf` | n ≤ 0 | `NM.n0` |

All other branches are reachable data-dependent control flow. The `free` paths are reachable
whenever an earlier call left a smaller nonzero block. In this version there is no digraph or
weights path in refine_sg at all.

## Status (spRefA)

- Builds: `Prog.lean` (`refineSgProg`, `chunk060_eq` by `decide`, 10 s) and `Iface.lean`.
  `RipA/B/C.lean` and `Calls.lean` are generated (see the report for their build status).
- No segment is proved yet. The next agent should start with the infrastructure, in a new
  `Base.lean`:
  - `xfer`;
  - `Body` focus/load/store lemmas (copy dense `Fn/Refine/Base.lean`'s pattern over the 20
    items);
  - the 4-in-8 frame lemma;
  - `HeapS = Sp.Heap`;
  - `Owned ↔ ∃ CellsAt`.

  Then `SegEpi`/`SegFinish` (small), `SegBottom`, and then the prologue.

## Status (spRefB, 2026-12-13)

All files below build with no `sorry`; axioms of the segment theorems are propext,
Classical.choice, Quot.sound only.

| file | contents | status |
|---|---|---|
| `Addr.lean` | `sgA` (moved here from RipA), `szs` (1555 sizes), `sgA_eq`, tactic `sgaval` (dense `Fn/Nauty/Addr.lean` pattern) | builds (3 s) |
| `RipA/B/C.lean`, `Calls.lean` | now proved by `constructor <;> sgaval` (the old `decide +kernel` took > 30 min on RipA); no split needed | build (seconds) |
| `Base.lean` | `AddrOk`, `xfer`, `sA_zero` | builds |
| `Body.lean` | `owned_iff_cells`, `cells_of_owned_sep`; `lo32`, `cell8_load4`/`cell8_store4`, `region_load4`/`region_store4` (4-byte access to an 8-byte cell/field); `frameS_of_owned`, `owned_of_frameS`, `reserve912`; `body_focus`, `rest_*`, `*_load`, `*_store` for all 20 items, incl. `fr_load4`/`fr_store4` | builds |
| `Callees.lean` | `DistvalsSpec`, `SortintsSpec`, `SortindirectSpec`: the published contracts (`DistvalsC`, `SortintsC`, `SortindirectC`) at every argument. Prove `SegDist DistvalsSpec SortindirectSpec`, `SegTrivial SortintsSpec`, `SegNontrivial SortintsSpec SortindirectSpec`. | builds |
| `Epi.lean` | `FinM`, `code_load`, `fin_store`, `finM_*`, `at_eq`, macro `sfaddr`; `epi_prog`, **`segEpi : SegEpi`** | builds |
| `Finish.lean` | MASH/CLEANUP arithmetic (`sg_mash_bits` needs only the low 32 bits of `rax`), `finish_prog` (692-704, then `epi_prog`), **`segFinish : SegFinish`** | builds |
| `Bottom.lean` | `BotOut`, `frOk_s28`, `rep_s28`, `bot686_prog`, `bot683_prog`, **`segBottom : SegBottom`** | builds |
| `ProEntry.lean` | prologue part 1: `pro_frame_intro` (Reserve 912 → callees' stack ⋆ frame), `pro_push` (0-10 → `ProPush` at 11), `pro_args` (11-19 → `ProArgs` at 20: frame slots 0x50/0x58/0x60/0x68, `rbp = n`, `ebx = m`) | builds |
| `SegPrologue` (rest), `SegStart`, `SegDist`, `SegPick`, `SegTrivial`, `SegNontrivial`, Main | | not started |

Notes for the next agents:
- `Iface.lean` is unchanged. `FinEntry.ncLe` follows from `StI.budget` and
  `Hex.GraphIso.Nauty.bcount_le` (see `bot686_prog`).
- Every program-point predicate carries `RomInv` (`Mach.rom`); keep it across stores with
  `hrom.2.store hF (Int.toBytes_length _ _) v` (`Track4.Absent.store`) on the load form `hF`.
- Address goals: `kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt D) = D#64 from rfl]` then
  `bv_omega` or `rfl` (write `<;> bv_omega` when `rw` may already close it).
- Reads leave a `require_read_access` effect goal: `simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]` (writes: `..._write_access`).
- Prologue continuation (directives 20-115 and the free blocks 311-316, 1239-1266): follow the
  dense `Fn/Refine/Prologue{0,1,2,Call,Mem}.lean` structure (`pr_B`/`pr_K` states, one block
  lemma per `DYNALLOC1`, calls composed in the process with `call_proc`). Start from
  `ProArgs t L n M X s` at `addrOf 20`; `X` holds `Owned 728 ⋆ RetCell ⋆ StackArgs ⋆ SgAt ⋆
  RefineMemS's other parts`. Around each call `r11` is spilled to slot 0x08 (27/30, 42/45, …)
  and the call's return address goes at `r - 192`: the callee's region is `Owned 720 (r - 912)`
  below it (zalloc needs 24 + 8 bytes, `free` 8). The six blocks differ only in the static
  field pair, the element size (4 or 2) and, for the marks, the `0x7d00` stamp store; write one
  generic block lemma parameterised by the `NausparseF` pair if `kstep` allows it.

## Status (spRefC, 2026-12-13)

**Interface change (approved by the lead).** Every callee contract is a `ProcSpec` on
`sparseImage` (`nauty_zalloc` reaches `mmap`), so the segments that call are now stated in the
process, in continuation form (dense `Fn/Refine/State.lean` pattern): `SegPrologue`, `SegStart`,
`SegDist`, `SegTrivial`, `SegNontrivial` take `(os : OS) (Q : Proc → Prop)`, one continuation
hypothesis per exit (each `Eventually (Proc.step sparseImage) Q ⟨⟨s', sA k⟩, os, none⟩`), and
conclude `Eventually (Proc.step sparseImage) Q ⟨⟨s, sA entry⟩, os, none⟩`. `SegPick`,
`SegBottom`, `SegFinish`, `SegEpi` are unchanged (no calls; lift them with `pro_lift`).
`Fixed.szs` now excludes `snwork`'s pair (the caller's, unconstrained by `RPre`).
`ProEntry.lean`: `ProPush`/`ProArgs` gained `rsi : s.regs.rsi = t.regs.rsi` (directive 1241
spills `rsi`, not `r11`).

Prologue files (the six `DYNALLOC1`s; `Pro6` is the last block):

| file | contents | status |
|---|---|---|
| `Pro0.lean` | `PM`/`CM` memory, `PB`/`PK` states, `PRegs`, `FrC`, `S08`; `pro_lift` (segment in the process, keeps `RomInv`), `pro_zal`, `pro_fre` (the calls); `pb_mem`, `heap_fresh`, `zeros_dyn`, `zeros_hits`; call targets `tZ29..tZ108`, `tF314`, `tF1242..tF1264` | builds |
| `Pro1.lean` | work1 (20-34, 1239-1244): `w1_z`, `w1_f`, `w1_r`, `w1_t`, `st_w1` (process); `reg_of_slot` | builds |
| `Pro2/3/4.lean` | work2/3/4, generated from Pro1 by `~/track4-scratch/spRefC/gen/mkblk.py` (work3 uses `HitsAt`; work4's free block is 311-316) | Pro2, Pro3 check clean (`lake env lean`); Pro4 not yet checked |
| `Pro5.lean` | vmark1 (79-97, 1257-1261): skeleton from `gen/mkmk.py`, hand-patched: extra `rdi` load (81), `lea (%rbp,%rbp)`, stamp store (95-96) via `pm_own2`/`store2_at`/`pm_cell2`; `marks_open`/`marks_close` | see handoff |
| `Pro6.lean` | vmark2 (97-115, 1262-1266): from `gen/mkmk2.py`, `m2_r` hand-written (store, test, je, `mov $0x7d00,%r11d`, stamp, restore `r11`) | not yet checked |
| `Pro.lean` | the assembly `segPrologue : SegPrologue` | not started (plan in the handoff) |

## Status (spRefDist, 2026-12-13): `SegDist`

**Interface change (approved by the lead).** `DistIn` gained `rdx` (= `ACTIVE[0]`, the
`DELELEMENT` bit index at 197/204), `rbx` (`ebx = n`, distvals' 4th argument via 198), `g`
(`r12 = g`, distvals' 1st argument via 202) and `s30` (slot `0x30` = `ACTIVE`, read at 1321, 1428
and 1489). StartA/B/C carry and supply them (`S145.r12`, `CsC.r12`).

| file | contents | status |
|---|---|---|
| `DistDefs.lean` | `DM` (the pass's machine/memory relation), `LH` (head 226/229), `C238`, `CellSeg` (one nontrivial cell, 238 → 226), `dist_qle`, `dist_budget` | builds |
| `DistH.lean` | `dh_226` (bound test), `dh_229` (singleton → 226 / cell → 238), `DM.setfr`, `LH.congr` | builds |
| `DistX.lean` | `dx_317` (317-328 → 692 `FinEntry` / 335 `Head` via `g_329`) | builds |
| `DistLoop.lean` | `dl_body`, `dl_loop` (the loop, induction on `n - first`), `EntrySeg`, `segDist_of : EntrySeg → CellSeg → SegDist …` | builds |
| `DistE*.lean` (196-223, distvals call), `DistC*.lean` (`CellSeg`: 238-310, 1274-1366, 1371-1542) | | not started |

## Status (spRefNt2, 2026-12-13): SegNontrivial, in progress

Files `Nt*.lean`, in order:
- `NtReset` (spRefNt's file). It now carries `s40` in `NtR`/`NtOv`/`MsK`.
- `NtRst` (`nr_b`, 1195-1203) builds.
- `NtRstB` (`NtMR`, `nr_c`, 1204-1209) is WIP.
- `NtRstP` (`nr_ms`, the `memset` call; `nt_reset`, 443 to 446 in the process) is unchecked.
- `NtCPure` builds: `CRel` relates the machine's HITS/HITCELL/vmark1 to the count state `(marks, hits, touched)` of
  `withScrX st W`. It also has the update lemmas, `countTo`, `clearTo`, and `countEdge` unfolded.
- `NtSg` builds: loads from the graph's v/d/e arrays.
- `NtCount` builds: the count-phase states `NC`/`OH`/`IH`/`OT` and `nc_setup` (446-455).
- `NtCntA` (`oh_body`, 456-470) is WIP.

Remaining: the neighbour step (478-504), the clear loop (494-502), the outer tail (505-509), the hit count
and `sortints` (510-518, 1147-1153), the cell loop (519-682, 717-747, 982-1139, 1154-1164, 1267-1273), and the
assembly `segNontrivial`. See HANDOFF-sp-refine.txt (spRefNt2) for the per-lemma plan.

## Status (spNtA, 2026-12-13): SegNontrivial, reset and count phase

- Built, no sorry: `NtRstB` (`nr_c`), `NtRstP` (`nr_ms`, `nt_reset` 443 → 446), `NtCntA` (`oh_body` 456 → 505/478),
  `NtMid` (the interface at 519: `NtMid`, `SegNtCells`, `ntS_split`; stable), `NtCntP` (pure: `CInv`, the
  count phase's ghost invariant, CountScan plus hits below `2^31`; `cinv_init/step/next`; `split_cell`),
  `NtCntS` (the states `IK` 474, `IJ` 472, `Fr`, `IM` 488, `CL` 494; `NC.congr`, `NC.store`).
- WIP: `NtCntB` (`ih_a`, 478-487), `NtCntC` (`ik_step`, 474-477 and 503-504).
- Remaining: `ih_m` (488-493), `cl_step` (494-502), `ij_step` (472), `ot_step` (505-509), the hit count
  (510-518), `sortints` (1147-1153), the process-level loops, and `nt_front` (443 → `NtMid` at 519 or
  `PassEnd` at 683). The splitter's cell needs `PassIn.start` (`split = 0 ∨ ptn[split-1] ≤ level`), which the
  lead approved adding. See HANDOFF-sp-refine.txt (spNtA) for the per-lemma plan.

## Status (spRefTriv, 2026-12-13): SegTrivial

- `segTrivial_of : CellLoopOk → SegTrivial SortintsSpec` (`TrivZ`) builds with no sorry; its axioms are
  propext, Classical.choice and Quot.sound. It composes:
  - `tr_a` / `tr_b` (`TrivA`): the stamps, 770-780.
  - The `memset` overflows: `ov1_*` / `tr_ms1` (`TrivOv`, 1180-1194) and `ov2_*` / `tr_ms2` (`TrivOv2`, 1165-1179).
  - `tb_a` (`TrivB`): the degree-0 exit, 781-791 → 686 `BotIn`.
  - `tb_b` (`TrivB2`): 792-803.
  - The scan: `ts_a` (`TrivC`), `ts_m` / `ts_q` (`TrivC2`) and `ts_loop` (`TrivD`), 804-821.
  - `te_a` / `te_b` (`TrivE`): 822-829. No touched cell → 683 `PassEnd`.
  - `te_sort` (`TrivF`): `sortints`, 1140-1146.
- The model (`TrivPure`, `TrivE.te_ss`): the pass result is `cellFold level 1 (sortCells touched) (tInit …)`.
- DONE: `CellLoopOk` is `cellLoopOk` (`TrivLZ`). Its pieces:
  - `TrivLA`-`TrivLI`, by spRefCell: the head, the partition loop, its exits, the loop bottom.
  - `TrivLR*`, by spTrivR: `tl_883`, the write-back and the bookkeeping (883-971).
- `segTrivial : SegTrivial SortintsSpec` (`TrivSeg`) builds with no sorry; its axioms are propext,
  Classical.choice and Quot.sound.
