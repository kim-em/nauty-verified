# Sparse track-4 design (spDesign, 2026-12-13)

Goal: `Track4.Final.sparse_elf_correct : SparseCorrect sparseImage sparseStackNeed` (Statement.lean),
with `SparseEncodes`/`expectedSparse` from `NautyVerified/Statement/SparseExpected.lean`, i.e.
`sparseOutput (Nauty.Sparse.runColored G)`.

Companion Lean file: `proof/Track4/Lib/SparseDispatch.lean` (namespace `Track4.SparseDispatch`,
**builds**, statements only). It fixes the sparse memory predicates and every `dispatch_sparse`
contract. Later agents should code against it and change it only through the lead.

## 0. Measured facts

- **Chunk numbers are unchanged.** In `Track4.Sparse.Chunks`, chunks `000`–`043` are the same
  functions as in `Track4.Dense.Chunks` (main 000, nv_write 002 … othernode0 019,
  firstpathnode0 020, nauty 025, nextelement 027, maketargetcell 033, doref 042,
  nautil_freedyn 043). Instruction indices inside a chunk are also unchanged, because the code
  is byte-identical. Only these differ: main (000; new code), and the sparse-only chunks
  044 sortindirect, 045 sortints, 046 sortweights, 047 nausparse_freedyn, 048 updatecan_sg,
  049 init_sg, 050 cheapautom_sg, 051 nausparse_check, 052 targetcell_sg, 053 isautom_sg,
  054 testcanlab_sg, 055 aresame_sg, 056 comparelab_tr, 057 testcanlab_tr, 058 updatecan_tr,
  059 distvals, 060 refine_sg, 061 sortlists_sg, 062 cleanup_sg, 063–068 (put_sg … adjacencies_sg),
  069 sparsenauty. The schreier chunks moved from 054–076 to 070–092.
  The dense chunk names 044–053 (isautom … densenauty) mean other functions in sparse.
- **Address shifts, from nm of both ELFs:**
  - Every shared text symbol moves by +0x50 (\_start +0x51). main does not shift; it is new code.
  - nauty.c's and nautil.c's `.bss`, freestanding/harness `.bss` (arena 0x414140, arena_end
    0x414138, stdout 0x414128, inbuf/outbuf…), and dispatch: +0x4020.
  - options.1: +0x4000 (0x414000). `.rodata` strings: +0x4000.
  - `.rodata` tables:
    - nauty.c `bit` 0x40d740 → 0x411620.
    - nautil.c `bit` 0x40d9a0 → 0x411880.
    - nauty's SSE constants `nautyRoA` 0x40d030 → 0x411030.
    - `nautyOneA` 0x40d948 → 0x411828.
    - firstpathnode0's mask 0x40d940 → 0x411820.
    - naugraph.c's `bit` (0x40dba0) is gone. nausparse.c's `bit` is at 0x411aa0 and only
      refine_sg reads it.
  - The statics are contiguous from 0x4341a0, 0x280 bytes:
    - nauty.c: 0x1fc bytes.
    - nautil.c: 0x14 bytes at 0x43439c.
    - nausparse.c: 0x70 bytes at 0x4343b0 (snwork_sz, snwork, work4_sz, work4 … vmark1_sz, vmark1).
  - `vmark2_val`/`vmark1_val` are in **.data** (0x414080/0x414082) and start at 32000.
- `dispatch_sparse` @0x4140a0 = {0x409a80 isautom_sg, 0x409ca0 testcanlab_sg, 0x409200
  updatecan_sg, 0x40aa40 refine_sg, 0x40aa40, 0x409530 cheapautom_sg, 0x409610 targetcell_sg,
  0x4090e0 nausparse_freedyn, 0x4095b0 nausparse_check, 0x409420 init_sg, 0}. This was checked
  with `objdump -s`.
- **Model dependence of the dense proofs.** "Rep-specific" means the file mentions
  `GraphAt|CanongAt|NaugraphAt|WorkAt|rowsOf|ctx.g|hexNode|ctxOf|denseNodeOk` or dense-only
  `Hex.GraphIso.Nauty.{visit,classify,chooseTarget,child,recover,afterSweep,maketargetcell,refine,isautom,testcanlab,updatecan,targetcell,node,sweep}`.

  | dir | files | rep-specific files (lines) | ProcSpec.call files | kstep-only | other glue | pure model |
  |---|---|---|---|---|---|---|
  | Fn/Search (40.5k) | 188 | 73 (724 hit lines) | 22 (4.7k) | 85 (22.8k) | 51 (7.5k) | 30 (5.6k) |
  | Fn/Nauty (13.6k) | 54 | 6 (35) | 1 | 27 (10.3k) | 16 | 10 |
  | Fn/Harness (11.1k) | 33 | 9 (61) | 8 | 13 | 10 | 2 |

  - The hits are concentrated in a few files: BodyOther 86, ChildN 60, BodyOtherPure 56, Body 52,
    Leaf721P 38, Vertex 36, Loop 27, BodyPure 26, then ≤ 17 each.
  - The other 115 Search files see the model only through the types `Ctx n`/`Search n` and the
    κ-polymorphic HexGraphIso operations (`leafExit`, `scatter`, `pushAuto`, `compareCodes`,
    `firstterminal`, `cheapCheck`, `recoverLevels`, …), which the sparse policy shares.
    Example: Othernode/Compare.lean is pure frame/kstep.
  - **But** segment files open `NautyStatics` with focus lemmas that expose `GraphAt S.g S.M S.gw
    ctx.g`/`NaugraphAt` by name when calling a leaf (for example Firstpath/Loop1 `nx0_proc`).
  - 374 hex literals in Fn/Search. Most are `c19aNNN`-style `addrOf` values in the `Rip*.lean` /
    `*Addr*.lean` decide files.
  - The search uses dense leaf specs directly as well as the bundle:
    - `dense_isautom_spec` in AutoProcL, `dense_cheapautom_spec` ×4, `dense_updatecan_spec` ×2,
      `dense_testcanlab_spec`, `dense_maketargetcell_spec`, `dense_doref_spec`.
    - Plus shared leaves (nextelement ×6, breakout, shortprune, longprune, orbjoin, fmperm, fmptn,
      nauty_zalloc_cells).
- doref is a pass-through of the refine contract: 21 model lines in Fn/Doref*. maketargetcell is
  a pass-through of the targetcell contract: 45 model lines.

## 1. Port strategy: recommend (P) plus a sparse model layer with the dense names

Full generalization (G) of the proofs is not feasible:
- Every kstep proof runs over a concrete decoded chunk (`chunk019.toExecutable`, its layout and
  its absolute jump targets).
- The two L0s are different concrete terms, so each segment must be re-elaborated against
  `Track4.Sparse.chunkNNN` anyway.
- Generalizing the *statements* over an address/rep record would mean editing ~200 committed dense
  files and re-checking the dense theorem, for no gain.

(P) is cheap because chunk numbers and indices are identical and the model is opaque in most
segments.

**Plan (P').**
1. **Script `gen/port_sparse.py`** (new, one agent). It copies a dense file to
   `Track4/Sp/<same path>` and applies these rewrites:
   - Module/namespace prefix: `Track4.X` → `Track4.Sp.X`. This applies to every Track4 module
     except the image-generic ones: Proc, Elf, Decode, Statement, Contract, Lift, Chunk, Placed,
     Mem, Syscall, Lib/Cells, Lib/NautyStateRegion, Lib/Canon.
   - `Track4.Dense` → `Track4.Sparse`, `denseImage` → `sparseImage`, `denseProg` → `sparseProg`,
     `dense_` → `sparse_`, `\bdense([A-Z])` → `sparse\1`.
   - Hex literals through a table built from the two nm files:
     - text in [0x401000, 0x40d580) +0x50;
     - nauty/nautil/harness bss [0x410100, 0x430390) +0x4020;
     - options/.data [0x410000, 0x410100) +0x4000 (except dispatch 0x410080 → 0x4140a0 and
       stdout/stderr/stdin +0x4020);
     - rodata per symbol (list above);
     - anything else is an error.
   - It must refuse a file that names chunk044–053 or a naugraph symbol. Those files are on the
     hand list.
   - The `Rip*.lean`/`*Addr.lean` `decide +kernel` files are **regenerated** by the script from
     `sparse.dis`, not rewritten. Keep ≤ 15 lemmas per file (kernel time).
2. **Sparse model layer, same names (hand-written, 1–2 agents).** Copy
   `Lib/{Heap,IO,RomInv,Memset,Nauty,NautyState,NautyStateSpec,NautyTop,Refine,Target}.lean` to
   `Track4/Sp/Lib/…` with the script. Then hand-change the following, keeping every lemma name and
   argument order so the copied segments elaborate:
   - **`SLoc`:**
     - Replace `gw` by `gl : SgLoc`.
     - Add `cl : SgLoc`, the canonical store's arrays.
     - `ws`/`capD` become snwork's pair.
     - Drop `canongLt`; it moves into `CanonSgAt`.
   - `ArraysAt S G st` uses `SgAt S.g S.gl G` and `CanonSgAt S.canong S.cl st.canong.toRows st.samerows`.
   - `WorkAt S = NausparseAt S.capD (ptr S.ws) ⋆ NautilAt`.
   - **`bssOf`:**
     - `.dIsautom => isautomSgA` … `.dRefine => refineSgA` and `.dRefine1 => refineSgA`.
       `SLoc.refineFn` becomes the constant `refineSgA`.
     - `.dFreedyn => nausparseFreedynA`, `.dCheck => nausparseCheckA`.
     - **`.dInit => initSgA`**, `.userautomproc => emitGeneratorSA`.
   - `NautyStatics S G st pre nsp chain` with `G : Hex.SparseGraph n` (the role of `ctx`) and
     `st : Sparse.State n` (the role of `Search n`).
   - `SInvS st` = `SInv`'s fields + `StoreOk` (`st.canong.offsets.size = n+1 ∧
     st.canong.neighbors.size = nde`) + `Scratch.Bounded n st.canong.scratch`.
   - Prove `NautyStatics_same : Same s t → … = …`. The machine predicate reads nothing that
     `Same` (Clight Policy.lean: equal up to the carried store, with equal rows, and `order`)
     does not keep.
   - Copy the CompCert-free Clight pieces verbatim into `Track4/Sp/Link.lean`:
     - `Same`, `chooseTargetG`/`mtcOf`;
     - `sparseLink`'s `visit_same`, `target_eq`, `target_same`, `child_same`, `recover_same`,
       and the `Inv` lemmas (Proofs/Search/Node/Policy.lean, Proofs/Dispatch/Sparse/Link.lean,
       ~400 lines);
     - `sparseNodeOk_init`.
3. **Shared leaves (script only, 1 agent):**
   - memset, calloc/nauty_zalloc(\_cells), malloc, free, exit, nextelement, orbjoin, shortprune,
     longprune, breakout, fmperm, fmptn, nv_read, nv_write, IOInit, EmitGenerator, nautil_check,
     nautil_freedyn, nauty_check, nauty_freedyn, KStep, NextelementProg.
   - About 18k lines in total. These are model-free; expect only literal/rip fixes.
   - Not needed: memcpy, permset (unreachable in sparse).
4. **Pass-through leaves, generalized while porting (1 agent):**
   - **doref:** state its contract over an arbitrary refine contract footprint:
     `Pin Pout : Mem 64 → Prop`, `code : Int`, and `hrp : ∀ R' ra', ProcSpec img rp ra'
     (Call d (StackArgs ⋆ (Pin ⋆ Owned 4 pcode ⋆ R')) ∧ regs) (Ret d (StackArgs ⋆ (Pout ⋆
     cell 4 pcode code ⋆ R')))`. Instantiate it with `RefineSgC`.
   - **maketargetcell:** take the targetcell contract as a hypothesis with result `i` and post
     `mtcOf n labv ptnv level i`. Instantiate it with `TargetcellSgC`. Its 312-byte budget still
     covers it: 112 + `targetcellSgD` (152) = 264.
5. **Search (3–5 agents):**
   - Script-copy all 188 files.
   - Hand-fix the 73 rep-specific files, mostly the 15 listed above.
   - The pure files (`*Pure.lean`, `SInv.lean`, Spec.lean) are rewritten against
     `Generic.node`/`Generic.sweep` at `Sparse.policy` (`hexNodeS`). Dense unfolds the direct
     `Hex.GraphIso.Nauty.node`; sparse unfolds `Generic.nodeStep` with the policy fields.
   - Call sites:
     - Change `hDB.*` (DispatchBundle) and the direct `dense_{isautom,testcanlab,updatecan,cheapautom}_spec`
       uses to the `SparseDispatchBundle` fields.
     - Re-split the reserves where the sparse budgets are larger: isautom 96→152, testcanlab
       144→184, updatecan 128→152. All still fit under `nodeK`.
     - doref's budget: `176 + refineSgD` at 240 down, so 1328 < `nodeK 912` = 1936.
6. **nauty() (1–2 agents):**
   - Script-copy Fn/Nauty.
   - New: the **`init` call is reached** (`dInit = initSgA ≠ 0`). Add a segment from the
     `test rax; je` after loading `dispatch.init`, then `call *%rax` with 5 stack args, then
     `initstatus = 0`. Use `InitSgC`.
   - `g == NULL → g = g_arg` and `canong == NULL → canong = canong_arg` hold because `init_sg`
     never writes `*gout`/`*hout`.
   - The check, freedyn (n ≥ 320) and final updatecan become the sparse contracts.
   - `nautyContractS` (§4).
7. **Harness (3–5 agents):**
   - `sparse_main` is new code (1025 bytes, frame 6 pushes + 0x148). Use MainA..W3 as templates.
   - `sparsenauty` is new (431 bytes, §4).
   - `_start`/`nv_start`/Top.lean are script-copied.
8. **Final (1 agent):** `Final/Sparse.lean`, check_trust.

**Estimate.** About 25–32 agent sessions:
- script and model layer: 3;
- leaves: 2;
- new nausparse callees: 12–15 (refine_sg alone 5–7);
- search: 3–5;
- nauty: 1–2;
- harness: 4–5;
- final: 1.

The first step is a **spike**: script-port `breakout` and then `othernode0`'s Compare.lean +
Rip.lean, before committing to the script.

## 2. The sparse statics/state predicates (in SparseDispatch.lean)

- **`NausparseAt snSz sn`** replaces `NaugraphAt dnSz dn`. It is `∃ b : NausparseF → Int`,
  `b .snworkSz = snSz ∧ b .snwork = sn ∧` the following:
  - `nausparseR.At b`;
  - `MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1)`;
  - `MarksAt vmark2ValA …`;
  - `DynBlock 4` for work1, work2 and work4;
  - `HitsAt` for work3.

  Which contents persist between dispatch calls and matter:
  - **vmark1/vmark2 and their stamps persist and matter.** `MarksAt` says stamp ∈ [1, 32000] and
    every mark ∈ [0, stamp]. This bound is what makes `RESETMARKS` correct across calls (stale
    marks are never equal to the incremented stamp; at overflow the array is cleared).
    `preparemarks` resets the stamp to 32000 when it reallocates. The stamps live in .data, so
    the entry state must provide `cell 2 0x414080 32000 ⋆ cell 2 0x414082 32000` from the loaded
    image. This is a new `EntryState` fact; dense had only `.bss` zeros.
  - **work3 = HITS:** contents persist and must stay `int`-range naturals. This is Clight's
    `HitsOk`, which Clight needed for refine_sg.
  - work1/work2/work4 are written before they are read in every call, so their contents are
    irrelevant (`DynBlock`).
  - snwork's pair is the workspace. Its block is `AutosAt S.ws S.M S.capD` in `ArraysAt`, as
    dnwork is in dense.
  - **HexGraphIso's `Scratch`** (cellstart, cellend, indexed, hits, marks, vmarks, stamp) has
    **no memory counterpart**. It is a ghost cache in `st.canong.scratch`. It appears only as
    `Scratch.Bounded` in `SInvS`/`sparseNodeOk` and as `Scratch.Valid` (TargetOk) in the
    visit→chooseTarget step. `NautyVerified.Spec.refineWith_refine` (importable) and HexGraphIso's
    `maketargetCached_eq` turn the cached policy steps into the fresh `Sparse.refine`/`Sparse.maketargetcell`
    that the C computes.
- **`SgAt sg L G`** (G : `Hex.SparseGraph n`) replaces `GraphAt g M gw rows`. It describes the
  80-byte `sparsegraph` struct:

  | field | offset | contents |
  |---|---|---|
  | nde | 0 | |
  | v | 8 | `L.v` |
  | nv | 16 | `n` |
  | pad | 20 | owned |
  | d | 24 | `L.d` |
  | e | 32 | `L.e` |
  | w | 40 | NULL |
  | lens | 48..80 | owned |

  The arrays hold `v[i] = G.offsets[i]` (size_t), `d[i] = degree i` and `e[j] = neighbor j`
  (`nde` entries; with nde = 0 nothing is read). `SgBounds` gives no-wrap of the struct and the
  three arrays, `n < 2^30` and `4·nde ≤ 2^40` (calloc's limit, for init_sg).
  - Loops: `Hex.SparseGraph` is loopless, so sparsenauty's self-loop scan keeps
    `options.digraph = 0`.
- **`CanonSgAt c L R sr`** (R : `Sparse.Rows n`) replaces `CanongAt c M rows sr`. Same struct
  layout. The arrays have `n`, `n` and `R.neighbors.size` (= nde) entries, with
  `CanonRowsI R sr vv dv ev` (Clight `CanonRows`: the first `sr` rows' v/d/e values,
  monotonicity, `baseRows R sr ≤ size`, values < n). `nde`, `nv` and the lengths are
  unconstrained; `w = NULL`.
  - `init_sg` produces `CanonSgAt c cl (Graph.blank g) 0` from `SgInitAt c` (80 zero bytes, =
    `SG_INIT`).
  - `updatecan_sg` produces `CanonSgAt c cl (Sparse.updatecan g R lab sr) n`, given
    `Fits G R lab sr`.
  - The final output rows: `sparseRow` reads `offsets[i]`/`offsets[i+1]`; sparse_main reads
    `d[i]` and `e[v[i]+j]`. They agree by `CanonRowsI.d`/`.v`/`.e` at `sr = n`.
- Heap and IO move to the sparse addresses (`HeapS`: arena 0x414140/0x414138; OutState:
  outbuf/outlen +0x4020). The script handles this.

## 3. The dispatch contracts (Lib/SparseDispatch.lean, all typecheck)

The full statements are in the file. Each is `ProcSpec sparseImage entry ra Pre Post`; all
except check and cheapautom carry `HeapS`.

| contract | C call | Pre essentials | Post | budget |
|---|---|---|---|---|
| `IsautomSgC` | isautom_sg(g, p, 0, m, n) | `SgAt ⋆ perm ⋆ NausparseAt ⋆ HeapS ⋆ R`, perm values < n, `NM n M` | eax = `Sparse.isautom (.ofGraph G) perm` | 152 |
| `TestcanlabSgC` | testcanlab_sg(g, c, lab, &sr, m, n) | `CanonSgAt c cl Rw n`, `LabOk`, `Rw.neighbors.size = nde` | `*sr = (Sparse.testcanlab g Rw lab).2`, eax = `.1` | 184 |
| `UpdatecanSgC` | updatecan_sg(g, c, lab, sr, m, n) | `CanonSgAt c cl Rw sr`, `Fits` | `CanonSgAt c cl (Sparse.updatecan g Rw lab sr) n` | 152 |
| `RefineSgC` | refine_sg(g, lab, ptn, level, numcells, count, active, code, m, n) | dense arg layout (`StackArgs`), `RefineMemS`, `RomInv sparseImage.romMem sparseBit 512`, `RefinePre`, `SRefinePre` (lab perm, active starts cells, card ≤ numcells) | memory = `Sparse.refine (.ofGraph G) level lab ptn active numcells` (fresh scratch), `*code = longcode` | 912 |
| `CheapautomSgC` | cheapautom_sg(ptn, level, 0, n) | as dense | `Hex.GraphIso.Nauty.cheapautom` (shared), dmem unchanged | 0 |
| `TargetcellSgC` | targetcell_sg(…, hint, m, n) | `TArgsS` (dense TArgs layout), `TBounds` | eax = `Sparse.targetcell g labv ptnv level tcLevel hint` | 152 |
| `InitSgC` | init_sg(gin, &g, hin, &canong, lab, ptn, active, options, &st, m, n) | `InitArgs` (5 stack args), `SgInitAt c`, `cell 4 popt 1` (getcanon), `Owned 4 pst` | `∃ cl, CanonSgAt c cl (Graph.blank g) 0`, `cell 4 pst 0` | 56 |
| `NausparseFreedynC` | nausparse_freedyn() | `NausparseAt snSz sn ⋆ W` (W = workspace block) | `NausparseAt 0 0` | 16 |
| `NausparseCheckC` | nausparse_check(64, m, n, 0x7274) | edi = 64, ecx = 0x7274 | nothing changes | 8 |

`SparseDispatchBundle UA` has all nine contracts plus `userautom : UA` (emit_generator @0x402030,
`UserautomC` re-addressed, `emitStack` 80, red zone).
- There is one refine field: both slots hold refine_sg, and the dispatch depth is
  `refineSgD = 912`.
- Unlike dense, init/check/freedyn are in the bundle.

**Budgets** are computed as pushes + sub, plus 8 per call, plus the callee's budget (see the
abbrevs in the file):
- `refineSgD = 184 + 8 + sortD`. `sortD = 720` because sortints/sortindirect use 0x78 bytes of
  **red zone** below their 0x220 frame; reserve the full 128.
- distvals 104.
- nauty_zalloc/calloc 24; memset, free and nextelement 0.

**Derived stacks:**
- `nodeStack n level refineSgD` keeps the dense shape `160·(n+1−level) + 1024 + dR`.
- `nautyStackS n = 144 + nodeStack n 1 refineSgD`.
- `sparsenautyStack n = 104 + 48 + 8 + nautyStackS n`: frame 104, 6 pushed args, return address.
- `mainStackS n = 376 + 16 + 8 + sparsenautyStack n`: frame 6 pushes + 0x148, `sub 8` + 1 push
  before the call.
- `sparseStackNeed n = mainStackS n + 24`. Re-check this against nv_read/nv_write call depths in
  main.

**RomInv/red-zone lessons that carry over:**
- refine_sg's `bit[]` loads (0x411aa0) need `RomInv sparseImage.romMem sparseBit 512` threaded
  from the entry. No other new leaf reads `.rodata` (they only form string addresses for
  alloc_error, which is unreached because calloc's post gives `p ≠ 0`).
- nauty()'s `cmove` stdout read becomes `Owned 8 0x414128`.
- sortints/sortindirect are the only new red-zone users.

## 4. The node spec, `nautyContract`, sparsenauty, sparse_main

- **`sparseNodeOk G first level nc st`** (in the file) =
  `SparseNodeOk G first level nc st ∧ ActiveOk st.ptn level nc st.active ∧ Scratch.Bounded n st.canong.scratch`.
  The first conjunct is from `NautyVerified.Spec.SparseNodeOk` (importable); it uses `twG`
  (infinity map) and includes `first → st.canong.toRows = blank`. This is Clight
  `sparseNodeOk` plus the bound that `refineWith_refine` needs. If `SparseNodeOk` already
  implies the bound (via `NodeInv`), drop it.
- **`hexNodeS first g level nc st`** = `Generic.node first g nautyInf 100 (nodeFuel n level) level nc st`
  at `Sparse.policy` (Clight `hexNodeG`). `ctxOf G` becomes `Sparse.Graph.ofGraph G.graph`.
  The memory side takes `G.graph : Hex.SparseGraph n`.
- **`nodeSpecS G first S st level numcells chain O R ra`**: dense `nodeSpec` with:
  - `sparseImage`, `nodeEntryS` (0x403000/0x402250), `nodeStack n level refineSgD`;
  - `NautyStatics` → the Sp version over `G.graph`;
  - `Tabs` → the sparse tables (nauty bit 0x411620, nautil bit 0x411880, mask 0x411820,
    sparseBit);
  - `denseNodeOk G` → `sparseNodeOk G`; `hexNode … (ctxOf G)` → `hexNodeS … (.ofGraph G.graph)`;
  - `emWords` → the same definition over `Sparse.State` (`added` is κ-generic).

  `NodesAt`/`nodes_spec` port verbatim.
- **`nautyContractS G sg L pl pp po sb pc ws capD M outf O R ra`** is dense `nautyContract`
  with these changes:
  - `GraphAt g M gw (rowsOf G)` → `SgAt sg L G.graph`.
  - lab = `(Sparse.initialPartitionWith n k G.coloring.cells.toArray Fin.val).1` and
    ptn = `harnessPtn n p.2`.
  - The canong precondition is `SgInitAt pc` (not M·n words).
  - `NautyIn capD ws` = `nautyR.At 0 ⋆ NautilAt ⋆ NausparseAt capD (ptr ws)`, with the
    `vmark*_val` stamps in [1, 32000].
  - `DispAt` holds dispatch_sparse's 11 slots at 0x4140a0. `OptsAt` is at 0x414000.
  - **Post:** with `r := hexNodeS true g 1 rootCells (sparseInitialC g p.1 p.2)`:
    - `∃ cl, CanonSgAt pc cl (Sparse.updatecan g r.2.canong.toRows r.2.canonlab r.2.samerows) n`;
    - lab = `r.2.canonlab`, orbits = `r.2.orbits`;
    - `StatsAt sb r.2 false`;
    - output `O ++ decimalLines (emWordsS …)`.
  - `NautyVerified.Spec.SearchInf.sparse_run_inf` turns `Sparse.finish` of this into
    `twG (phi …) t' (Sparse.run …)`. `twG` changes only `ptn`/`firsttc`, which
    `sparseOutput` does not read.
- **sparsenauty (0x40d580, 431 bytes)** must establish nauty's pre from its own pre:
  - `options->dispatch == 0x4140a0`. The `jne` is not taken; discharge it from `OptsAt`.
  - `m = ((n-1)>>6)+1`.
  - The **self-loop scan** over v/d/e finds nothing, by `G.graph`'s loopless field. So
    `options->digraph` stays 0 and is restored to 0 afterwards (`mov %ebp,0x4(%rbx)`).
  - `DYNALLOC1(set, snwork, snwork_sz, 1000·m)`: nauty_zalloc, free of an old block, and
    alloc_error unreached.
  - Then `nauty(sg, lab, ptn, NULL, orbits, options, stats, snwork, 1000m, m, n, h)` with 6
    pushed args.

  Contract: `SparsenautyC` = `DnPre`/`DnPost` with `SgAt`/`SgInitAt`, taking `hnauty : ∀ ws capD
  R' ra', nautyContractS …` as dense `dense_densenauty_spec` does.
- **sparse_main** must establish:
  - From `SparseEncodes G ins` (`sparseInput G`): n, then n colours, then the degrees; v is the
    running sum of the degrees, which equals `G.offsets`; then nde neighbours. `e` gets
    `max(nde,1)` ints and the extra cell is junk.
  - From those it must build `SgAt sg L G.graph`:
    - `sg`/`canong` are stack locals of main (80 bytes each, `SG_INIT` = zeros);
    - v/d/e come from nauty_zalloc;
    - no-wrap from calloc's `p + size ≤ 2^47`.
  - lab/ptn by colour classes. This equals `initialPartitionWith … Fin.val` and `harnessPtn`;
    reuse the dense MainPure lemmas.
  - Set options getcanon = 1, defaultptn = 0, userautomproc = 0x402030, outfile = &dummyfile.
  - Then output tags 2, 3, 4 (rows via `CanonRowsI` at sr = n) and 5 (stats, errstatus 0).
  - n ≤ 0 → write −1. This cannot happen under `SparseEncodes` (n is a Nat, `0 < n` needed:
    check how dense handles n = 0).

## 5. Functions the sparse ELF reaches

The roots are \_start → nv_start → main → sparsenauty → nauty → nodes, and the slots of
`dispatch_sparse`. Sizes are in bytes. **P** = byte-identical to a dense function with a proved
contract (port). **N** = new. **U** = present but unreachable (discharge its call site by guard).

| function | size | status | notes |
|---|---|---|---|
| \_start, nv_start | 12, 138 | P | |
| main | 1025 | N | sparse_main.c |
| nv_read, nv_write | 645, 674 | P | |
| memset, calloc, nauty_zalloc, malloc, free, exit | 264, 524, 10, 188, 1, 122 | P | |
| emit_generator | 64 | P | userautomproc |
| sparsenauty | 431 | N | |
| nauty | 4337 | P | plus the new init-call segment |
| firstpathnode0, othernode0 | 2604, 3500 | P | |
| nauty_check, nautil_check | 137, 96 | P | |
| nauty_freedyn, nautil_freedyn | 431, 48 | P | |
| nextelement, orbjoin, fmptn, fmperm, shortprune, longprune, breakout | 169, 188, 258, 379, 122, 326, 130 | P | |
| maketargetcell | 282 | P\* | generalize the targetcell callee |
| doref | 1145 | P\* | generalize the refine callee; sortparallel and invarproc unreached as in dense |
| isautom_sg | 542 | N | calls nauty_zalloc, free, memset (preparemarks) |
| testcanlab_sg | 770 | N | nauty_zalloc ×2, free ×2, memset |
| updatecan_sg | 537 | N | nauty_zalloc, free |
| refine_sg | 6063 | N | nauty_zalloc ×6, free ×6, memset ×3, nextelement, **distvals** (456, N), **sortints** (1665, N) ×2, **sortindirect** (1804, N) ×2 |
| cheapautom_sg | 115 | N | leaf |
| targetcell_sg | 1134 | N | bestcell_sg inlined; nauty_zalloc ×4, free ×4, memset ×2 |
| init_sg | 268 | N | nauty_zalloc ×3, free ×3 |
| nausparse_freedyn | 282 | N | free ×7 |
| nausparse_check | 96 | N | fwrite/exit on error only |
| alloc_error | 36 | U | zalloc never returns NULL |
| fprintf, fwrite | | U | error paths |
| writemarker, writeperm, pruneset, addgenerator, usercanonproc, newgroup, freeschreier, schreier_* | | U | as in dense |
| sortparallel | 2637 | U | doref invariant path |
| sortweights, sortlists_sg, cleanup_sg | 2637, 175, 40 | U | cleanup slot is NULL; sortlists_sg is called only by cleanup_sg |
| aresame_sg, comparelab_tr, testcanlab_tr, updatecan_tr | | U | no callers at all (Traces only) |
| put_sg, copy_sg, sg_to_nauty, nauty_to_sg, distances_sg, adjacencies_sg | | U | no callers (invariants off) |
| memcpy, permset | | U | not called in sparse |

**distvals, sortints and sortindirect are reachable** with the default options:
- distvals: `level ≤ 2 && nactive == 1 && ptn[ACTIVE[0]] ≤ level && *numcells ≤ n/8`.
- sortints and sortindirect: the refine_sg splitting paths.

With the default options (no invariants, digraph = 0, no weights), refine_sg's `wt`/digraph
paths and updatecan_sg's `if (wt)` branch are unreached. `g->w = NULL` is in `SgAt`.

## Open questions and decisions

1. (lead) Add these CompCert-free Clight model modules to the lakefile `NautyVerified` globs so
   that refine_sg/targetcell_sg agents can import the C-shaped decompositions rather than copy
   them:
   - `NautyVerified.Proofs.Sparse.Refine.Model`, `.Refine.Count.Model`,
     `.Refine.Nontrivial.Model`, `.Refine.Nontrivial.Scan`, `.Refine.Trivial.Model`;
   - `.Bestcell.Model`, `.Bestcell.Cells`, `.Distvals.Model`, `.Testcanlab.Rows`.

   Check each with an import test first: my check was a grep of their imports.
   `Proofs.Search.Node.Policy` and `Proofs.Dispatch.Sparse.Link` import CompCert, so copy those.
2. (lead) Namespace for the ported copies: I propose `Track4.Sp.*` (module path `Track4/Sp/…`).
   `Track4.Sparse.*` is taken by L0.
3. Are the sparse contracts' larger dispatch budgets OK, or should they be rounded up (for example
   all to 192, refine to 1024) to simplify re-splitting? Exact values are in the file.
4. Should `Scratch.Bounded` be in `sparseNodeOk` or derived from `SparseNodeOk`? Check `NodeInv`.
5. sparse_main's n = 0 path and `SparseEncodes` for n = 0: check how dense discharged it.
6. Nothing in this design needs a decision only the user can make. The trusted surface
   (Statement.lean, Proc, Elf, Decode) is unchanged. `.data` initial values (`vmark*_val = 32000`,
   `dispatch_sparse`, options) come from the loaded image, as in dense.
