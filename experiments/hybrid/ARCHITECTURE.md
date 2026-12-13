# Track 2 architecture: where the end-to-end theorem is stated

Decision (December 2026): **route (b)**. The end-to-end theorem is stated at CompCert Asm. The replaced routine is a CompCert external function. Its external-call behaviour is defined by Kraken's execution of the bytes of the routine in the linked ELF. A proved bridge theorem relates each CompCert Asm external step to the native execution of those bytes from every state that realizes the CompCert state under a small System V ABI model. The native-`main` simulation (route (a)) is shelved. Its files remain as checked infrastructure, but the end-to-end theorem no longer depends on them.

## What the two routes need

### (a) ELF-level simulation from native `main`

Statement: under Kraken's semantics of the whole linked ELF, starting at the process entry state, every execution writes `expected G` and exits 0.

Already done: the PC map (10,290 abstract positions onto 9,577 decoded instructions), the entry and return of all 72 functions, register moves, pointer spills, the zeroing allocator loop, initial data, the first `nv_read`, and one scalar SSE2 block.

Still needed:

1. A simulation invariant (register relation, memory placement for every CompCert block, the return-address chain, and the I/O trace) carried across **every** compiled instruction kind that occurs: about 60 opcodes, including all addressing modes, `idiv`/`cqto`, `setcc`, `cmov`, jump tables and indirect calls. In practice this means re-proving CompCert's printer, the assembler and the linker for this one 40 KB program, by translation validation against Kraken.
2. Kraken support for every SSE2 scalar instruction the program executes. The pinned Kraken has no binary64 semantics; the local extension covers 14 instructions on one block.
3. Native models of the libc calls behind `io_stdio.c` (`scanf`/`printf`/`malloc`/`exit`, dynamically linked). These are environment models in either route. Route (a) also has to relate them to the PLT/GOT and the dynamic loader, or link statically and model glibc's entry code.
4. A memory-placement invariant for `malloc` blocks and for the CompCert stack frames as the native stack grows.

Estimate: several person-months. The work grows with the size of the compiled program, and every C change invalidates part of it.

Trusted base: Lean kernel; Kraken x86-64 model and decoder for every executed instruction (including the SSE2 extension); the ELF extraction and loader model; models of the libc functions or of the syscalls; CompCert's C frontend semantics. The CompCert printer, the assembler and the linker would no longer be trusted.

### (b) CompCert Asm with a proved Kraken external (chosen)

Statement: `densenauty_track2_correct`. For every valid input, every behaviour of `X86.Asm.semantics Build.config frameCalls externalTarget` terminates with exit 0 and writes `expected G`. `externalTarget` is CompCert4Lean's output for the dense C sources with `nextelement` declared external (`compileExternal_eq`). In `frameCalls`, the semantics of `nextelement` is `FrameExternal`: its result is whatever Kraken's execution of the linked leaf bytes returns from *every* System V frame holding the argument row. It is not taken from the specification. The bridge theorem `Abi.leaf_bridge` proves the following. Take any CompCert Asm step from a state at the external `nextelement`, any placement of CompCert blocks and code in the flat address space, and any native machine state at the leaf's linked address that realizes the CompCert state under `Abi.AtCall`. Then every Kraken execution of the linked bytes reaches the caller's return address in a state that realizes CompCert's successor state under `Abi.AtReturn`, with the data memory unchanged.

Already done: everything except packaging. The whole-search theorem at CompCert Asm (`densenauty_frame_asm_correct`), the compiler equation, the CompCert external-call laws for the Kraken-defined external, and the general Kraken contract for the leaf.

Still needed (this branch):

1. `Abi.lean`: the audited ABI definitions (`Placement`, `AtCall`, `AtReturn`) and `leaf_bridge`. This includes inverting CompCert's `exec_step_external` and computing `undef_caller_save_regs`.
2. `Track2.lean`: the named end-to-end theorem and the artifact identity (ELF hash, leaf bytes, compiled program).
3. Audit entries in `check.sh` and a trust document.

Estimate: days. Adding a routine is a contained task: a Kraken contract for its bytes, an `extcall_sem` defined from those bytes together with its `extcall_properties`, a Clight-level proof that the external agrees with the C definition, and one instance of the bridge. The ABI definitions are shared by all routines.

Trusted base: Lean kernel; CompCert's C frontend semantics and memory model, and CompCert4Lean's x86-64 Asm semantics, expansion and printer; the system assembler and linker; `io_stdio.c` and the libc models in `Statement.extSem`. These are exactly track 1's boundary. Track 2 adds:

* Kraken's x86-64 model and decoder at the pinned revision, for the 23 leaf instructions only;
* the extraction of the leaf bytes from the linked ELF (`extract.py`, LLVM's disassembler, the parser under Kraken's nightly). The leaf's assembler output is not trusted, because the bytes are re-read from the linked ELF;
* the ABI model `Abi.AtCall`/`Abi.AtReturn`. The trusted claim is that, when the linked program calls the external symbol, the native state realizes CompCert's Asm state in the sense of `AtCall`. Execution resumes after the return as CompCert Asm prescribes from any state that realizes it in the sense of `AtReturn`. Track 1 makes the same claim implicitly for every libc call, through the assembler and linker. Here it is a named Lean definition, and the leaf side is proved.

## Why (b)

* **A complete theorem soonest.** Route (b) can be finished now. Route (a) still requires a byte-level simulation of all 72 compiled functions and Kraken SSE2 semantics, which is months of work.
* **No hidden hypotheses.** The theorem has only the harness hypotheses (valid `G`, `Encodes`, input consistency, and the behaviour of the fixed program). The leaf's preconditions (row readable, `0 < m`, `64m < 2^31`, `-1 ≤ pos < 64m`) appear in `FrameExternal`. A call that violated them would make CompCert's semantics go wrong, and the theorem excludes that behaviour. They are therefore proved at every reachable call, not assumed.
* **Scales to many routines.** Every routine uses the same ABI definitions. The rest of the program is covered by the existing CompCert proof. A C change elsewhere re-runs the compiler equation and does not touch the routine proofs.
* **Cost.** Route (b) keeps trusting the assembler and linker for the compiled C code, as track 1 does. It also trusts the ABI realization at each replaced routine. Route (a) would remove the assembler from the trusted base, but it would add a Kraken model of SSE2 and of every compiled instruction, and libc models would still be needed. Track 3 is the lane that eliminates the assembler, so the extra trust here is acceptable.

The shelved route-(a) files (`Pc*.lean`, `EntryPoint.lean`, `MainFrame.lean`, `NativeFrame.lean`, ...) remain checked. They are the starting point if the assembler is ever to be removed from track 2's trusted base.

## Replacing another C function

The ABI definitions and `Abi.external_bridge` hold for every program, provider and routine. Their only routine-specific inputs are the following:

1. **Bytes.** Add the routine to the linked object. Extract its symbol with `extract.py`, as for the leaf, and check its layout in `layout.py`.
2. **Contract.** Prove a Kraken contract for those bytes, in the style of `experiments/kraken/Leaf.lean`.
3. **External semantics.** Define an `extcall_sem` from the bytes, in the style of `FrameExternal`: the result is whatever the Kraken run returns. Prove its `extcall_properties`, in the style of `leaf_external_properties`. For a routine that writes memory, the memory-injection and extension laws require a frame argument about the written footprint.
4. **Clight agreement.** Show that each call of the C function in the verified Clight run produces an event of that semantics, in the style of `external_of_leaf` and `ExternalClight.lean`. The whole-program proof then transfers through CompCert's backward simulation as before.
5. **Bridge.** Prove `Abi.Realizes exe sem args post` from the contract. Then apply `external_bridge`. Its side conditions `locs` and `result` hold by `rfl` for register-only signatures with an integer or pointer result.

Sparse was ported this way: the compiler equation, the Clight transfer and the Asm-level theorem are file-for-file copies of the dense ones, and the generic bridge needed no change. The leaf semantics is parametrized by its linked layout, so the sparse ELF's different leaf address is a separate instance (`SparsePrograms.lean`).

Not covered yet: stack-passed arguments, floating-point arguments and results, and routines that perform I/O. Each of these needs only an extension of `AtCall`/`AtReturn` and `Realizes`.

## Replacing a function that writes memory

The next target is refine's nontrivial cell loop, which writes `lab`, `ptn`,
`count`, `bucket`, `workperm` and `active`. Three pieces are generic, and the
first two are done.

1. **Recording the calls.** `Steps` (`NautyVerified/Logic/Triple.lean`) has a
   `recorded` constructor for the functions in `Logic.recordedFunctions`
   (`Logic/Recorded.lean`, empty for now). Each entry has a certificate on
   arguments, entry memory, result and exit memory. `satisfies_internal`
   obliges a function's proof to produce that certificate from its
   specification. The default discharges the obligation for every other
   function by comparing parameter names in the kernel. Adding an entry
   requires that the certificate is definable before the program logic, as
   `LeafResult` is for `nextelement`. The `leaf` constructor is unchanged.
2. **External-call laws.** `Footprint.lean` defines `Footprint.Sem S` for a
   `Spec` that lists the regions (argument index, byte length, written or
   not) and a pure computation from the bytes of the regions and the
   non-pointer arguments to the result and the new contents of the regions.
   `Footprint.properties` proves `extcall_properties (Sem S) S.sg` for every
   `S`, with axioms propext, Classical.choice and Quot.sound only. The
   routine's Kraken-defined semantics is then shown equal to `Sem S`, as
   `frameExternal_eq` does for the leaf.
3. **Clight agreement.** The result memory of `Sem S` is the canonical
   `storebytes` chain, but the C function's exit memory comes from its own
   stores. CompCert memories are equal only if their contents maps are
   represented identically. A location with an explicit `Undef` entry differs
   from one left at the default, although both read as `Undef`. Inside the
   regions, which hold plain bytes before and after the call, the
   representations agree by `PTree.extensionality`. Outside the regions, a
   specification stated with loads and `Mem.unchanged_on` does not determine
   the representation. So the recorded call's memory and the external's memory
   are known to agree only up to *contents equality*: the same `ZMap.get` at
   every location, the same permissions and the same `nextblock`
   (`SameContents.Same`). Every memory operation preserves `Same`
   (`SameContents.lean`), and so does every Clight step and run
   (`SameClight.lean`: `SameState.step`, `SameState.star`), given that each
   external call does (`Respects`). The certificate needed from the
   specification of the outlined function is:
   - the final contents of each written region;
   - `Mem.unchanged_on` outside the regions;
   - unchanged permissions and `nextblock` (no address-taken locals and no calls).

   The last item and the contents of locations that are not even readable come
   from `Frame.star`: a run of `Quiet` states (no local variables, no builtins,
   no external calls) keeps permissions and `nextblock` and changes only
   locations writable at its start. With these, the exit memory is `Same` as
   the `storebytes` chain of `Sem S`.

**ABI.** `Realizes` already relates the post-call memory `m'` to native memory.
A writing routine needs two more facts. First, the placement must keep
accessible locations at distinct native addresses, or a native write to one
block could change another block's image. Second, the memory image must be
byte-granular, because `MemoryIn` sees only aligned 64-bit words and would miss
a trailing `int`. `AtCall` now carries `BytesIn` and `Separated`, and
`AtReturn` and `NativeReturn` carry `BytesIn`. These are additions to the
trusted base E7. The leaf proofs discharge the new obligations from the
unchanged data memory.
The 16-argument C signature exceeds the six SysV integer registers, so either
track 1's struct-pointer interface or stack arguments in `AtCall` are needed. A
struct is supported by `Footprint`: `Spec.fields` lists the pointers and
scalars (with their chunks) loaded from the struct before the regions are
located, and the region lengths and the computation may depend on them.
Direct pointer arguments need no change.

**Assembly.** `asm/refine_nontrivial.draft.s` is the starting point, built by
`bench/nontrivial.sh`. It is gcc -O2 -mpopcnt output of the loop, with the
`bit[]` table replaced by shifts (so the routine reads no globals), loop
distribution off (no `memset` calls) and `cltq` written as `movslq`. Every
mnemonic it uses is in Kraken's instruction syntax. It has 295 instructions and
spills heavily because of the 16 arguments. Linked into the outlined CompCert
build, it runs 14.45 G instructions against 19.56 G for window2, a total ratio
of 1.354x with paired geomean 1.067x. This beats gcc's whole `refine` (1.324x)
because of `popcnt` and the absence of the `memset` calls.

**Measured against frame 7 (trivout3a, `7c664de7…`, 18.563 G).** The plan
uses track 1's static global struct (`bench/variant.py cellspureg`), so
`refine` gets no address-taken local. The outlined C under CompCert runs
18.389 G (1.009x total, 0.995x paired). With gcc -O2 -mpopcnt as the
assembly stand-in it runs 15.253 G (1.217x, 1.033x paired), which is the
target. The same stand-in with the struct in `refine`'s frame
(`cellspure`) runs 14.377 G (1.291x, 1.044x), about 6% fewer instructions
on identical `refine_cells` calls; the cause is not understood. That
placement is a possible later iteration. It gives `refine` an
address-taken local, so `refine`'s proof needs a frame block for it.

**The replaced form (`cellspureg`, `c_source.cells_pure`).** Each cell's counts
and their range `[bmin, bmax]` come first (`bmin = n + 1`, `bmax = 0`, then a
running min and max), and the bucket is zeroed and filled only for a cell that
splits. That is the order of HexGraphIso's `nontrivialCellFast`. Of 39.5 M
nonsingleton cells over the corpus only 0.43 M split, so the common path is
counting plus one `MASH`. `refine` zeroes `count`, `workperm` and `bucket` on
entry. The external semantics reads every region as plain bytes, and the zeroing
makes that a fact local to `refine`'s proof. It costs 0.7% of instructions
(20,407 `refine` calls with 6.8 M vertices in total, against 468,140
`refine_cells` calls).

`asm/refine_cells.S` is written by hand (about 150 instructions, `bench/cells.sh`
links it). It uses no stack memory: the callee-saved registers it needs and the
struct pointer are kept in `xmm0`–`xmm7`, `longcode` in `xmm12`, and `hint` and
`maxpos` stay in the struct. `refine_cells` returns `longcode` (a `long`, in
RAX), so the only struct bytes it writes are `hint` and `maxpos`. The word loop is six instructions (`popcnt` without the
zero test).

Since the rebase onto opt/track1 634fa6f the routine has an "ends" path (about 255
instructions in all). At entry it decides once whether `wn >= 2` and the window's
interior words `workset[wlo+1 .. wlo+wn-2]` are all zero; this holds for every two-member
splitter (track 1's `clpair` idea, which the outlined C keeps out). The flag lives in
`xmm15`. For such a window each row's count is the popcount of its first and last window
words (`.Lfast`). The model is unchanged: `CellsEnds.rowCount_ends` proves that the
two-end sum is `rowCount` when the interior words are zero. Measured against the check18
hybrid with only this change: 1.048x / 1.065x instructions and 1.060x / 1.076x cycles
(total / paired geomean, 149 inputs). User-mode instructions over the 214 graphs, all outputs identical:

| build | instructions | vs frame 7 (total, paired geomean) |
|---|---|---|
| frame 7 (`7c664de7…`) | 18.563 G | 1.000x, 1.000x |
| cellspureg C under CompCert (SWAR) | 22.825 G | 0.813x, 0.954x |
| cellspureg with gcc -O2 -mpopcnt `refine_cells` | 13.494 G | 1.376x, 1.052x |
| cellspureg with `asm/refine_cells.S` | 10.889 G | 1.705x, 1.095x |

**Status: done.** `densenauty_track2` now has a fourth conjunct, `Abi.cells_bridge`,
and `refine_cells` is a CompCert external with semantics
`Footprint.Sem RefineCells.spec`. The pieces:
- `RefineCells.refineCells_satisfies` proves the C function against `funSpecB`,
  whose precondition includes `WrittenBytes`: the written regions hold plain
  bytes. `active` is also read as 64-bit words (`wide` in the spec). On x86-64
  a 64-bit load of a stored `long`'s fragments also yields a `Vlong`, so a load does
  not prove plainness. `refine` therefore stores `active` back word by word just
  before the call (`for (i = 0; i < M; ++i) active[i] = active[i];`,
  `Refine/ActiveCopy.lean`), which writes plain bytes; the other written regions
  are read as bytes, which already shows they are plain. The fact is proved locally in
  `refine`, not derived from `nauty_zalloc`.
- `Mixed.lean`, `DenseMixed.lean` and `ExternalClight.lean` treat a recorded call as
  one footprint step and carry the run up to `SameContents.Same`
  (`SameXi.lean`, `SameCalls.lean`: every external respects `Same`).
- The sparse harness does not link `naugraph.c`; a recorded `refine_cells` call is
  unreachable there because every pending call is to a function of the sparse program
  (`SparseExternalClight.lean`, `Found`). Sparse has its own recorded routine,
  `refine_sg_pure` (below).
- `CellsAsm.cells_native` is the Kraken proof of the linked instructions
  (`CellsMem` … `CellsSpecProof`). `CellsImage` and `CellsRealize` derive its native
  hypotheses from `AtCall` and turn its exit into `AtReturn`'s memory images.
  This needed one more E7 fact, `SlotApart` (the pushed return address is not the
  image of an accessible CompCert location), and `PointersIn` (TRUST.md).
- Two overflow bounds in the first block lemmas (`blk_mash`, `blk_gstep1`) were
  false at the stated 2^31 range; the proof uses corrected versions, and the
  assembly is unchanged.

With the self-copy the linked ELF (`ed3d1ecf…`) runs 10.802 G instructions,
1.719x total and 1.111x paired against frame 7. Rebased on track 1's isautomw2
(`ae23e8f8…`) it runs 10.858 G: isautomw2 no longer calls `nextelement`, so the
leaf saves less there (against isautomw2 itself, 18.639 G, 1.717x and 1.112x).

**On clist (check15).** Track 1's clist keeps a linked list of cell starts in
`count`, and its nontrivial pass walks that list, unlinks singletons and links in
the fragments of each split cell. `refine_cells` is now that whole pass
(`c_source.cells_list_source`; `asm/refine_cells.S` adds the list handling to the
old routine: `next` and `prev` live in xmm14 and xmm13, and a cell that does not
split skips the relinking scan, as the C does). The model's list walk is
`RefineCells.cells` with `relink`; the old walk over every cell is `cellsPlain`.
`RunHex` takes and returns the list (`Refine/CellList.lean`'s `ListOk`), proved in
`RefineCells/HexList.lean` against track 1's `passGo`. Before the proofs, the
unproved assembly measured 1.164x cycles over clist (gate 1.03x). The check15 ELF
`f321619d…` (with track 1's buffered `io_stdio.c`) ran 9.839 G instructions on
the 214-graph corpus against 18.604 G for clist built the same way with the same
I/O (1.891x total, 1.150x paired), and on the opt-bench inputs it is 1.320x in
instructions and 1.191x in cycles (paired 1.385x and 1.225x). After the merge of track 1's verified
I/O (check18), the ELF `b1ad7d33…` is 1.553x in instructions and 1.411x in cycles
over `original/dense` on the opt-bench inputs (paired 1.579x and 1.403x).

**Model.** `NautyVerified/Proofs/RefineCells/Model.lean` mirrors the C loop by
loop on decoded contents (`RefineCells.run`) and on the region bytes
(`RefineCells.onBytes`). It is the common target of the Clight proof, the Kraken
proof and the pure proof against HexGraphIso. On 180 random instances (cells
that split and that do not, garbage in `count`, `bucket` and `workperm`) the
model, the C under gcc and `asm/refine_cells.S` agree on every output.

## Sparse: `refine_sg_pure`

The sparse C is in the sgpure form (`c/opt/nausparse.c`): `refine_sg` keeps its
prologue and its distance split and calls `long refine_sg_pure(struct nv_sg *)` for
everything else (the main loop with both hit passes, the sorts and the final MASH).
It is replaced by `asm/refine_sg.S`, and its external semantics is its footprint
call `Footprint.Sem RefineSg.spec` (`NautyVerified/Proofs/Sparse/RefineSg/Spec.lean`).
The plumbing is the dense one, in sparse files:
- `SparseExternalProgram`/`SparseExternalPipeline`: both `nextelement` and
  `refine_sg_pure` are declared external; the pass-congruence lemmas are those of
  `ExternalPipeline.lean`, keyed on the two sparse identifiers.
- `SparseCalls.lean`: the sparse providers `hybridCalls`/`frameCalls` (leaf, then
  `refine_sg_pure`, then the stock I/O models; no `refine_cells`) and
  `hybrid_respects`.
- `SparseExternalClight.lean`: as `ExternalClight.lean`, up to `SameContents.Same`.
  A recorded `refine_sg_pure` call is one footprint step. A recorded `refine_cells`
  call is still unreachable (`Found`). The registry facts it needs are
  `SgRegistered` (`refine_sg_pure` is recorded with `RefineSg.Cert`, and every
  recorded function is it or `refine_cells`), proved as `sgRegistered` from
  `Logic.recordedFunctions`.
- `SgBridge.lean`: `sg_bridge`, `Abi.external_bridge` for the external
  `refine_sg_pure`, from `SgRealizes` (`Abi.Realizes` for the linked bytes against
  `Footprint.Sem RefineSg.spec`), proved as `sg_realizes` from the Kraken proof
  (`Sg*.lean`: `SgAsm.sg_native`, `SgRealize.sg_realize`). `SgPrograms.lean` is generated by `check.sh` from the sparse
  ELF, as `CellsPrograms.lean` is from the dense one.
- `SparseTrack2.lean`: `sparsenauty_track2`, closed, gains the fourth conjunct.

The routine keeps the callee-saved registers in xmm0-xmm5 and uses no stack
memory; `AtReturn` constrains only the integer registers, so this needs no new ABI
fact.

**Proof structure (check18).** The contract is `RefineSg/Model.lean` (`run`,
`onBytes`), frozen after trace checks on real calls. The Clight proof
`RefineSg.refineSgPure_satisfies` (`RefineSg/C/*`) shows the C meets `funSpecB`; the
pure proof `RefineSg.runHex` (`RefineSg/Hex*.lean`) shows `run` computes track 1's
HexGraphIso refinement (`splitSingleton`, `splitNontrivial`, `mainLoop`); the Kraken
proof (`Sg*.lean`) shows the linked bytes implement `onBytes`. The caller
(`Sparse/Refine/PureCall.lean` `wp_tail`, `SgCall`, `SgPost`, `SgFinish`) stores the
fields of `nv_sg_arg`, stores `active` back to itself word by word (plain bytes for
the wide region), passes the one-int static `nv_sg_e0` as `e` when the graph has no
edges (footprint regions are nonempty), and makes the call. The regions `cst`, `act`
and `hcl` (work1, work2, work4) must read as plain bytes: every allocation is
zero-filled and every writer stores ints, which the dispatch invariant `WorkInts`
(`Dispatch/Sparse/Rep.lean`, `IntsOk`) records; zeroing them before each call instead
cost 13% of instructions. Measured on the opt-bench sparse inputs against
`sparse-original/sparse` (same verified I/O), the checked ELF `8a53b5f2…` is 1.396x
in instructions and 1.199x in cycles (paired 1.314x and 1.145x).

## Choosing what to replace (measurements)

Exploration tools in `bench/` (never frames): `variant.py` builds an unproved
variant with CompCert4Lean, `proxy.sh` swaps named functions for gcc -O2 code
as a stand-in for hand-written assembly, and `icount.py` counts user-mode
instructions retired (perf_event_open) over the 214-graph corpus. Ratios are
total instructions against the CompCert window2 build (19.56 G).

| replacement (gcc -O2 stand-in) | ratio |
|---|---|
| `isautom` | 1.001x |
| intersection count outlined as `nv_popand` (CompCert / SWAR / popcnt) | 0.933x / 0.979x / 0.979x |
| `refine_trivial` outlined (CompCert / gcc) | 1.046x / 1.071x |
| `bestcell` | 1.034x |
| refine's nontrivial cell loop outlined (CompCert / gcc) | 1.038x / 1.276x |
| whole `refine` | 1.324x |
| `bestcell` + `refine` | 1.384x |

Small leaf routines lose: the call overhead per row is larger than the saving.
The gain is in register allocation across refine's nontrivial cell loop.
Outlining that loop is also a 1.04x win for plain CompCert code. Replacing it
writes `lab`, `ptn`, `count`, `bucket`, `workperm` and `active`. That needs
three things. First, `Steps.leaf` certificates must cover functions other than
`nextelement`. Second, footprint proofs are needed for the extcall laws. Third,
because there are 16 arguments, they must be packed into a struct or
stack arguments must be supported in `Abi`.
