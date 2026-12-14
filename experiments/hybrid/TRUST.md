# Track 2: what you have to trust

Artifact: `external/dense-hybrid` built by `experiments/hybrid/check.sh`. It is non-PIE x86-64 and links the CompCert4Lean-compiled dense callers (the `cellsbp` C source, `c/opt/naugraph.c`: track 1's clist, opt/track1 a88f156, with its whole list-walking nontrivial pass outlined as `refine_cells`, plus track 1's `clistca`, `bcpair` (opt/track1 634fa6f) and `bcrep` (3f3fa77) outside it, compiled with track 1's Constprop, CSE and Deadcode configuration, with `nextelement`, `refine_cells`, `refine_trivial` and `bestcell_core` declared external; `refine_trivial` takes `struct nv_triv *` and is the singleton-splitter pass; `bestcell_core` takes `struct nv_bc *` and is `bestcell`'s body after its allocations, the choice of the target cell), the 73-byte `nextelement` (from `experiments/kraken/nextelement.S`), `refine_cells` (from [asm/refine_cells.S](asm/refine_cells.S), which walks and maintains the cell list in `count`), `refine_trivial` (from [asm/refine_trivial.S](asm/refine_trivial.S)), `bestcell_core` (from [asm/bestcell_core.S](asm/bestcell_core.S)), `io_stdio.o` (the block shim, E4) and `libcompcert.a`. SHA-256 `75808a14cef8274869313e5ad8b73ef7be225037570a98944a435dce70bcd362` (all artifacts in [SHA256SUMS](SHA256SUMS)). The leaf symbol is at `0x40a800`, `refine_cells` at `0x40a880`, `refine_trivial` at `0x40ac40` and `bestcell_core` at `0x40ae00` (check26). Since check24 the C includes track 1's `cellend` and `chexit` (opt/track1 6c00f21, ecf5808): refine keeps each cell's end in `posp = bucket + (n+2)`, and both routines read cell ends from posp and maintain it (a separate footprint region in the bucket block).

Theorem: `NautyVerified.Hybrid.densenauty_track2` ([Track2.lean](Track2.lean)). It is the conjunction of:

1. `compileExternal_eq`: CompCert4Lean compiles the dense C sources, with `nextelement`, `refine_cells`, `refine_trivial` and `bestcell_core` declared external, to `externalTarget`;
2. `densenauty_track2_correct`: on every valid input (`0 < n ≤ 65536`, `k ≤ 65536`, `Encodes G ins`), every input-consistent behaviour of `X86.Asm.semantics Build.config frameCalls externalTarget` terminates with exit 0 and writes exactly the bytes `render (expected G)`. In `frameCalls`, `nextelement` is `FrameExternal`, whose result is defined by Kraken's execution of the linked leaf bytes, `refine_cells` is `Footprint.Sem RefineCells.spec`, the footprint semantics of nauty's cell loop (`NautyVerified/Proofs/RefineCells/Spec.lean`), `refine_trivial` is `Footprint.Sem RefineTrivial.spec`, that of the singleton-splitter pass, and `bestcell_core` is `Footprint.Sem BestcellCore.spec`, that of the target-cell choice (`NautyVerified/Proofs/BestcellCore/Spec.lean`);
3. `Abi.leaf_bridge` (an instance of the routine-independent `Abi.external_bridge`): every CompCert Asm step from the entry of the external `nextelement` is realized by every Kraken execution of the linked bytes. This holds for every placement and every native state related by `Abi.AtCall`, and that execution ends in `Abi.AtReturn` with data memory unchanged;
4. `Abi.cells_bridge`: the same for the external `refine_cells` and the linked `refine_cells` bytes, ending in `Abi.AtReturn` (the routine writes memory, so the post-call memory images are those of CompCert's post-call memory).
5. `Abi.triv_bridge` ([TrivBridge.lean](TrivBridge.lean)): the same for the external `refine_trivial` (`Footprint.Sem RefineTrivial.spec`, `NautyVerified/Proofs/RefineTrivial/Spec.lean`) and the linked bytes of [asm/refine_trivial.S](asm/refine_trivial.S), decoded from the ELF in `TrivPrograms.lean`, ending in `Abi.AtReturn`.
6. `Abi.bc_bridge` ([BcBridge.lean](BcBridge.lean)): the same for the external `bestcell_core` (`Footprint.Sem BestcellCore.spec`) and the linked bytes of [asm/bestcell_core.S](asm/bestcell_core.S), decoded from the ELF in `BcPrograms.lean`, ending in `Abi.AtReturn`.

Axioms (checked by `check.sh` via `#audit`): `propext`, `Classical.choice`, `Quot.sound`.

Companion theorems, as in track 1 (Track2.lean, SparseTrack2.lean, the same for `Sparse.sparsenauty_track2_*`): `densenauty_track2_shim_calls_ok`, every input-consistent behaviour of the track-2 semantics calls the shim only as it accepts (`SysOK`: `nv_sysread(nv_inbuf, NV_CAP)` and `nv_syswrite(nv_outbuf, len)` with `0 ≤ len ≤ NV_CAP`), so the shim's exit 4 is unreachable; and `densenauty_track2_reference_exists` (non-vacuity), for every input text of `ins` and every chunking of it the track-2 semantics has a behaviour consistent with `ins` with that chunking, terminating with 0 and writing `render (expected G)` (through CompCert's forward simulation for `externalSource`, `Driver.Compiler.transf_clight2_program_forward` with `compileExternal_eq`).

There are no hypotheses about caller, callee or search correctness. The leaf's preconditions are part of `FrameExternal`. Any reachable call that violated them would make the CompCert semantics go wrong, and part 2 excludes that.

## Sparse

Artifact: `sparse-external/sparse-hybrid`, built the same way from the sparse harness (the sgpure form of track 1's bcout with its `sgloops` loop shapes outside `refine_sg_pure` (opt/track1 634fa6f), `c/opt/nausparse.c`, with track 1's `bcprune` and `chexit` since check24: `refine_sg` outlines its main loop, sorts and final MASH as `long refine_sg_pure(struct nv_sg *)`, with `nextelement` and `refine_sg_pure` declared external). It links `refine_sg_pure` from [asm/refine_sg.S](asm/refine_sg.S). SHA-256 `a9fede90d41e068e2defd286c87c29696b0b1813f66115e1293a268c2a5b18a1` (see [SHA256SUMS](SHA256SUMS)); `nextelement` is at `0x40d640` and `refine_sg_pure` at `0x40d6c0`. Theorem: `NautyVerified.Hybrid.Sparse.sparsenauty_track2` ([SparseTrack2.lean](SparseTrack2.lean)). It has four parts (the sparse harness has no `refine_cells`; its replaced routines are `nextelement` and `refine_sg_pure`):

1. `Sparse.compileExternal_eq`;
2. `sparsenauty_track2_correct`, with output `render (expectedSparse G)` (bytes) for every `SparseEncodes G ins`. In the sparse `frameCalls`, `refine_sg_pure` is `Footprint.Sem RefineSg.spec` (`NautyVerified/Proofs/Sparse/RefineSg/Spec.lean`);
3. `Sparse.leaf_bridge`;
4. `Sparse.sg_bridge` ([SgBridge.lean](SgBridge.lean)): `Abi.external_bridge` for the external `refine_sg_pure` and the linked bytes `sgProgram`, ending in `Abi.AtReturn`.

**No open hypotheses.** `sparsenauty_track2` is closed. Its realization of `refine_sg_pure` is `sg_realizes` ([SgBridge.lean](SgBridge.lean)), from the Kraken proof `SgRealize.sg_realize` and `SgAsm.sg_native` that the linked bytes of `asm/refine_sg.S` implement `RefineSg.onBytes`. The C side is `RefineSg.refineSgPure_satisfies` (the Clight `refine_sg_pure` meets `funSpecB`) with `RefineSg.runHex` (the model refines HexGraphIso's refinement), entered in `Logic.recordedFunctions` (`sgRegistered`).

`SparsePrograms.lean` is generated from the sparse ELF. It proves that the decoded leaf is exactly the dense leaf's instruction list (`sparseLeafProgram_eq`) and checks `sparseLeafLayout`'s addresses against the ELF. `SgPrograms.lean` decodes `refine_sg_pure` from the same ELF and checks `linkedSgLayout` (E6). The Kraken proofs are generic in the layout. Each artifact instantiates them with its own checked layout and a `SentinelFree` fact. The trusted base is the same list as below, with the sparse ELF, the sparse I/O models of the stock sparse theorem, and E5 for the instructions of `refine_sg_pure` (it uses `vmovq` between general and xmm registers to keep the callee-saved registers, and no stack memory).

**No new E7 fact.** `refine_sg_pure` takes its one argument in RDI, returns a `long` in RAX, reads the struct's pointer fields (`PointersIn`), its `int`, `short` and 64-bit regions (`BytesIn`, `MemoryIn`) and writes into accessible CompCert locations only (`Separated`). It does not touch the stack, so it does not need `SlotApart`, which `Realizes` provides anyway. It keeps callee-saved registers in xmm0-xmm5, which `AtReturn` leaves unconstrained (CompCert treats every xmm register as clobbered by a call). These are the E7 definitions `refine_cells` already uses; `Abi.lean` is unchanged.

`refine_trivial` follows the same pattern. Its C (`refineTrivial_satisfies`, `Proofs/Refine/TrivFoot.lean`) certifies `RefineTrivial.Cert` at every call: `Footprint.Sem RefineTrivial.spec` from the call's entry memory, in a memory with the same contents (`SameContents.Same`) as the exit memory. `satisfies_internal`'s record obligation for a registry entry `R` with `R.fn = f` is `S.pre args m → S.post args m t v m' → t = E0 ∧ R.cert ge args m v m'`; for `refine_trivial` it is discharged from the post alone. The model computes HexGraphIso's `refineTrivial` (`RefineTrivial.run_refineTrivial`). The linked bytes realize the footprint semantics (`TrivAsm.triv_native`, `TrivRealize.triv_realize`, `Abi.triv_realizes`, `Abi.triv_bridge`). It uses the same E7 definitions as `refine_cells`, and no new ABI fact.

`bestcell_core` follows it. Its C (`Bestcell.bestcellCore_satisfies`, `Proofs/Bestcell/CoreSat.lean`) certifies `BestcellCore.Cert` at every call; the wrapper `bestcell` keeps its allocations, zeroes `workperm` and `bucket[0..n)` and the workset, fills `struct nv_bc` and calls it. The model computes HexGraphIso's `bestcell` (`BestcellCore.run_bestcell`). The linked bytes realize the footprint semantics (`BcAsm.bc_native`, `BcRealize.bc_realize`, `Abi.bc_realizes`, `Abi.bc_bridge`), with the same E7 definitions and no new ABI fact.

## Named environment models (trusted)

| # | Model | Where | Shared with track 1? |
|---|---|---|---|
| E1 | Lean kernel | — | yes |
| E2 | CompCert's C frontend semantics, memory model, and CompCert4Lean's x86-64 Asm semantics, expansion and printer | CompCert4Lean | yes |
| E3 | System assembler and linker (`cc`, GNU binutils) produce an ELF whose behaviour is a behaviour of the CompCert Asm program, with the external calls realized at the native ABI. Function starts are aligned to 64 bytes, as in track 1's `scripts/build_binary.sh`: the printed compiler output by `scripts/align_functions.py`, and each hand-written routine (`nextelement`, `refine_cells`, `refine_trivial`, `bestcell_core`, `refine_sg_pure`) by one `.align 64` inserted after its `.text`. `scripts/check_align_diff.py` checks both on every link (`--insert` for the routines): only `.align` lines change or are added. The padding lies between functions and is never executed, and the routines' bytes are re-read from the linked ELF (E6) | `link.py` | yes (track 1's alignment line); the routine alignment is new |
| E4 | `c/harness/io_stdio.c` and `c/harness/nv_sys.h`, track 1's trusted block shim (opt/track1 5a02aae0), shared with track 1. `nv_inbuf` and `nv_outbuf` are `NV_CAP` = 32768-byte volatile buffers; the program touches them only by volatile byte loads and stores (CompCert events), and the assumption is that they behave as ordinary memory shared with read(2)/write(2). `nv_sysread(buf, cap)` is `read(0, nv_inbuf, cap)`, retried on EINTR; `nv_syswrite(buf, len)` writes bytes [0, len) of `nv_outbuf` to standard output, continuing through short writes and EINTR; `nv_fail` writes "nv_read: malformed input" to standard error and calls `_exit(2)`. Exit status 3 means an I/O error; exit status 4 means a wrong buffer, a `cap` or `len` outside [0, NV_CAP], which `*_track2_shim_calls_ok` (`SysOK`) proves unreachable for every consistent behaviour. `nv_read`, `nv_read_ints`, `nv_put`, `nv_put_ints` and `nv_flush` are the verified `c/harness/nv_io.c`, compiled with the program. The models are `Statement.extSem` (`SysreadStep`, `SyswriteStep`; `nv_fail` has none, so a call gets stuck) with `Consistent`, `Chunks`, `inRun`, `writes` and `SysOK` in `Statement/Harness.lean`. Plus libc and the linking model | `NautyVerified/Statement`, `NautyVerified/Source/Link.lean` | yes |
| E5 | Kraken x86-64 instruction semantics and decoder at `7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21`, for the 23 instructions of the leaf and the instructions of `refine_cells`, `refine_trivial` and `bestcell_core` | Kraken | no |
| E6 | Extraction of the leaf, of `refine_cells`, of `refine_trivial` and of `bestcell_core` from the linked ELF: `extract.py` (LLVM disassembly compared byte-for-byte with `.text`), the parser under Kraken's nightly (checked by a definitional equality) and `layout.py`. Lean checks the extracted addresses against the ELF's | `extract.py`, `layout.py`, `check.sh` | no |
| E7 | The ABI realization model `Abi.Placement`, `Abi.AtCall`, `Abi.AtReturn`, with the memory images `MemoryIn` (64-bit words) and `BytesIn` (bytes) and the placement property `Separated` (accessible locations have distinct native addresses) (about 60 lines). The trusted claim, a refinement of E3 at the replaced symbol: when the linked program reaches `call nextelement` or `call refine_cells` from CompCert state `State rs m`, the native state at the callee's linked address satisfies `AtCall p rs m` for some placement `p`; and from a native state satisfying `AtReturn p rs' m'` the program continues as CompCert Asm continues from `State rs' m'` | [Abi.lean](Abi.lean) | new; it states explicitly what track 1 assumes implicitly at every libc call |

The assembler run of the leaf, of `refine_cells`, of `refine_trivial` and of `bestcell_core` is **not** trusted. Their bytes are re-read from the linked ELF (E6) and proved under Kraken (E5).

What `AtCall` requires:
- integer registers other than RSP hold CompCert's values (`Vundef` is unconstrained);
- native `RSP + 8` is CompCert's RSP;
- `[RSP]` holds the native image of CompCert's RA;
- every readable 64-bit CompCert word is at its placed address;
- DF is clear.

The memory and placement parts of E7, each a definition of a few lines in
[Abi.lean](Abi.lean), with why the real program satisfies it. Each is a property
of one native state and one placement, so it can be checked against a run of
the linked ELF (for example under a debugger at the call), given the placement.

| Definition | Claim | Why the real program satisfies it |
|---|---|---|
| `MemoryIn` | every readable 64-bit CompCert word `w` at `(b, o)` is the 8 native bytes at `data b + o` | the assembler and linker lay out each global and stack frame contiguously, and the compiled stores write CompCert's encoding (little-endian) |
| `BytesIn` | every readable CompCert byte is the native byte at its placed address | the same, at byte granularity; needed because a routine that writes `int` arrays sees unaligned 4-byte data |
| `PointersIn` | a 64-bit load that yields a pointer `(b', o')` finds the native address `data b' + o'` | pointers are stored as native addresses; a routine that reads array pointers from a struct needs it |
| `Separated` | distinct accessible CompCert locations have distinct native addresses | globals, heap blocks and stack frames occupy disjoint native ranges |
| `SlotApart` | the 8 bytes at native `RSP` (the pushed return address) are not the image of any accessible CompCert location | the caller's CompCert stack frame starts at native `RSP + 8` (part of `AtCall`), and `call` pushes the return address just below it, into native stack that belongs to no live CompCert block (the frames of callees that have returned are freed and have no permissions); needed because a routine that writes memory must not overwrite it |

None of these follows from the facts already trusted: E2 and E3 say nothing about
native addresses, and the leaf does not need `PointersIn` or `SlotApart` (it
reads one row and writes nothing). They are therefore stated as part of E7, and
`Abi.external_bridge` proves that a routine satisfying `Realizes` behaves as
CompCert Asm prescribes under them.

What `AtReturn` requires:
- the PC is the image of CompCert's PC;
- all sixteen integer registers hold CompCert's values;
- memory is realized;
- DF is clear.

XMM registers and arithmetic flags are unconstrained. CompCert treats every one of them as clobbered by a call.

## What is proved rather than trusted

- the whole dense search, refinement, pruning, orbits, canonical form and statistics (the existing CompCert-level proof, re-targeted to the externalized Clight program);
- the leaf's functional correctness on all inputs in its domain. Its result is nauty's `nextelement` (`KrakenPilot.nextelement_correct`, shared `NextSpec`). It preserves memory, callee-saved registers and DF, and returns via the pushed address;
- the CompCert external-call laws (determinacy, memory extension and injection) for the Kraken-defined external (`leaf_external_properties`) and for every footprint semantics (`Footprint.properties`);
- `refine_cells`: the C function satisfies its specification (`RefineCells.refineCells_satisfies`), so every call of it in the verified run is a step of `Footprint.Sem RefineCells.spec`, up to memories with the same contents (`SameContents.Same`); the linked bytes realize that semantics for every input in its domain (`CellsAsm.cells_native`, `CellsRealize.cells_realize`, `Abi.cells_realizes`). The regions it writes must hold plain bytes before the call (`WrittenBytes` in `funSpecB`). For `active`, which it reads as 64-bit words, refine establishes this itself just before the call by storing it back word by word (`Refine/ActiveCopy.lean`); the other written regions are read as bytes. So it is a proved precondition, not an assumption;
- the argument locations CompCert uses for the call (RDI, RSI, RDX), and CompCert's post-call register clobbers (`Abi.undef_caller_save_ireg`).

## Not covered

- The route-(a) files (`Pc*.lean`, `EntryPoint.lean`, `NativeFrame.lean`, ...) are not used by the theorems and are checked only with `HYBRID_ROUTE_A=1`. They would be needed only to remove E3 from track 2. `PcStdioRead.lean`, `PcMainInput.lean` and `pc_stdio.py` still model the byte shim (`nv_getc`/`nv_putc`) and have not been ported to the block shim, so the route-(a) check is expected to fail until they are.
- The sparse harness does not link `naugraph.c`, so it has no `refine_cells`; its track-2 theorem replaces `nextelement` and `refine_sg_pure`, under the two open hypotheses above.
