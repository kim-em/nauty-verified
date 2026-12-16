# Track 2 lead handoff

## State (seventeenth lead): track 2 dense is at its plateau after check42

Lead notes: `.lake/t2-cl/L17/notes.txt` (opt-track2); agent list `L17/agents.txt`; brief `L17/brief_dp6.txt`. Nothing is running. opt/track2 = e824a4dc plus this note.

- **DP6** (`.lake/t2-cl/DP6/REPORT.txt`, measure-only; every count line in `DP6/results.txt`, all runs under `flock ~/.cache/nv-bench.lock`, load < 64 at start): **no candidate, plateau**.
  - Premise: check42 dense 6e2002d3 vs track 3 it15 d34f7a0f (copy `~/track3-scratch/l12/base/dense-d34f7a0f`), counts.py r3, outputs identical: 0.9604 total / 0.9841 geomean (load 59.7 / 55.2), i.e. track 3 runs 4.1% more cycles (2.2% at check41). Track 3's per-instance wins sum to 266 Mcyc (2.5% of B).
  - Candidate 1 (track 3's trivial cell end in count[cell1+1]): bounded by the profile at 0.4-1.2%; it does not touch the dominant `.Lhave` misses; a C-level posp contract change (57 Lean files, 3-6k lines). Not built.
  - Candidate 3 (isautom after ia2): t2 287 vs t3 341 Mcyc; the best phase-2 screen fr4 1.0040/1.0061 (r3, load 56). Dropped.
  - Pair-path removal (np): 0.9995/0.9991. Dropped.
  - What remains, each below the gate alone and each a contract or C change: refine_core per-call O(n) zeroing (1.1%), C I/O nv_read_edges/nv_put (about 1.3%), a port of t3's out-step run t3_rout (<= 1.4%, mixed by family). Track 3's it16 MT2 reworks cells/target, where track 2 already wins; nothing ports.
- **Next**: no further dense or sparse candidate is proposed. The remaining track-2 work is the write-up: one uncached full run (`NOCACHE=1 L16/bin/cleanrun.sh`), the SDE-test upstreaming items, and the write-up items listed below (I/O must be C; stale `Proofs.Refine.NontrivialList`). Cleanup list: L16 HANDOFF's list, plus `DP5/` and `DP6/` (keep their REPORT.txt and results.txt).

## State (sixteenth lead): check41 passed and merged; check42 (ia2) frozen and in proof; olean cache

Lead notes: `.lake/t2-cl/L16/notes.txt` (opt-track2); agent list `L16/agents.txt`. Clean-checkout runner with the olean cache: `L16/bin/cleanrun.sh COMMIT NAME SRCWT` (as L14's, plus `env -u LAKE_ARTIFACT_CACHE -u LAKE_CACHE_DIR`, `HYBRID_OLEAN_CACHE=opt-track2/.lake/t2-olean-cache`, `HYBRID_OLEAN_CACHE_FILL=1`; `NOCACHE=1` for an uncached run).

- **check41 PASSED and MERGED** (7219e2a2, --no-ff from d7bfaa32): clean run at 77dd0a1a EXIT 0 (log `opt-track2/.lake/t2-check41.log` l.360586; 1018888 constants l.360559; 52 fixtures l.285768; axioms l.285764-5), dense `4053f233…` (== gated), sparse `30e7068e…` unchanged. Re-gate `L15/rg41` vs 224a76b9: 1.0324/1.0374 (p16 1.0331/1.0367, a48 1.0332/1.0362). E6 `.lake/t2-cl/E41/`. Outputs `opt-track2/.lake/t2-check41{,.log,-work}`, reports `.lake/t2-cl/c41-reports/`; worktrees and branch removed.
- **DP4** (`.lake/t2-cl/DP4/REPORT.txt`): no dense latency lever left in the hot loops (no xmm round trips); refine_trivial `.Lhave` branch misses dominate. Sparse audit bs2 1.0006/1.0026, sg2 0.9863/0.9997, sg3 0.9916/1.0028, inside the r3 noise: sparse stays parked. pr2 on c41 0.9999/1.0015: dropped. No Kraken extension (refine_core is 6% of cycles).
- **DP5** (`.lake/t2-cl/DP5/REPORT.txt`): track 2 c41 (4053f233) vs track 3 it14 (46259eae), counts.py r3: 0.9778/0.9892, i.e. **track 2 uses about 2.2% fewer cycles than track 3 on dense**. Mcyc t2/t3: trivial 3634/3388, cells 3818/4582, target 1392/1758, isautom 816/366, core 672/498, I/O 364/226. The remaining differences are contract changes (t3's trivial-pass cell-end layout, -7% but mixed by family; refine_core's per-call zeroing, <=1.5%). DP5 ported t3_iaex as ia2 (gate vs 4053f233 r5: 1.0494/1.0422, p16 1.0496/1.0430, a48 1.0503/1.0424; 0 NEW of 70 classes); after ia2 DP5 rates track 2 dense at its plateau.
- **check42 = ia2** (approved): branch opt/track2-c42 (worktree opt-track2-c42) from 7219e2a2, asm freeze f0f89de8 (relinks with check41's clean objects to 6e2002d3; census `L16/census42.txt` 70 classes, 0 NEW). Kit `L16/f42/`. Brief `L16/brief42.txt` (track 3's bug #3, index-only bounds after every stride). Agents K42m (`IaBits.twoPhase_eq_run`, all Dom inputs) and K42a (asm blocks/loops; bounds audit clean).
- **Olean cache** (approved): opt/track2-cache eec05122 (`experiments/hybrid/olean_cache.py`, check.sh module-loop hits/misses, fill at the end of a passing clean run, TRUST paragraph). Keys checked across the c40 and c41 work dirs: unchanged closures get identical keys, and same-key oleans were byte-identical. The write-up build gets one uncached run.
- **Rule added by main (sixteenth lead)**: only one benchmark or gate runs at a time across both tracks; wrap every gate or benchmark run (rg*, DP* measurements) in `flock ~/.cache/nv-bench.lock`.
- **Proof-engineering notes (check42)**: K42m proved `IaBits.twoPhase_eq_run` in about 8 min (2 s private compiles) by porting track 3's `pair_cover`/`maps_fixed`; agreeing the model's shape first (one recursive function per asm loop, with the asm's exit compare as its `if`, plus one-step `_eq` unfoldings) let K42a's loop lemmas line up one-to-one (`loop_cnt`, `loop_rows`, `loop_m`, `loop_rowsA/B`, `loop_word`, `loop_words2`). Kraken's `leaq -1(%rax),%rdx` leaves `x + ofInt 64 (Int64.toInt (-1))` in the state; left as is, kfin's `bv_omega` ran past 60 s and above 16 GB on that block, so K42a rewrites it with a lemma `lea_m1` and gives the `lea` its own block (`blk_dec1`). `decq; js` on a zero budget wraps to all ones, so the count step is split into `blk_c3` (budget >= 1) and `blk_c3z` (budget 0). `0` and `0#64` differ syntactically in jne conditions.

## State (fourteenth and fifteenth leads): check37, check39 and check40 passed and merged; check41 (dense) proved, in integration

Lead notes: `.lake/t2-cl/L14/notes.txt` (opt-track2), one line per event; agent list `L14/agents.txt`. Clean-checkout runner `L14/bin/cleanrun.sh COMMIT NAME SRCWT` (as L13's). Re-gate scripts `L14/rg37/`, `L14/rg39/`, `L14/rg40/` (`mk.sh OUTDIR` relinks the run's own objects in the map's order: `dense0` must equal the run's ELF, `dense_p16` has a 16-byte pad before `dense.o`, `dense_a48` a 48-byte pad after `bc.o`; `run.sh TAG` counts.py 5 rounds each vs the previous check's clean dense ELF, results in `results.txt`). Dev check.sh script: `<wt>/.lake/t2-cl/L14dev.sh`.

- **opt/track2 = 43314daa** (check39 merged on top of check37 merge fd789e7a) plus this handoff commit.
  - check37 (refine_core rA cell scan x4, bestcell_core vJ3f window scan, bestcell D4 8-byte clear in C; clean run at 353c707d, log `opt-track2/.lake/t2-check37.log`, 1012149 constants): dense `ab3c4d8c…`, sparse `30e7068e…` unchanged. Re-gate vs check35 1.0677/1.0301 (p16 1.0672/1.0312, a48 1.0661/1.0297). E6 `.lake/t2-cl/E37/`. TRUST E5 has F37's census and supplementary SDE tests; S39 re-ran all eleven sde tests on a runner built from the pinned tree itself (`sde/run-pin.log`).
  - check39 (CE3: `nv_read_edges` in C in the generated `c/opt/dense_main.c`, c_source/c_guard/export_csyntax diff approved by main; BZ: bestcell_core zeroes workperm/bucket itself, `BestcellCore.zeroWB`, `run_zeroWB`; clean run at 1b04e52d, log `opt-track2/.lake/t2-check39.log`, 1018749 constants): dense `2a6c6759…`, sparse unchanged. Re-gate vs check37 1.0237/1.0445 (p16 1.0239/1.0458, a48 1.0234/1.0439). E6 `.lake/t2-cl/E39/`. Approved trusted diffs: check.sh bc_modules (+BcBlocksQ, BcQ, BcVModel, BcBlocksV, BcVertex), check.sh l.130 `set_option maxRecDepth 100000 in` for the BcDecode rfl; `experiments/hybrid/orphans.py` (whitelist with reason and orphaning commit).
  - Outputs: `opt-track2/.lake/t2-check3{7,9}{,.log,-work}`; agent reports `.lake/t2-cl/c3{7,9}-reports/`. Worktrees and branches c37, c39, cc-c37, cc-c39 removed.
- **check40 (dense), opt/track2-c40, worktree opt-track2-c40**: asm freeze bc913feb = DP2's C2 (`.lake/t2-cl/DP2/`): isautom_core and permset_core visit set bits lowest first, i.e. nauty's greatest element first (`tzcnt`, `xorq $63`, `x &= x-1`); refine_core and bestcell_core zero with VEX.256 `vmovdqu %ymm0,(b,i,1)` (the one new encoding class; SDE test `sde/t40_vmovdqu_ymm_store.S` on both runners). Pre-proof gate vs 2a6c6759, 10 rounds: 1.0256/1.0231 (p16 1.0256/1.0220, a48 1.0246/1.0231).
  - Proofs (all compile privately against C2.elf, axioms standard, no heartbeat raises, no new files): K40i ddd171eb+1288ed42 (`IaAsm.bitsG_eq_bits`), K40p 013e4632 (`PsAsm.bitsLo_eq_bits`, via the order-free `Res`), K40r 0438d102+42aa4d1f+71a88920 (32-byte blocks; Kraken's `vmovq r64,xmm` zero-extends to 512 bits). Lead a711897f: isautom header comment (objdump identical). opt/track2 merged in (9cdd5bc2; merge rather than rebase so cited shas stay valid). TRUST part 1 approved and committed (9bb90f9e): bit-order paragraphs with the two equivalence theorems, CPU paragraph (features unchanged: POPCNT, LZCNT (still in refine_cells), AVX, BMI1, BMI2; no vzeroupper; speed measured on AMD EPYC 9R14 / Zen 4; Intel dirty-upper caveat), E5 sentence.
  - **PASSED and MERGED (fifteenth lead)**: clean run at 9bb90f9e EXIT 0 (log `opt-track2/.lake/t2-check40.log` l.360233; 1018850 constants l.360206; 52 fixtures l.285422), dense `224a76b9…` (== dev == gated), sparse `30e7068e…` unchanged. Re-gate (`L14/rg40`, clean objects vs 2a6c6759, 5 rounds, started by the pre-registered load rule at load 62.9 after an 8283 s wait): 1.0258/1.0224, p16 1.0254/1.0242, a48 1.0248/1.0213. E6 `.lake/t2-cl/E40/` (moved isautom/permset/bestcell/refine_core starts; `xorq $62`, `leaq -2`, and VEX.L cleared in bc `.Lbz` and rc `.Ly2`, each rejected in its block). TRUST part 2 86779245; merged 14349617. Outputs `opt-track2/.lake/t2-check40{,.log,-work}`, reports `.lake/t2-cl/c40-reports/`; worktrees and branch removed.
- **check41 (dense), opt/track2-c41**: DP3's c4d (`refine_cells` keeps `next = count[cell1]` in a GPR per mode). Freeze 5d65e0f5 (census 138 classes, 0 NEW), K41 proof 641301f0..556beeef, TRUST part 1 77dd0a1a (approved). Pre-proof gate vs 224a76b9: 1.0325/1.0368 (p16 1.0329/1.0365, a48 1.0322/1.0355). Clean run at 77dd0a1a in `opt-track2-cc-c41`; then E6 on the clean ELF, re-gate `L15/rg41` vs `.lake/t2-check40` 224a76b9, TRUST part 2, re-merge of opt/track2 (docs-only diffstat for main), merge.
- **Rules added by main (fifteenth lead)**: one full `check.sh` per candidate, a clean-checkout run at the proof commit, with no separate dev run. Later commits touching only TRUST.md, README, SHA256SUMS, sde logs or LEAD-HANDOFF need no rerun; send main `git diff --stat <checked>..<final>`. At most 2 heavy (>20G) Lean jobs at once. E6 tampered statements go in small files that import the built .olean, not re-elaborated *Programs files. Run every `check.sh` under `env -u LAKE_ARTIFACT_CACHE -u LAKE_CACHE_DIR`: `~/.zshenv` enables Lake's artifact cache, and a restore from it once left the Kraken parser's `Kraken/Parser.olean` missing (c41's first clean run, `L15/c41-clean1-failed.log` l.203474). Do not edit `~/.zshenv`. An olean cache for check.sh's module loop (opt-in, filled only by clean EXIT-0 runs, keyed by the import closure, hits logged) is approved for check42 on (branch opt/track2-cache); the write-up build gets one uncached full run.
- **Next candidates**: DP3 (`.lake/t2-cl/DP3/`) searches the C2 base (branch misses in refine_trivial .Lhave and refine_cells, isautom .Lbits). DP2's not-prototyped list (nv_put two digits per division needs mulhi; SWAR nv_read_edges needs SWAR lemmas without bv_decide; refine_core SIMD compares need pcmpgtd/movmskps, absent in Kraken). Sparse is parked (SP1/SP2 best 1.011-1.019, no gate); DV (dv3) and RC are recorded fillers.
- Write-up items: input bytes exist only as volatile-load events in `Footprint.Sem`'s world (`inStep`), so an asm leaf cannot read `nv_inbuf`, and I/O speedups must be C (c_source/c_guard); `Proofs.Refine.NontrivialList` is stale since 1fc30cac (whitelisted, not built by anything); the supplementary SDE tests could be upstreamed to Kraken.

## State (thirteenth lead): check36 and check35 passed and merged; check37 (dense) in proof

Lead notes: `.lake/t2-cl/L13/notes.txt` (opt-track2), one line per event; agent list `L13/agents.txt`. Clean-checkout runner `L13/bin/cleanrun.sh COMMIT NAME SRCWT` (fresh detached worktree `opt-track2-cc-NAME`, reflinks only `.lake/build`, `.lake/packages`, `.lake/CompCert`, records HEAD and an empty porcelain, runs check.sh under flock; main's conditions). Re-gate scripts `L13/rg36/`, `L13/rg35/` (`mk.sh` relinks the clean run's own objects in the link map's order, checks the sha, adds a 16-byte pad object before and a 48-byte one after the new objects; `run.sh` counts.py 5 rounds each, sequential).

- **opt/track2 = 263f352e** (check35 merged on top of check36 merge 970e96d0) plus this handoff commit.
  - check36 (5dfae722; clean run at 922fee8d, log `opt-track2/.lake/t2-check36.log`): dense `5879bf89…`, sparse `30e7068e…`; re-gate vs check34 sparse 1.0547/1.0513 (p16 1.0545/1.0498, a48 1.0545/1.0520), dense 1.0127/1.0210 (p16 1.0130/1.0198, a48 1.0125/1.0215). E6: `.lake/t2-cl/E36/`.
  - check35 (2ce06a49; clean run at 796cfd06, log `opt-track2/.lake/t2-check35.log`, 1011280 constants): dense `1361ad3c…`, sparse unchanged `30e7068e…`; re-gate vs check36 dense 1.0663/1.0653 (p16 1.0667/1.0665, a48 1.0670/1.0658). E6: `.lake/t2-cl/E35/`.
  - Trusted diffs approved and in: check.sh CellsPrograms header (maxRecDepth/maxHeartbeats as SgPrograms), CellsDecode rfl `set_option maxRecDepth 100000 in`, Cells module lists (+CellsCountLoop, CellsSplitBlk, CellsTwoBlk, CellsTwo); check36's dispatch_entries.py, link.py, check_trust parserOnly, Abi one line; TRUST E3 (dispatch relocations only, sufficient because the Clight route to cheapautom[_sg] is the table entry), E5 (check35 cmov32/subl r32 + inc forms with supplementary SDE tests), E6 paragraphs for check35/36, sparse CPU line names AVX.
  - New tracked dir `experiments/hybrid/sde/`: exact-form tests run natively and under Intel SDE 10.13.1 with asm_tests.py from Kraken 3ed6ee76 (clauses identical to the pin), README, run.log sha 40c451a4…. Main's rule: decode rfl is not semantic coverage; new operand forms need such tests (method: `.lake/t2-cl/S37/`, `.lake/t2-cl/F37/`, `~/track3-scratch/l12/forms/`).
  - Outputs: `opt-track2/.lake/t2-check3{5,6}{,.log,-work}` (reflinks of the clean runs; the -work modules are warm kits). Agent reports: `.lake/t2-cl/c3{5,6}-reports/`. Worktrees c35, c36, cc-c35, cc-c36 removed, branches deleted.
- **check37 (dense; approved by main: rA + vJ3f + D4 as C)**: branch opt/track2-c37, worktree opt-track2-c37 (head 1960c1a8 = proofs + merge of opt/track2 263f352e). Proof brief `opt-track2-c37/.lake/t2-cl/K37/brief_proof.txt`.
  - Asm freeze 991caaf9: refine_core.S = RT rA, bestcell_core.S = BC vJ3f (objects relink to M37's AJ ELF ee5aa0bd).
  - D4 (bestcell's clear by 8-byte stores via `long *`, C, approved incl. alignment from existing DynAt/ArrayAt offset-0 facts): af8a772a (generator), cb736cf0 (locals renamed wp/b, no re-approval needed), 5d44f603 (proof, Proofs/Bestcell/ZeroLong.lean). Real-output estimate (ccomp loop spliced) vs AJ 1.0108/1.0110. K37d's snapshot regeneration finished (its `.lake/t2-cl/K37d/b3.log` EXIT 0) but `Build/Snapshot/Dense/NaugraphBestcell.lean` is regenerated and UNCOMMITTED; `lake build NautyVerified.Statement.Final` not yet run. K37d stalled after that job and is finished.
  - Kraken proofs done (private compiles vs AJ.elf kits, std axioms): K37r 291e10a4 (Rc*, no new modules), K37b d9210aed..d389ebb1 (Bc*; new modules in this order: BcBits BcModel BcState BcStep BcNative BcSpec BcSpecProof BcBlocksA BcBlocksB BcBlocksC BcBlocksQ BcLoops BcRow BcPair BcQ BcOuter BcWindowA BcWindowB BcVModel BcWindowC BcBlocksV BcVertex BcWindow BcAsm BcRealize BcBridge; per-theorem heartbeat/recdepth raises, and file-level maxHeartbeats 1000000 in BcBlocksQ/BcBlocksV following the Bc block-file convention: tell main in the trusted diff).
  - Coverage (F37, `.lake/t2-cl/F37/REPORT.txt`): 4 new encoding classes (incl 4(%r14,%rcx,4); incl (%r14,%r11,4); leaq (%rdx,%r9,4),%rsi; movl %eax,d(%rsi,%rcx,4)), all covered by exact-form native+SDE tests (S37's + F37's), PASS; F37's proposed E5 passage in its REPORT. Copy F37/sde/{*.S} + run.log into experiments/hybrid/sde/ at integration (README table).
  - Early measurement (M37b, approximate base): bundle vs B36 1.0685/1.0307 (p16 1.0727/1.0362, a48 1.0686/1.0319); AJ (rA+vJ3f) 1.0547/1.0215. Gate at integration: >= 5 rounds x 3 alignments vs check35 dense 1361ad3c from a clean checkout, D4 on the real CompCert4Lean output; fallback rA+vJ3f if D4 underperforms.
  - Remaining: commit the snapshot; full `lake build` (Final + SparseFinal) under flock; check.sh trusted diff (Bc module copy/compile lists + any Programs header if BcPrograms needs it) to main; TRUST diff (E5 from F37, artifact, E6 with a moved start + a corrupted instruction in each of refine_core's scan and bestcell_core's new loops); dev check.sh; clean run (L13/bin/cleanrun.sh); re-gate (L13/rg35 pattern, base = check35 dense, pads around rc.o and bc.o); E6 agent (E35/E36 pattern); merge; remove worktree.
- **Running agent**: K37i (abf1b58dfacb698c0), check37 integrator in opt-track2-c37 (scratch `.lake/t2-cl/K37i/`): (1) rerun K37d's snapshot regeneration, commit NaugraphBestcell.lean only if byte-identical; (2) full lake build; (3) check.sh Bc-module-list trusted diff to the lead, for main, before commit; (4) dev check.sh `.lake/t2-c37.log`. It reports to the thirteenth lead's id (aa5ba5356de8ce33a) and falls back to main: the next lead should send it its own id first. All other L13 agents are finished.
- **Process notes**: main relays decisions; agents near 250k tokens stall silently after a background job (K37d): check transcripts. counts.py takes ~25-45 s per 5-round dense run now. perf record is throttled on this host (~1800 samples/s): use perf stat. zsh does not word-split: write multi-argument scripts as bash files (M37 failed on this).
- **Write-up items**: the pinned Kraken suite has no `inc` test at all; upstream the S37/F37 tests (inc, 32-bit cmovcc, subl r32,r32, lea/mov with REX.X SIB) to Kraken.

## State (twelfth lead): check35 (dense) and check36 (both) in proof

Lead notes: `.lake/t2-cl/L12/notes.txt` (opt-track2), one line per event; agent list `L12/agents.txt`; briefs `L12/brief_common.txt` (measurement), `opt-track2-c35/.lake/t2-cl/K35/brief_proof.txt`, `opt-track2-c36/.lake/t2-cl/K36/brief_proof.txt` (proof). Profiles of check34 vs track 3: `L12/prof/` (per function and per label). Relink scripts `L12/bin/{dlink,slink}.sh` (byte-identical check34 rebuilds; base objects `L12/base/`).

- **opt/track2 = 9dca56cb** (check34) plus this handoff commit. Nothing merged yet by this lead.
- **Running agents report to the twelfth lead (a2d904574c02b829c)**: send each your id first. K35c adf3fd020969c991e (check35 loops/integration), K36j a94b20a4a35aa4fb0 (isautom_sg wrapper + Dispatch), K36z aea5f1ae745375a49 (check36 integrator). All others are finished (reports under each worktree's .lake/t2-cl/<NAME>/REPORT.txt; measurement reports under opt-track2/.lake/t2-cl/{CL,RT,BC,IR,SA}/REPORT.txt).
- **check35 (dense)**: branch opt/track2-c35, worktree opt-track2-c35. Frozen asm 424f7d31 = CL variant B of refine_cells (equality-first lazy min/max in the four count loops + two-valued split path); ELF b6631294 (copy `.lake/t2-cl/d35`). Counts vs check34 (CL, 5 rounds): 1.0669/1.0671, alignments 1.0633/1.0636 and 1.0666/1.0671. Exact memory (differential harness CL/diff/h.c).
  - Proof: K35b DONE (split path, 912b9286: CellsSplit + new CellsSplitBlk, CellsTwoBlk, CellsTwo; exact cell_split statement c35 .lake/t2-cl/K35b/stmt.txt). K35a STALLED at 16:16 (hung in a kit generation loop; stopped by main; no commits; its kit .lake/t2-cl/K35/w may hold partial/malformed files). **K35c (adf3fd020969c991e) RUNNING** since 17:25: delete split blocks from CellsBlocksC, count loops, CellsOuter/SpecProof/Asm/Realize/Bridge, downstream (Rc*/Triv*/Bc*/Ia*/Ps*/Pu* address moves; refine_trivial moves 0x40abc0 -> 0x40ae40).
  - Remaining after proofs: trusted diff (check.sh header + modules), TRUST (E5 wording from sde35.txt, artifact sha, addresses, E6), clean-checkout build, check.sh full run, E6 (moved start + split-path instruction corruption rejected by the proof), >= 5-round re-gate at several alignments vs check34 dense b039721a, report to main, merge.
  - Main's conditions: SDE coverage listed in E5 (decided: option 1, wording in L12/sde35.txt, verbatim); re-gate frozen bytes >= 5 rounds at several alignments; E6 with a split-path instruction corruption.
  - Trusted diff items (approved in principle): check.sh CellsPrograms header `set_option maxRecDepth 100000` / `maxHeartbeats 4000000` (as SgPrograms); module list + CellsSplitBlk CellsTwoBlk CellsTwo before CellsSplit.
- **check36 (sparse target, dense too)**: branch opt/track2-c36, worktree opt-track2-c36. Composition approved by main: isautom_sg_core leaf (asm 846d7932, x2 unrolled) + C wrapper + C core; cheapautom leaf (asm c4f7f6a4, both flavours; sparse links the same bytes as cheapautom_sg via objcopy --redefine-sym); nv_read/nv_read_ints pure-C fast path. Measured (IR/b36, ccomp 3.17 build): sparse S36 1.0588/1.0545, 1.0570/1.0551, 1.0546/1.0534; dense D36 1.0129/1.0203.
  - Generator diffs approved: ef68e599 (nausparse iasg stage), e9f0fb56 (nv_io fast read).
  - Proofs: K36c cheapautom DONE (b670d8ee..4674c076; proposals K36c/proposal/). K36i isautom_sg Kraken side DONE (ig_native, loop_isautom; handoff K36i/HANDOFF.txt) -> **K36j (a94b20a4a35aa4fb0) RUNNING**: IgRealize done (510c5a2a); now the isautom_sg C wrapper proof (the only failing module of K36k's full build: Proofs/Sparse/Isautom/Satisfies.lean:407) + Dispatch/Sparse/Fns. K36k DONE (C core isautomSgCore_satisfies, recorded entry 11 at 4c12a6f0, re-pins 6d23b3a5; full lake build 3336/3337). K36r DONE (e9f0fb56, fa924b2c, 89bac65e, 0ba9e2ec; condition (2) lemmas in Proofs/IO/ReadFast.lean). **K36z (aea5f1ae745375a49) RUNNING**: integrator; textual integration of all three externals done (uncommitted; it keeps wip.patch), adds cheapautom as recorded entry 12, new trusted script experiments/hybrid/dispatch_entries.py (negative bit-flip test exits 1), Abi.lean one line + check_trust parserOnly (approved to edit on branch; exact diffs to main).
  - Remaining: K36j + K36z compile green; trusted/TRUST diffs to main; frozen C4L build from a clean checkout; re-gate >= 5 rounds x 3 alignments (sparse >= 1.02 both, dense >= 0.995) vs check34; check.sh full; E6 both ELFs (incl. a corrupted instruction in isautom_sg_core / cheapautom rejected by the proof, dispatch_entries bit-flip); merge. check35 and check36 both touch dense; merge whichever passes first into opt/track2, then rebase/merge the other and redo its layout-dependent parts and its re-gate vs the new base.
  - Main's conditions: (1) gate only on a >= 5-round re-gate of the frozen CompCert4Lean build from a clean checkout at 3 alignments (sparse >= 1.02 both; dense >= 0.995); (2) fast-path lemmas (done by K36r: pk_loads, pk_no_syscall, syscalls_pk_append, wp_fastP/FastFrame, At.pk, consumes_fast); (3) c_source, trusted and TRUST diffs at freeze (E5 new forms: none expected; E6 both ELFs). cheapautom is reached only through dispatch tables (indirect call): approved direct route with TRUST E7/E3 prose widened, PLUS a layout/E6 check that the dispatch-table .quad entries equal the proved routine's address (both ELFs), recorded in E3.
- **Parked dense parts (check37 candidate, gate vs check35+36 dense)**: RT rA (refine_core cell scan x4, no new forms; 1.0228/1.0110, RT/rA.S), BC vJ3f (bestcell_core; 1.029-1.032/1.011-1.014; BC/vJ3f/bc.S), BC D4 (bestcell C clear 8-byte unrolled, naugraph.c; 1.0067/1.0093). Stacking vs check35 B: B+rA+J3 1.0530/1.0197; J3+D4 1.0399/1.0194. RT r3 adds ymm vmovdqu zeroing (+0.6%, a new form: ask main only if needed).
- **Dropped**: refine_trivial micro-variants (all 0.98-1.001, mispredict-bound; RT/REPORT.txt); input copy + asm parse (ALU-bound, 1.003); testcanlab/distvals leaves (~0.4% for ~5k lines); updatecan (+0.5% for ~2.2k lines, not needed).
- **Write-up items**: indirect-call externals (dispatch tables) are supported by the framework unchanged; upstream SDE tests for 32-bit cmovcc and subl r32,r32; pure-C input fast path (also relevant to decision 11 / track 1 option a).
- **Worktrees**: removed opt-track2-c33b. opt-track2-io kept (warm check34 build in .lake/t2-check34-work, used by kits). New: opt-track2-c35, opt-track2-c36 (.lake reflinked from io).

## State (eleventh lead): check32, check33 and check34 passed and merged

Lead notes: `.lake/t2-cl/L11/notes.txt` (opt-track2), with a line per event. Briefs: `L11/brief_common.txt` (measurement),
`L11/brief_proof_c33.txt` (proof agents' rules). Profiles of check32/31: `L11/prof/prof32.dense.txt`, `prof31.sparse.txt`.

- **opt/track2 head: ca478454** (fast-forward to opt/track2-io; this handoff commit follows it). Nothing is running. No sub-agents are live.
- **Artifacts for the next frame**:
  - dense check34 `opt-track2/.lake/t2-check34/external/dense-hybrid` (copied from opt-track2-io) (`b039721a…`);
  - sparse check34 `opt-track2/.lake/t2-check34/sparse-external/sparse-hybrid` (`1dbf7173…`);
  - log `opt-track2/.lake/t2-check34.log`.
  - check33 (`44668f13…`, sparse unchanged `740105ab…`) is copied to `opt-track2/.lake/t2-check33{,.log}`.
- **check32** (dense permset_core leaf in asm, `be314ffa…`): accepted, commit 1ed7f47e.
  - E6 rerun: `L11/neg32`.
  - Counts: c32 vs check31 dense 1.0238/1.0537; c31 sparse rerun 1.0479/1.0212 (`L11/cnt`).
- **check33** (dense, commit 2ce9b93a, merged e3f1b946).
  - `refine_trivial` vTn (Y2): the `shlx`-to-sign membership test, a rotated loop, a 4-element chunk, r<4 tails, a pair fast path; proved by T1.
  - `refine_cells` ow2nm (Y1): longcode in r15; a one-word mode; a pair mode for 2-member splitters (`popcnt` = 1 on both end words, `lzcnt`/`tzcnt` name v1/v2, `jae` on v2 >= n); proved by CP, with a new module `CellsPair`.
  - The pair mode needs graph symmetry. G1 added `RefineCells.Dom.symm`, derived from the input graph by `rowsOf_symm` through `Refine.GSymm`, new file `NautyVerified/Proofs/Refine/GSymm.lean`. Statement and trusted files are unchanged.
  - Quiet counts (`L11/cntQ`, `Y1/q`):
    - vs be314ffa: 1.0768/1.0645 cycles;
    - ow2nm's increment over vTn alone: 1.0293/1.0322;
    - padded ow2nm variants: at least 1.0237/1.0259.
  - CPU: dense now POPCNT, LZCNT, AVX, BMI1, BMI2.
  - E5 adds `jae`. Main approved it; its coverage comes through the `setnc` SDE test, the same CondCode.nc.
  - E6 (`L11/neg33`) adds a corrupted instruction inside a proved routine: `jae`->`jb` makes `CellsEnds.blk_pairv` fail.
- **check34** (both programs, commit ca478454 on opt/track2-io, fast-forwarded into opt/track2).
  - `nv_put_core`: the decimal conversion of `nv_put_ints` (c/opt/nv_io.c) in asm (Y4 spF1, re-frozen 9e2e4e5e with wrap-free exits).
  - Proofs:
    - IK: Kraken side, PuAsm/PuRealize;
    - IC/IC2/IC3: the C and the nv_put_ints wrapper; `putIntsSpecB` was relaxed, with a `PisOk` invariant;
    - IC4: design F, nv_pis as a search fixed global (`NautyEnv.pis`, `FixedG.pis`);
    - PU: the hybrid integration, 10 trusted diffs approved by main.
  - Counts vs check33 (`L11/cnt34`, quiet dense `L11/cnt34q`):
    - sparse: 1.0422/1.0413 (target flavour, passes);
    - dense: quiet rerun at load ~76-82 1.0024/1.0010 (instructions 1.0039/1.0049) (neutral; the rule is >= 0.995 for the non-target flavour).
  - E6 (`L11/neg34`) on both ELFs: a moved start; the loop back-edge `jne`->`je` makes `PuBlocks.blk_more` fail (dense) and `sparsePuProgram_eq` fail (sparse).
- **Worktrees left**:
  - `opt-track2-c33b` (opt/track2-c33b, merged; its `.lake/t2-check33b-work` modules are used by `L11/neg33/lp.txt`);
  - `opt-track2-io` (opt/track2-io, merged; check34 outputs live there).
  - Both can be removed (`git worktree remove`, then `branch -d`) once the next lead has copied what it needs. check34 outputs are already copied to `opt-track2/.lake/t2-check34{,.log}`.
  - Removed: c31, sg, ps, c32, c33.
- **Loose ends**:
  - `scripts/env/genenv.py` does not know the new `NautyEnv.pis` field (Env.lean had already drifted from it).
  - The freeze commit message 1bd1fc2a wrongly says longcode is in xmm12; it is in r15. TRUST says r15.
  - No jae-specific differential test: the host has no Intel SDE, and Kraken's runner exe is not built.
- **Next candidates** (unmeasured on the check34 base; measure first with `L11/brief_common.txt`):
  - the dense `bestcell` body beyond `bestcell_core`;
  - the sparse `distances_sg`/`bestcell_sg` remainder;
  - the track 1 rebase (candidates section below).
  - Re-profile check34 first: `L11/prof` has the method.

## State (ninth lead): check30 running; check31 (sparse) and check32 (permset) proved off-tree

Lead notes: `.lake/t2-cl/L9/notes.txt` (opt-track2); sub-agent briefs `L9/brief_{common,proof,ps,sg}.txt`.
Profiles of check29: `.lake/t2-cl/L8/prof/prof29.{sparse,dense}.txt`; per-instruction tool `L9/bin/fnpc.py`, `L9/bin/lab.py`, outputs `L9/pc/`.

- **check30 (dense) RUNNING at handoff**: worktree `opt-track2-c30`, branch opt/track2-c30, clean tree at fd5ead36, log
  `opt-track2-c30/.lake/t2-check30.log` (work `.lake/t2-check30-work`, out `.lake/t2-check30`), started ~00:30 UTC,
  ~343k lines and no EXIT yet at 02:2x. Main verifies it. After EXIT 0: refresh TRUST artifact lines and SHA256SUMS,
  E6 negative test (`.lake/t2-cl/L8/neg/` pattern) since three dense routines changed, counts vs check29.
  - Asm frozen c1313856 (all main-approved): `isautom_core` iaV4 (bsr/mov/shl/xor/xorl -> `lzcntq; movq %r14,%rdx;
    shrq %cl,%rdx; xorq`, r14 = 1<<63 kept in xmm4), `refine_core` rcX (16-byte VEX.128 `vmovdqu %xmm0` zeroing blocks
    before the 8-byte loops), `refine_cells` cellsU (.Lword unrolled by 2, odd word peeled).
  - Proofs: PIA 46d2e367 (Ia*), PCL 9f4c0905 (Cells*, pc >= 59 +12), PRC 678e5eac + fd5ead36 (Rc*, old >= 40 +24; RcStep
    has kspec storeAvxMapped). Bridge statements unchanged; private full dense compile through Track2 had standard axioms.
  - TRUST 76cc001f: dense requires LZCNT (ABM) and AVX (AVX already needed by VEX vmovq); E5 lzcnt (Semantics.lean 747,
    test_lzcnt.S) and vmovdqu xmm store (test_vmovdqu.S). Host flags abm avx avx2 bmi1 bmi2.
  - Stand-in measurement of the frozen combination (D1, `.lake/t2-cl/D1/c30/dense-hybrid`, sha f912bc8d...): cycles
    1.1115 total / 1.0829 paired vs check29 dense (instructions 1.0168/1.0096). Alone: iaV4 1.067/1.055, rcX 1.020/1.010,
    cellsU 1.019/1.017.
- **check31 plan (approved)**: check30 + merge opt/track2-sg (worktree `opt-track2-sg`), sparse only, disjoint files.
  - Asm 06fb4d37 (S1 a8 with ja): CELLSTART rotated, .Lth and .Lnti unrolled by 2 (odd entry at the second half,
    `testq $1,%rcx`, `subl $2,%ecx; ja`), .Lndrun rotated. Counts vs check29 sparse 1.0474/1.0239 cycles
    (alignment robustness of a8: median ~1.048/1.022). `subq $2,%rcx` instead costs ~1% by layout (+2 bytes): keep subl.
  - Proofs PSG 8068a86c, b47395e1, 9708ef52 (Sg* only; numbering: [37,131)+1, [146,169)+17, [182,189)+31,
    [202,371)+44, [379,..)+46; .Lmain 38, .Lend 966, .Lbm 979). sg_bridge standard axioms (private compile).
    Dev ELF `.lake/t2-cl/L9/sg/sparse-ja`.
  - TRUST for check31 (main's instructions): add to E5 `subl $imm8, r32` (main-approved; SDE test
    `Kraken/X64/Test/asm/test_32bit_ops.S` line 25 `subl $50, %edx`) and note the unsigned back-edge `ja` (already in E5);
    add a short history note: **the proof caught a bug**: S1's a8 used `incl %ecx` for odd degree then `subl $2; jg`; for
    d = 2^31-1 the count becomes 0x80000000 and the signed jg exits after one neighbour. The frozen spec allows such d, so
    PSG could not prove it; fixed by jg -> ja (2 opcode bytes, same layout). Record the same in this handoff's Lessons.
  - Merge c30 and sg: TRUST.md is changed only on c30 so far; check opt-track2-sg's .lake/build was stale for RefineSg
    Model (PSG rebuilt 27 targets).
- **permset leaf (check32)**: worktree `opt-track2-ps`, branch opt/track2-ps (off 3f7fb7b3, NOT yet merged with c30/sg).
  - Frozen (main-approved): model/spec c582554e (`NautyVerified/Proofs/PermsetCore/{Model,Spec,FunSpec}.lean`, trace
    check 0 mismatches), asm 78ea4832 (`experiments/hybrid/asm/permset_core.S`, lzcnt the only new instruction).
    Disjointness of set1/set2/perm is enforced by `Footprint.Sem.exec` (Footprint.lean:364), Dom unchanged.
  - C side (PSA) done, full lake build green at acddec9f: cc19d97b (c_source.py/c_guard.py, main-approved),
    8fbbacd3 (C patch, regeneration, pins genv_next 328, permsetCore block 196, 8th recordedFunctions entry),
    7db2e3e5 (permsetCore_satisfies), 027f0eb5 (run_hex), c9da1762 (callSpec), 9375eaf8 (callers), acddec9f.
    set2's entry words are proved to load as longs (Alloc.LongsOk.slice / Graph.RowsAt.row), which wide regions accept.
  - Kraken side (PSB) done: ba8a3dba, 876e0ad0, `Abi.ps_realizes` from `PsAsm.ps_native`, standard axioms.
  - **Open: hybrid pipeline integration** (seventh replaced dense routine, precedent 5d66a72d for refine_core, 1bc36fae
    for the Abi line). Handoff: `opt-track2-ps/.lake/t2-cl/PSA/REPORT.txt` (item 5: SameXi.lean:225/244,
    SparseExternalClight.lean:32/50/646, ExternalClight.lean:678, Mixed.lean:223; psName/psSignature in
    ExternalProgram.lean; pins) and PSB's drafts `opt-track2-ps/.lake/t2-cl/PSB/{check.sh.diff,abi_link.diff.txt,
    PsBridge.lean.draft}`. Trusted, needing main's approval of the diffs before use: ExternalPipeline.lean, Abi.lean
    (dispatch case + ps_bridge conjunct in Track2), ExternalProgram.lean, link.py, check.sh, TRUST.md. Do it on top of
    check31 (merge opt/track2-ps into the check31 branch first; pins may move: rerun the PSA REPORT regeneration steps).
  - D1 estimate on top of the check30 bundle: +2.4% total / +5% paired dense.
- **Measured and dropped**: R1 input parsing in asm (asm may not read nv_inbuf; the C copy costs most of the gain;
  bound ~1.01/1.00); W1 output digits (best 1.021-1.025 sparse, many new instructions + a .rodata table, parked);
  iaV2 (LSB-first, needs an order proof), rcZ ymm (+0.4-0.6%, not worth a 256-bit E5 form), trivX, cellsU4,
  isautom_sg asm (<= 1.7%), branch-free CELLSTART/.Ltdl (lose). Reports: `.lake/t2-cl/{R1,W1,D1,S1}/REPORT.txt`.
- **Worktrees open**: opt-track2 (lead, opt/track2 at 3f7fb7b3 + this handoff), opt-track2-c30 (check30), opt-track2-sg,
  opt-track2-ps. No agents running.
- Pitfalls: copied `.lake/build` can be stale for some modules (rebuild under the lock); check.sh inserts `.align 64`;
  layout alone moves sparse counts by 2-8%, so measure edits at several alignments and keep byte sizes when possible.

## State (eighth lead): check29a (static link) and check29 (sparse bitmap sort) passed

- **check29a** (opt/track2 15510c9e, log `.lake/t2-check29a.log`: axioms lines 341382/341388, trust 341393, EXIT 341415;
  committed 314a9da2): both hybrid ELFs are static and freestanding with track 1 G1's `c/harness/start.S` (4a9d775e…)
  and `nv_rt.c` (9ba84c3b…), byte-identical to opt/track1 38e4a8fd. Dense `34daf98b…`, sparse `124df858…`.
  - Tooling (main-approved): link.py `static_link` (G1 flags, sha check of the runtime, `nm -u` empty, no
    INTERP/TLS/DYNAMIC, runtime defines everything the program objects and linked libcompcert members need,
    `{kind}-static.json` receipt); check.sh repeats the guards, runs dense and sparse fixtures (exit 0, empty stderr,
    scratch `$out/fixtures-tmp`), gates zero.py/ZeroDecode behind HYBRID_ROUTE_A (it expects malloc@plt; route A is
    dynamic-only); replay.py requires exit 0 and empty stderr. Only libcompcert member linked: i64_dtou.o (no refs).
  - E6 negative test on the static ELF: `.lake/t2-cl/L8/neg/` (table in TRUST.md).
  - Wall (P1 wallcmp.py, 7 rounds): sparse 1.031/1.126 vs check27a, dense 1.014/1.058 vs check28; cycles ~flat.
- **check29** (opt/track2-bm 0eddecab, log `.lake/t2-check29.log` (artifacts `.lake/t2-check29/`; agent notes in `.lake/t2-cl/bm-scratch/`):
  axioms 267759/267760, fixtures 267763, trust 342012 (982093 constants), EXIT 342034; TRUST/SHA256SUMS 517d788f;
  opt/track2 fast-forwarded to 517d788f). Sparse `42a4ad84…`, dense unchanged.
  - `struct nv_sg` gains `long bm[64]` at 480 (size 992; also in c_source.py SG_STRUCT). Spec cee50f27: struct region
    `[148, 992)`, `decode` requires bm = 0, `encode` passes bm through. C: `SgZero` 4th conjunct of `SgArgOk`
    (Proofs/Sparse/Refine/Wide.lean), SgPerm 992, MemOk.bm (B1, 323db45c..3e5f1691).
  - asm a835c147: `.Lsort` dispatches `cmpl $8; jge .Lbm`; `.Lbm` (933-984) bitmap sort over a 64-word window, each word
    zeroed as read, else `.Lshell` (207). Proof: SgBm*.lean (B3: `part_bm : BmPart`, `hits_facts` = distinct + range
    from the vm1 marks), SgSort `part_sort` (B4), +3 renumbering of instructions >= 205.
  - Gate (B0, `.lake/t2-cl/B0/r/`): zero discipline (i) (Dom requires bm = 0) fastest: vs (ii) C zeroing 1.002/1.006,
    vs (iii) asm zeroing window 1.001/1.002.
  - Counts of check29 sparse: vs check29a cycles 1.095/1.042, vs check27a cycles 1.100/1.086, wall 1.103/1.162.
  - TRUST: bm zero at exit stated; BMI1/BMI2 required (tzcnt, shlx; host `bmi1 bmi2`); E5 names tzcnt/shlx (SDE tests
    test_tzcnt.S/test_shlx.S at the pin; cmov and `or` to memory were already used).
- Pitfalls: fixpins misses facts written `(globalenv sparse.locals)` (Proofs/IO/WriteLink.lean) and rewrites the dense
  half of IOBlocks.lean wrongly; Kraken `leaq -1(...)` leaves `BitVec.ofInt 64 (Int64.toInt (-1))`, rewrite with
  `add_m1` (SgBmBits) before the next ALU step or the kernel hits deep recursion; check.sh must not be edited while it
  runs (bash reads it incrementally).
- Worktrees: opt-track2-bm, c28m and int removed (all merged); only opt-track2 remains. Lead notes `.lake/t2-cl/L8/notes.txt`.
- **Profiles running at handoff** (started by the eighth lead, script `.lake/t2-cl/L8/prof/prof.sh`, background, no PID
  file): check29 sparse vs gcc stand-in (P1/g28/sparse) and track 4 (P1/t4sparse), 3 rounds, `--period 2000000`, output
  `.lake/t2-cl/L8/prof/prof29.sparse.txt`; then dense (vs P1/g28/dense, P1/t4dense), 2 rounds, output
  `.lake/t2-cl/L8/prof/prof29.dense.txt`. Each file ends with `EXIT n` when done. Read them for the next candidate.
- Cleanup: opt-track2-bm is already removed (`git worktree remove`, `branch -d`, after copying artifacts); nothing pending.
- Next candidates (from P1's profile, `.lake/t2-cl/P1/`): dense refine_core vs gcc (1365 vs 815 Mcycles, cause
  unknown), refine_trivial 4273, isautom_core 2062; sparse bestcell_sg_core 743, nv_put_ints 584. Re-profile on the
  static ELFs first.

## State (seventh lead): check28 passed (dense `refine_core` in asm, route B)

- **check28 passed** on opt/track2-int 482d0501 (clean tree), merged into opt/track2 at 23686a9c;
  artifact lines and SHA256SUMS at 4601aeef. Log `.lake/t2-check28.log` (copied from opt-track2-int):
  line 267136 `densenauty_track2` axioms [propext, Classical.choice, Quot.sound], line 341388 "trust check
  passed: 981622 constants", line 341408 `EXIT 0`. Artifacts `.lake/t2-check28/`. Dense
  `0dafe4ff6dd99046869231076224c9c124415dfc3e782d30b65952987b49199d`, sparse unchanged `1297f239…`.
- **Counts vs check27 dense** (`5cd45c57…`, 149 instances, 3 rounds, `.lake/t2-cl/L7/de28_vs_c27.json`):
  cycles 1.034x total / 1.024x paired geomean, instructions 1.069x / 1.042x, utime 1.031x / 1.006x. Matches
  the A1 gate (1.035 / 1.024).
- `refine_core` is the sixth replaced dense routine; eighth Track2 conjunct `Abi.rc_bridge` (RcBridge.lean) from
  `RcAsm.rc_native : RcNativeOf RefineCore.onBytes rc.toExecutable` (RcStart.lean; rc = core ++ gap ++ cells ++
  gap ++ triv) and `Abi.rc_realizes` (RcRealize.lean). C side: `NautyVerified.Proofs.Refine.refineCore_satisfies`
  (Proofs/RefineCore/C/CertSat.lean), the wrapper `refine_satisfies_of` (Refine/Wrapper.lean) and the instance
  `RefineCoreOk` (Refine/CoreOk.lean, imported by Top/Nauty; Statement/Final unchanged).
- **Model** RefineCore (Proofs/RefineCore/*): frozen 8be62bf3 plus one lead change bf5edf08: `run` returns none
  when the final numcells is negative (the asm loads it signed with movslq; raw Dom inputs could wrap it).
  Trace re-check of 8be62bf3: 134 inputs, 11023 records, 0 mismatches, 2 checker timeouts
  (circulant896-1-2, cubic768).
- **Statement fix** in RcNativeOf (80622e17): regions are apart from `[A, A+84)` (the fields), not `[A, A+88)`; the
  padding 84..88 is not a spec field. The stack hypothesis stays at 88 (RcRealize proves it).
- **Abi.lean**: one line inside `leaf_bridge`'s proof (1bc36fae, main-approved, as at 70e8822c);
  `git diff 20c295d5 -- experiments/hybrid/Abi.lean` is only that line.
- **E6 negative test** (A6, `.lake/t2-cl/A6/negtest.log`, table in TRUST.md): a flipped gap byte makes
  `rc_programs.py --verify` fail; a moved `refine_cells` symbol makes extract.py, rc_programs.py and the Lean
  symbol-start check fail.
- Merge pitfall: wi's 2d96afc1 added an Outside hypothesis to `wp_fillWS`; c28's Nontrivial.lean needed one
  extra `_` (fixed in int 482d0501).
- **Helper worktrees still present** (all merged into opt/track2): opt-track2-int, -c28, -c28m, -rck, -rr, -rc,
  -wi. Remove (`git worktree remove`, `git branch -d`) when the coordinator agrees.
- Handoffs this round: `.lake/t2-cl/{A3c5,A3c6,A3c7,A3c8,A3c9,A4e,A4f,A4g,A6}/handoff.txt`, R1 in L7 notes;
  lead notes `.lake/t2-cl/L7/notes.txt`.
- **After check28 (cleanup, profile):** helper worktrees -c28, -rck, -rr, -rc, -wi removed (rc merged at 8eb9bd1a for
  its 4 trace-check bench files). Kept: -c28m (until A3m reports; already merged), -int (until the benchmark agent copies
  the dense ELF `.lake/t2-check28/external/dense-hybrid`).
- **Profile (agent P1, `.lake/t2-cl/P1/`):** this host caps perf at 1800 samples/s, so the L5 kit's period 200000 is
  throttled about 5x: use `--period 2000000` (P1/bin/profile.py, fnpcs.py; L5/sr/pcs.py duplicates samples). Sparse
  check27a 7137 Mcycles: refine_sg_pure 4415 (hit-cell shellsort 11.3% of all), bestcell_sg_core 743, nv_put_ints 584.
  Dense check28 17359: refine_cells 5895, refine_trivial 4273, isautom_core 2062, bestcell_core 1882, refine_core 1365
  (gcc's C 815, cause unknown). Sparse is 1.29x ahead of track 4 in user cycles but 0.997x by wall: dynamic linking costs
  about 400 us per process.
- **Candidates sent to main (awaiting ruling):** (A) static freestanding link with track 1 G1's start.S + nv_rt.c (trusted
  base change; wall sparse 1.023-1.035x / 1.12x geomean, dense 1.020x / 1.057x; P1/bin/link_static.sh); (B) bitmap sort of
  hit cells inside refine_sg_pure asm (cycles 1.082x / 1.034x; model and C unchanged, prove bitmap = shellsort on distinct
  values; 512-byte scratch field in nv_sg; P1/sgbm/). A+B: 1.097x / 1.153x wall over check27a.

## State (sixth lead): route B, asm `refine_core` (check28), in progress

- **Gate passed** (A1): v2, the call form (`addq $8,%rsp; call refine_X; subq $8,%rsp`), is 1.035 / 1.024
  cycles (total / geomean) vs check27 dense; frozen as `asm/refine_core.S` at dfb5415c (bytes = ELF
  `.lake/t2-cl/A1/v2/elf`, sha 9d4435df…). Abi.lean unchanged (SlotApart covers the slot). Zeroing the
  footprint's work arrays in C loses (0.968 / 0.994), so plain bytes at entry come by proof (WorkInts style).
- **Coordinator rulings:** E6 change approved (extract.py label prefix and call/jmp-to-symbol labels; one
  contiguous `rcProgram` = core ++ gap ++ cells ++ gap ++ triv with literal gap bytes checked against the ELF;
  triv relabelled `T…`). Before check28 counts: a negative test (corrupt one gap byte, then one symbol start,
  in ELF copies; check.sh must fail on each), recorded in TRUST.md with A4's E3/E5/E6/E7 text
  (`.lake/t2-cl/A4/handoff.txt`).
- **Model** (A2, worktree opt-track2-rc, branch opt/track2-rc, `Proofs/RefineCore/*`): 11 regions (g, lab, ptn,
  nc, count, active, ws, bucket 4(n+2), wp, posp 4n at bucket+4(n+2), scratch 328 at A+88),
  `onBytes (level m n : Int) ins`. **Frozen at 8be62bf3** with the decode-image change (Cut.lean: cutI/cutW/wrap32);
  `run_refineCore : RunHex` at 169d045a. Dom: 0 < n < 2^30, n ≤ 64m < 2^31, ptn[n-1] ≤ level, lab[i] ∈ [0,n),
  0 ≤ numcells, numcells + n < 2^31. Trace check 0 mismatches on 9573+ records (129/201 inputs, pre-cut model);
  re-check of the frozen model was running. Freeze forwarded to A3c4 (cherry-pick into c28) and A4e.
- **Branches** (each its own worktree, none pushed):
  - opt/track2-c28 (C/JSON/pins/snapshots/registry, offsets merged from the removed opt/track2-off, refine_core
    Clight): handoffs `.lake/t2-cl/{A3,A3c,A3c2,A3c3}/…`; A3c4 FINISHED at f16cfce3 (handoff `.lake/t2-cl/A3c4/handoff.txt`): byte-level frames (C/Frame.lean), IterStart ghost machinery, frozen model cherry-picked (6998940d). Next agent: body (item 1), ghost invariant, 41 save zero stores, Cert / refineCore_satisfies.
    genv_next dense 327; Block.refineCore 40 (after the shadow-free C). Red only at `Refine.Cells` (waits for
    the wrapper proof `refine_satisfies_of`, which needs opt/track2-wi).
  - opt/track2-wi (dense work-array invariant): DONE, green at 31026565 (handoffs
    `.lake/t2-cl/A3w/handoff{,2,3}.txt`; `Alloc/WordsPlain.refine_footprint` is the call-site lemma). Open:
    `capS ≥ M` and `2n+2 ≤ capB` at the refine_core call.
  - opt/track2-c28m (worktree opt-track2-c28m, from c28 a33ba0a0): A3m running, merges wi, then the wrapper
    proof `refine_satisfies_of (hC : RefineCoreSat xi) : RefineSat xi` (new Refine/Wrapper.lean), hC threaded
    as a hypothesis. Afterwards merge c28m into c28 (A3c4's later c28 commits are in RefineCore/C/*), then
    `git worktree remove` + `git branch -d` for c28m and wi.
  - opt/track2-rck (Kraken `Rc*.lean`, extract.py/rc_programs.py/check.sh E6 tooling; A5's rck5 merged):
    handoffs `.lake/t2-cl/{A4,A4b,A4c,A4d}/handoff.txt`; A4e FINISHED at e7337ae0 (handoff `.lake/t2-cl/A4e/handoff.txt`): Inv vs frozen model, rc_head, rc_front (RcPick = RefineCore.pick), rc_triv, rc_cells, padding fix 80622e17. Next: rc_mid 177->217, rc_iter + loop theorem, exit 238, entry + rc_native. Agent ids (for SendMessage): A2 a652f9f21a281d709, A3c4 a5da744d109752149,
    A4e aa03aa8ce55df6989, A3m a72a0117d68eb3486.
- **Lead notes and kit:** `.lake/t2-cl/L6/notes.txt`, `L6/rules.txt` (sub-agent rules), `L6/kit` (Rc compile).
- **Remaining after those:** hybrid registry cases (SameXi.recorded_dense 5th disjunct, ExternalClight, Mixed), RcRealize +
  `Abi.rc_bridge` (eighth conjunct), merge rck + c28 into opt/track2 (A6), check.sh/link.py/TRUST.md, check28,
  counts.py vs check27 (3+ rounds).
- **Lessons this round:** a recorded function's C should read the same globals as the code whose proofs it
  reuses (shadowing locals forced a temp-based re-proof); a footprint callee contract decodes memory, so the
  caller's model must hand it the decoded (cut, int32-wrapped) image; agents of different branches touching
  the same proof file (Step, TrivFoot, CellsCall) merged fine when each kept its conjunct additive and separate.

## State (fifth lead)

- **check27 passed** (`.lake/t2-check27.log`, artifacts `.lake/t2-check27/`, integration 70e8822c):
  dense `isautom_core` (asm/isautom_core.S, five register arguments, no struct) is the fifth replaced
  dense routine; seventh Track2 conjunct `Abi.ia_bridge` (IaBridge.lean). Dense `5cd45c57…`: 1.055x /
  1.052x cycles (total / paired geomean, 4 rounds), 1.146x / 1.113x instructions over check26
  (`.lake/t2-cl/L5/m27/de_vs_c26.json`). Sparse unchanged (`1297f239…`). Trust check 973389 constants.
- Dev compile kit: `.lake/t2-cl/L5/bin/dev.sh MOD...` compiles hybrid modules privately in
  `.lake/t2-cl/L5/dev` (generated Programs from check27a + IK's IaPrograms); the dense chain up to
  Track2 compiles in about 10 minutes, so iterate there before check.sh.
- Profiles at check27 (`.lake/t2-cl/L5/prof27.{dense,sparse}.txt`; columns hybrid, CompCert-only,
  gcc -O2 no-inline-once, gcc -O2 of the same sources, built by `L5/bin/build_gcc.sh`). Dense 2599
  Mcycles (gcc 2805): refine_cells 826, refine_trivial 583, isautom_core 254, bestcell_core 254,
  refine 230 (gcc 92-107). Sparse 1316 (gcc 1285): refine_sg_pure 684 (gcc 744), nv_read_ints 135
  (gcc 120), bestcell_sg_core 110, nv_put_ints 91 (gcc 70), isautom_sg 52 (gcc 35-39).
- refine's outer loop: gcc stand-in for refine alone (`L5/bin/gproxy27.py`, which now also links
  the other asm routines instead of gcc's local copies) 1.060x / 1.035x cycles. 60% of refine's
  samples are its init zeroing loop and cell scan (`L5/sr/refine_pcs.txt`). C-level variants under
  real ccomp (agent RI, `.lake/t2-cl/RI/`, calibration 1.000): best is a separate `refine_init`
  plus dropping the `active[i] = active[i]` copies, 1.015x / 1.010x: below the 1.02 bar.
- Track 1's tly is already track 2's shape (refine_cells keeps only bmin/bmax in the member loop).
- Same-settings profile against track 3 iteration 6 (`L5/prof27_vs_t3.txt`): check27 dense 2384
  Mcycles vs track 3's 2476. Refine family ours 1492 (cells 737, triv 545, refine 210) vs t3_refine
  1596; by track 3's label shares: their outer+init about 95, trivial about 538, nontrivial about
  963. Only our CompCert outer loop is behind.
- gcc stand-ins below the bar (cycles total/geomean, `L5/sr/*.json`): sparse isautom_sg 1.009/1.007,
  +cheapautom_sg 1.013/1.009, nv_read_ints 1.005/1.007, nv_put_ints 1.012/1.014, all four sparse I/O
  1.018/1.023; dense nv_read 1.006/1.012, permset 1.002/1.004.
- **Route B approved in principle by the coordinator** (refine's whole body as asm `refine_core`,
  about 1.05x): no asm-owned stack frame and no E7 change. Plan sent to main: struct nv_ref with a
  caller-provided save area, inner calls by rewriting the return slot [RSP] and `jmp` (no `call`),
  nextelement inlined; agents A1 (asm + stand-in, go/no-go), A2 (model), A3 (C + Clight Cert of a
  recorded function making recorded calls), A4-A5 (Kraken, with composition of cells_native and
  triv_native inside one executable), A6 (integration, check28).
- **Running at handoff (fifth lead, 2026-12-14):** both report to `main` by SendMessage.
  - A1: asm draft `experiments/hybrid/asm/refine_core.S` (commits only that file on opt/track2),
    stand-in ELF via agent RI's ccomp kit (`.lake/t2-cl/RI/`), scratch `.lake/t2-cl/A1/`. Gate:
    >= 1.02x cycles vs check27 dense (total or geomean) before A3/A4/A5 start. A1 also checks against
    Abi.lean (AtCall, AtReturn, SlotApart, Realizes) that rewriting the return slot [RSP] needs no new
    trusted definition; if it does, stop and tell main.
  - A2: model `NautyVerified/Proofs/RefineCore/*` in worktree opt-track2-rc (branch opt/track2-rc,
    from ca2b9aa7), compiled privately against opt-track2's oleans (`.lake/t2-cl/A2/olean`), trace
    check, then the Hex proof. Open design point: the save area's contents in the footprint.
  - Coordinator conditions: no new trusted definitions; only additive statement changes (an eighth
    Track2 conjunct of the same shape).

## State (fourth lead)

- **Profile at check25** (`.lake/t2-cl/m19/c25p/prof2.{dense,sparse}.txt`; columns hybrid, CompCert-only,
  gcc -O2 no-inline-once, gcc -O2 of the same sources, built by `c25p/build_gcc.sh`; compile zalloc.c
  WITHOUT -Dmalloc=nauty_zalloc or it recurses). gcc stand-ins via `m19/bin/gproxy25.py` (check25 objects):
  dense bestcell 1.036x, isautom 1.028x, zalloc 1.000x; sparse bestcell_sg+count 1.025x, zalloc 1.003x.
  The hybrid already beats whole-program gcc -O2 on dense (1.05x) and ties it on sparse.
- **check26 passed** (`opt-track2-bc/.lake/t2-check26.log`, 2bac2807, merged at 18eeac48): dense
  `bestcell_core` (asm/bestcell_core.S, struct nv_bc in nv_arg) is the fourth replaced dense routine;
  sixth Track2 conjunct `Abi.bc_bridge`. Dense `75808a14…` 1.039x / 1.030x cycles over check25, 1.412x /
  1.424x over track 1's blk. Sparse unchanged. Trust check 967198 constants. The C wrapper zeroes
  workperm/bucket[0..n) and workset (plain bytes for the footprint), costing ~1% of the 1.049x stand-in.
  - Files: model `Proofs/BestcellCore/*`; C `Proofs/Bestcell/{Core,CoreSat,CoreFoot,CoreModel,Agree}`;
    Kraken `experiments/hybrid/Bc*.lean`; trace `bench/bc_model_test.sh`; stand-in kit `bench/bc_asm*`.
- **check27a passed** (sparse; log and artifacts copied to `.lake/t2-check27a{,.log}`, agent SI notes in
  `.lake/t2-cl/SI/`): sparse `bestcell_sg_core` (asm/bestcell_sg_core.S, struct nv_bcsg) is the third
  replaced sparse routine (`Abi.bs_bridge`, BsBridge.lean; Unusedglob drops `bestcell_sg_count`, handled by
  `dropCount` in SparseExternalPipeline). Sparse `1297f239…d7ba`; dense unchanged (`75808a14…`). Trust check
  971603 constants. Commits (former opt/track2-sg): merge 3b546505, five-entry registry 48c0389e,
  integration 9a6980cd, docs 0030fc9f; merged into opt/track2 at 11e4314f.
- **Dense isautom_core: C side done, hybrid integration NOT done (next step, then the final check27).**
  - opt/track2 is fast-forwarded to 828b64bb (= opt/track2-bc: IC's d67da8b9 merged with 11e4314f).
    Full `lake build` green there (IC logs copied to `.lake/t2-cl/bc-IC/`, `full3.log`, `merge1.log`).
  - C: `long isautom_core(graph*, int*, int, int, int)` in c/opt/naugraph.c, `isautom` its wrapper.
    Recorded footprint function, 6th registry entry; Clight `isautomCore_satisfies`, `isautom_satisfies`,
    `cert_core` (Proofs/Isautom/Core*.lean). genv_next 325 -> 326, `Block.isautomCore` = 164, many dense
    pins moved. fixpins pitfalls: it writes sparse values into the dense half of IOBlocks, and misses the
    WriteLink pins (the `(globalenv dense.locals)` form); fix both by hand.
  - asm `asm/isautom_core.S` (stand-in 1.052x cycles over check25), ABI rdi g, rsi perm, edx digraph,
    ecx m, r8d n, result rax; no struct, no writes. Model `Proofs/IsautomCore/*` (frozen, `run_isautom`).
    Kraken `Ia{Step,Blocks,Bits,State,Loops,Spec,Native,SpecProof,Asm,Realize}.lean`: `IaAsm.ia_native`,
    `Abi.ia_realizes … [.DI, .SI, .DX, .CX, .R8]`. IaPrograms.lean is generated (copy in
    `.lake/t2-cl/IK/mods/`); its movsx sed needs the extra single-line rewrite
    `s/(Operation\.movsx (/(@Operation.movsx _ Width.W32 (/`.
  - To do (pattern of 2bac2807 dense, 9a6980cd sparse): registry case analyses in ExternalClight,
    SameXi, SparseExternalClight (`sgRegistered`) get an isautom_core case; `replaceLeaf` in the pipeline
    and PassCongr; `compileExternal_eq` re-check against `Build/Snapshot/Dense/IsautomCore.lean`;
    IaPrograms generation + layout in check.sh; `Abi.ia_bridge` via `external_bridge` (check
    `loc_arguments IsautomCore.sg = [.DI,.SI,.DX,.CX,.R8]` by rfl); seventh Track2 conjunct; link.py;
    check.sh #audit; TRUST.md. Then check27 on top, counts vs check26 dense and track 1 blk.
  - Worktree opt-track2-bc (branch opt/track2-bc, at 828b64bb, fully merged) has been REMOVED
    (git worktree remove, git branch -d, per the coordinator); its check26
    artifacts and agent logs are copied into this worktree (`.lake/t2-check26{,.log}`, `.lake/t2-cl/bc-*`).
    The main worktree's .lake build is stale relative to 828b64bb: rebuild before integrating.
- Pattern per routine (about 8 agents): asm draft + stand-in measurement (gcc wrapper + asm, an
  equivalence-check ELF); model + trace check (freeze); pure model = Hex; C interface in a separate
  worktree (c_source composite, regen JSON/pins/snapshots, callee spec); Clight footprint (recorded
  function, Cert); Kraken (blocks, loops, ctx_spec, native, realize; split at a clean seam across 2-3
  agents); integration + check (pattern of 65fc2ab6, 2bac2807).
- **Track 1 changes after blk (coordinator, 2026-12-14):** track 1 is now C proved at source semantics and
  compiled by trusted gcc; its CompCert backend chain is frozen at blk (tag `track1-blk-backend`, 5a02aae0).
  Merging a later track 1 C change (first: `pc1`, popcount loop in naugraph) means regenerating RTL
  snapshots, allocation certificates and the backend run ourselves: measure the gain in track 2's build
  first, merge only if worth it.
- Next candidates: refine's own outer loop (CompCert 233 vs gcc 90 Mcycles in the c25 profile).

## State (third lead)

- **check23 passed** (`.lake/t2-check23.log`, 65fc2ab6). refine_trivial is asm (`asm/refine_trivial.S`,
  struct `nv_triv` in union `nv_arg` with nv_cells): the third replaced dense routine. Dense `9f230c2c…`,
  1.156x / 1.122x cycles (total / geomean) over check22.
- **check24 passed** (`.lake/t2-check24.log`, fc24d820, docs ca1f0dc0): merges of opt/track1 6c00f21
  (cellend, bcprune) and ecf5808 (chexit); posp (cell ends, `bucket + (n+2)`) ported into both dense asm
  routines and models (posp is its own footprint region in the bucket block; traces 0 failures).
  Dense `9b09335f…`: 1.060x / 1.054x over check23, 1.356x / 1.378x over track 1's chx guard. Sparse
  `ada9f53b…`: 1.109x / 1.122x over check23, 1.104x / 1.118x over chx. Trust check 936574 constants.
  - Files: models `Proofs/RefineTrivial/*`, `Proofs/RefineCells/{Model,Spec,Posp,...}`; C proofs
    `Proofs/Refine/{TrivFoot,TrivModel,TrivCall,TrivialList,CellsCall}`; Kraken `Triv*.lean`, `Cells*.lean`;
    trace checks `bench/{triv,cells}_model_test.sh`.
- **check25 passed** (`.lake/t2-check25.log`, e1564b9b): merge of opt/track1 5a02aae0 (block shim),
  hybrid port (agent MH), `*_track2_shim_calls_ok` and `*_track2_reference_exists` for both programs.
  Dense `6ec76cbb…` 1.016x / 1.032x over check24, 1.357x / 1.378x over track 1's blk guard; sparse
  `a9fede90…` 1.149x / 1.153x over check24, 1.133x / 1.143x over blk. Trust check 957896 constants.
  Next: re-profile sparse and dense, then dense bestcell in asm.
- **check25 plan as executed: merge of opt/track1 5a02aae0 (block-shim I/O, tag blk).** Agent MB: merge, pins,
  snapshots, full build. Agent MH: hybrid port. Plan (agent PB, `git merge-tree` in `.lake/t2-cl/PB/mt.txt`,
  base ecf5808, 59 conflicts):
  - Build/Snapshot (33): generated; take either side, regenerate (step 4). Accept track 1's deletion of
    Dense/Sparse NvWrite; keep our deletion of Sparse NausparseRefineSg{Hits,Trivhits}.
  - Pins (20): union of names, fixpins (add track 1's Program/IOBlocks.lean), inline numbers; genv_next
    expected dense 324 / sparse 365 (confirm by kernel_rfl). Harness/Spec, Sparsenauty/Spec: track 1's names.
  - Code (5): Harness/IO.lean deleted; Harness/Calls, Search/EmitSparse: theirs; IO/Read, IO/Write: theirs
    plus our `(hrec : Unrecorded f)` / `record :=` on the generic satisfies theorems (read, read_ints, put,
    flush, put_ints, put_ints_nil) and `Logic.unrecorded_of_params (by decide +kernel)` at the link sites.
  - No c_source/JSON change (naugraph/nausparse don't call nv_*).
  - Hybrid port: SameXi.extSem_same (nameSysread/nameSyswrite cases, memory unchanged); ExternalClight and
    SparseExternalClight (nr/nw lemmas -> sysread/syswrite; delete *_first_match; NormSteps via
    hybridStep_norm; RefRuns: `intro s cs hs hc` + `Proofs.Top.main_ok …` / `SparseHarness.sparse_main_ok`);
    DenseMixed (NormSteps (mixed choose)). Route (a) files stay stale (HYBRID_ROUTE_A only).
  - **Required by the coordinator in check25:** hybrid `*_track2_shim_calls_ok` (thread SysOK from
    behavior_of_reference_run up to the Asm statement) and `*_track2_reference_exists` (forward simulation:
    transf_clight2_program_forward with hybridCalls + compileExternal_eq, reference_behaves generalised
    from xi, frameCalls_eq), both in check.sh #audit and check_trust's audited list; also audit track 1's
    `Statement.{densenauty,sparsenauty}_{shim_calls_ok,reference_exists}`. If reference_exists is much
    bigger than ~100 lines per program, tell the coordinator before spending a day.
  - TRUST.md E4: block shim (NV_CAP 32768 volatile buffers, nv_sysread/nv_syswrite/nv_fail, exits 3/4).
  - After check25: re-profile sparse (I/O gap table below is stale).
- **Next candidates:** dense bestcell in asm (gcc 1.36x faster than CompCert on it, ~2.9 G of 25 G cycles
  at check22); refine itself (gcc 1.036x overall). Sparse: no bestcell_sg asm (1.024x over bcprune).
- Measurements: `.lake/t2-cl/{M1,D1,P1}/`, `.lake/t2-cl/m19/c23/`, `c24/`. check scripts
  `.lake/t2-cl/m19/checkNN.sh` (sed the number from check24.sh).
- Agent habits seen this round: agents commit Kraken proofs against uncommitted model edits before the
  freeze; it worked because the frozen files were identical, but check that. Clight agents reach 300k+
  tokens per routine port.

## State (second lead)

- **check20 passed** (`.lake/t2-check20.log`, artifacts `.lake/t2-check20/`, hashes in
  [SHA256SUMS](SHA256SUMS)). It covers opt/track2 98cb581: the merge of opt/track1 634fa6f
  (clistca, sgloops, bcpair, 64-byte alignment, token grammar), the refine_cells "ends"
  path, and 64-byte alignment of the hybrid link. Both theorems are closed with axioms
  [propext, Classical.choice, Quot.sound].
  - dense `bcd664c9…`: 1.217x cycles over check18, 1.229x over track 1's bcpair guard, and
    1.577x over the same-I/O CompCert build;
  - sparse `1aa6e3a6…`: 1.020x over check18, 1.076x over sgscan, and 1.190x over CompCert.
- **After check20.**
  - **check21 passed** (`.lake/t2-check21.log`) on 06927cb: bcrep plus the refine_sg.S
    `{disp32}` layout.
    - dense `c266a74c…`: 1.033x cycles over check20 and 1.237x over track 1's bcrep
      guard.
    - sparse `35fc3cdc…`: 1.009x over check20 and 1.086x over sgscan.
  - 88be4ec (agent S2) rotates the shellsort loops in refine_sg.S and re-proves SgBlocksF
    and SgSort. **check22 passed** (`.lake/t2-check22.log`): sparse `985c4947…`, 1.009x
    cycles over check21 and 1.094x over sgscan. Dense is unchanged (`c266a74c…`).
    SHA256SUMS and TRUST.md are from check22.
- **Rebase recipe as used** (both merges took about an hour plus a check run):
  - Resolve the conflicts:
    - In c/opt, keep our outlined refine/refine_sg callers and drop track 1's hunks
      inside the replaced regions. clpair added `v1`/`v2` to refine, and sgscan rewrote
      refine_sg's sorts.
    - Proofs/Refine/{CellN,NontrivialList,Syntax} and Sparse/Refine/Syntax: take ours.
      Delete track 1's CountP.lean and SortScan.lean.
    - modify/delete conflicts: keep the deletion.
  - In c_source.py, keep both sides, but end the file with our composite candidates
    (`cells_list_bcpair`, `cells_list_rep`, `sparse_sg_pure_loops_source`) as
    `candidate_source` / `sparse_candidate_source`. Check that they reproduce c/opt.
  - Regenerate the JSON as in the recipe below.
  - Block pins did not move: fixpins changed nothing, and only the sparse composite idents
    shifted by 2 (Ints/Sort Syntax, taken from track 1).
  - Hybrid ports for the token grammar: ExternalClight, SparseExternalClight and
    DenseMixed now prove `RefRuns` per input text through `Proofs.IO.segs_of_input`.
    Harness/IO and IO/Read keep the `Unrecorded f` hypothesis.
- **Measurement kit:** `.lake/t2-cl/m19/bin/`.
  - `splice.py`: put another .s file's CompCert functions into a hybrid .s, optionally
    64-aligned.
  - `relink.sh`: relink with the check18 objects. It reproduces the check18 ELFs exactly.
  - `gproxy.py`: gcc -O2 stand-ins for named functions, or for refine_cells /
    refine_sg_pure themselves.
  - `fndiff.py`: list the functions that differ between two .s files.
- **Next candidates, in this order** (from the coordinator):
  1. **refine_trivial in asm.** The gcc stand-in gives 1.056x dense cycles. It is the
     largest CompCert function left in dense, about 28% of cycles at check20. It needs a
     new model, Clight/Kraken/pure proofs and a registry entry, following the refine_cells
     pattern.
  2. **Track 1's `cellend`** (opt/track1 3511d22), about 1.10x dense cycles. It touches
     refine, refine_trivial and the nontrivial pass. Before merging, decide for each part:
     - The part inside refine_cells' region can only arrive by porting the idea into
       refine_cells.S, as the ends path did for clpair. That is a Kraken-only change if the
       model's results are unchanged; otherwise it is a model change.
     - The parts in refine and refine_trivial come with the merge. Check how they interact
       with refine_cells' struct and the C that sets it up.
  3. **CELLSTART rotation** (T1's change c): deferred. +0.5–1% sparse does not pay for
     renumbering every Sg index from `.Lmain` on.
- **Other measured candidates** (gcc stand-ins, cycles):
  - dense: bestcell 1.054x (measured before bcrep); isautom 1.025x.
  - sparse: sgscan inside refine_sg.S 1.036x (s16; always-scan loses at 0.69x);
    bestcell_sg 1.022x; isautom_sg + cheapautom_sg 1.011x; distances_sg 1.00x.
- **Where the sparse gap against gcc is** (track 4 is about 1.2x faster by geomean).
  Profile at check21 against gcc -O2 of track 1's sgscan sources
  (`.lake/t2-cl/m19/prof21.sparse.txt`, Mcycles per corpus pass): 9911 against 8960 in
  total. The refine family is already ahead of gcc: our refine_sg_pure + refine_sg +
  sortindirect take 4760, against 4769 for gcc's refine_sg + sortints + sortindirect. The
  950 Mcycles of gap is elsewhere:

  | function | ours | gcc | gap |
  |---|---|---|---|
  | bestcell_sg + bestcell_sg_count + targetcell_sg | 1742 | 1467 (inlined into targetcell_sg) | 275 |
  | nv_write | 977 | 704 | 273 |
  | cheapautom_sg + isautom_sg | 738 | 624 | 114 |
  | nv_read | 472 | 374 | 98 |
  | nv_putc + nv_getc (the shim, compiled the same) | 453 | 411 | 42 |
  | distvals | 140 | 103 | 37 |
  | main | 174 | 140 | 34 |

  So the next sparse targets are bestcell_sg_count, perhaps as an asm leaf with its
  caller loop, and the verified nv_write. Track 1 measured nv_write rewrites at only
  1.008x; the remaining cost is the call per byte into the shim.
- **Alignment matters for sparse.** Without `.align 64` on refine_sg.S, track 1's 64-byte
  layout cost sparse 5% cycles. link.py now aligns every routine; check_align_diff
  `--insert` checks this.
- **H2 dom re-check** (`.lake/t2-cl/H2/dom/results.txt`) finished. Of the 206 traces, 180
  pass, covering 4402 records with 0 mismatches. The other 26 hit the 600 s timeout with no
  output; they are large lattice, paley and similar traces.

## Original handoff (first lead)

State at handoff: opt/track2 is at 5e13bd2 plus this file, not pushed. check18 passed
(`.lake/t2-check18.log`). Both end-to-end theorems are closed. Each has no
hypotheses, and their only axioms are propext, Classical.choice and Quot.sound:

- `NautyVerified.Hybrid.densenauty_track2` ([Track2.lean](Track2.lean)): ELF
  `b1ad7d33…`, with `nextelement` and `refine_cells` (asm/refine_cells.S) replaced.
- `NautyVerified.Hybrid.Sparse.sparsenauty_track2` ([SparseTrack2.lean](SparseTrack2.lean)):
  ELF `8a53b5f2…`, with `nextelement` and `refine_sg_pure` (asm/refine_sg.S) replaced.

Both include opt/track1 e3bbf25 (verified nv_io, byte shim). Measured against the
same-I/O CompCert build on the opt-bench inputs, they gain:

| ELF | instructions | cycles |
|---|---|---|
| dense | 1.553x | 1.411x |
| sparse | 1.396x | 1.199x |

Hashes are in [SHA256SUMS](SHA256SUMS). The trust base is in [TRUST.md](TRUST.md), and
the design detail in [ARCHITECTURE.md](ARCHITECTURE.md).

## Architecture (route b: the theorem is stated at CompCert Asm)

- **Footprint externals.** A replaced routine is declared external in the Clight
  program, and its external semantics is `Footprint.Sem spec`
  (`NautyVerified/Logic/Footprint.lean`).
  - A spec lists regions: block index from the argument fields, length, wide flag,
    written flag. It also gives a model on bytes (`onBytes`).
  - `Sem` reads every region (`readAll`), so each region must have nonzero length and
    hold plain bytes. It runs the model and stores the outputs.
  - `WrittenBytes`: a wide written region must hold plain bytes before the call. The C
    therefore stores such arrays back to themselves word by word just before the call
    (`active[i] = active[i]`).
  - The extcall laws for Footprint are proved generically (`Footprint.properties`).
- **The model is the contract.** `Proofs/RefineCells/Model.lean` (dense) and
  `Proofs/Sparse/RefineSg/Model.lean` (sparse) are the common target of three proofs:
  - **Clight:** `RefineCells/…Satisfies`, `RefineSg/C/*`, giving `refineSgPure_satisfies`
    (the C function meets `funSpecB`).
  - **Kraken:** `Cells*.lean`, `Sg*.lean`, the linked bytes against `onBytes`.
  - **Pure:** `HexList`, `RefineSg/Hex*`, giving `RunHex`, which says the model computes
    track 1's HexGraphIso refinement.

  Freeze the model early. Before freezing, check it against traces of real calls
  (bench/sg_trace.py and sg_model_test.sh decide `Dom` and compare outputs record by
  record).
- **Recorded-call registry.** `Logic.recordedFunctions` (`Logic/Recorded.lean`) lists
  each replaced function with its certificate (`RefineCells.Cert`,
  `Sparse.RefineSg.Cert`). `Steps.recorded` lets the whole-program C proof take a call
  of such a function as one certified step.
  - `satisfies_internal` takes a `record` argument, which by default is discharged by
    `unrecorded_of_params (by decide +kernel)`. Generic `f` must pass an `Unrecorded f`
    hypothesis; see `Proofs/IO/Read.lean`.
  - In each hybrid, a recorded call of the *other* program's function is shown
    unreachable with `Found` (every pending call is to a function the program defines),
    e.g. `SameXi.sg_not_dense`, `SparseExternalClight.cells_not_def`.
- **SameContents** (SameClight.lean, SameXi.lean). The footprint step yields a memory
  with the same contents but not the same `mem` value. `SameState.star` transfers whole
  Clight runs between such memories, given that every external respects `Same`
  (`xi_respects`, `hybrid_respects`).
- **PassCongr / pipeline** (PassCongr.lean, ExternalPipeline.lean,
  SparseExternalPipeline.lean). `compileExternal_eq` proves the compiled program with
  the externals equals the program compiled through the snapshot passes with each
  replaced function's code swapped for an external declaration (`replaceLeaf`). The
  kernel re-checks this on the regenerated `Build/Snapshot` files.
- **Bridges / E7** (Abi.lean, CellsBridge.lean, SgBridge.lean).
  `Abi.external_bridge` turns `Abi.Realizes` (Kraken: from `AtCall`, the decoded bytes
  reach `AtReturn` with `Footprint.Sem`'s result) into the Asm-level bridge conjunct.
  Every E7 ABI fact is a small definition listed in TRUST.md with a one-line
  justification, checkable against the ELF. The routines keep callee-saved registers in
  xmm registers and use no stack memory, so no new ABI fact was needed.
- **Generated, ELF-checked modules:** `Programs`, `CellsPrograms`, `SparsePrograms`,
  `SgPrograms` (decoded bytes + layouts), `LinkedZero` (zalloc). check.sh regenerates
  them from each fresh ELF.

## Rebasing onto track 1

1. `git merge <track1 commit>` in the worktree. Tell sub-agents first: they must not
   commit or stage while the merge is open. Commit the merge quickly with the pins
   stale, then fix the pins in a follow-up commit.
2. Csyntax. Regenerate a changed unit's JSON only through
   `c_guard.regenerate(..., [ROOT/.lake/guard-headers], ...)`; see
   `scripts/env/regen_json.py`. Write it as `json.dumps(d, separators=(',',':'))+'\n'`.
   - A direct `compile_c.py` export (scripts/export_csyntax.sh) uses the system headers.
     Their composites differ, and `c_link` then fails with "linker rejects the units".
   - Pass `-U__POPCNT__`. Under zsh, run flag lists through `bash -c`.
3. Block pins.
   - `lake build NautyVerified.Source.Shared`, then print the block table with
     `lake env lean scripts/env/blocks2.lean > blocks2.txt`, which gives `D|S key ident (some b)`.
   - `python3 scripts/env/fixpins.py blocks2.txt <files with "def X : block := Pos.of_nat N">`
     rewrites each pin from the `kernel_rfl find_X` facts in the same file. It picks the
     program by genv name (sge/sparseGe = sparse, ge = dense), not by `dense.id` vs
     `sparse.id`; the sparse program uses dense identifiers.
   - Fix the inline numbers by hand:
     - `Dispatch/Sparse/{Fns,Rep}.lean`: cheapautom, check, freedyn;
     - `Sparse/Blocks.lean` allocError;
     - `genv_next` and the bounds `posToNat z < N` in `Sparsenauty/{Init,Satisfies,TopInit}` and `Top/{Nauty,NautyEntry}`.
4. Snapshots and certificates. Under the lock:
   `lake build NautyVerified.Build.SparseRTLFront NautyVerified.Build.DenseRTLFront && lake env lean scripts/passcert_modules.lean && lake build NautyVerified.Build.SparseRTL NautyVerified.Build.DenseRTL && lake env lean scripts/snapshot_rtl.lean`.
   - Commit the rewritten `Build/Snapshot` files.
   - Big functions' allocation certificates are staged (`scripts/staged_allocation_modules.py`, STAGED round lists; refine_sg [1,1], refine_sg_pure [1,1,1]). An "Unknown identifier …roundK.prepared" error means one more round.
5. A full `lake build`, then check.sh (below). Track 1's changes to I/O and to zalloc
   need hybrid ports:
   - SameXi.extSem_same and ExternalClight input matching follow `Statement/IOModel.lean`;
   - ZeroFill.lean / zero.py follow the linked zalloc suffix;
   - scripts/check_trust.lean skips parser-only oleans.

check.sh, wrapped in the lock (it runs lake itself):
```
flock .lake/t2-cl/lake.lock env TMPDIR=$PWD/.lake/tmp HYBRID_WORK=$PWD/.lake/t2-checkN-work \
  bash experiments/hybrid/check.sh .lake/packages/compcert4lean .lake/CompCert .lake/t2-checkN > .lake/t2-checkN.log 2>&1
```
`.lake/CompCert` is a clone of CompCert 7b1f02b, built in the opam switch compcert-3.17
with `./configure x86_64-linux; make -j16 all`, because /tmp does not survive reboots.
The run takes about 1.5 h. After it, refresh TRUST.md artifact lines and SHA256SUMS,
then measure with `experiments/optimization/counters/counts.py OUT.json {dense|sparse} BASE CAND --rounds 3`.

## Sub-agent brief and rules (put these in every brief)

- Work only in /local/home/kmorrsn/nauty-verified.worktrees/opt-track2. Commit small
  steps, only compiling files, staging by explicit path (never `git add -A`). Never
  push. Put scratch under `.lake/t2-cl/<NAME>/`.
- Run lake builds only under `flock .lake/t2-cl/lake.lock`. Prefer private compiles
  with `lake env lean -o <own dir>/X.olean`.
- Wait on your own PIDs (`while kill -0 $PID`). Never use `pgrep -f` waits or
  filesystem-wide find.
- Name the files the agent owns and the frozen files it must not edit (models, Corr,
  other agents' files).
- Report to the parent with SendMessage, never "main". Agents often cannot resolve the
  parent's name; their final message is then the report, so ask for one.
- When context nears full, commit what compiles and send a precise handoff: statement,
  instruction ranges, reusable lemmas, pitfalls. Most proofs here went through two or
  three agents this way (H2 to H3, K2 to K3 to K4).
- At most 6 agents at once. Asking a fresh agent to continue from a precise handoff
  worked better than resuming a nearly full one.

## Lessons

- Check the model against traces before freezing it. Bugs found that way include: the
  harness never sets `elen`, so `nde` must be passed; hits and numcells wrap at i32;
  bounds on queue and sort-stack depth; `lab` must be injective in `Dom`.
- Find footprint obligations early. These turned up late:
  - regions must be nonempty (graphs with no edges);
  - read regions must hold plain bytes, which led to the `WorkInts` invariant;
  - region blocks must be distinct (`SgSep.gdistinct`).

  The cheap C fix (zeroing work arrays before each call) cost 13% of instructions. The
  proof route (allocations are zero-filled and every writer stores ints) cost nothing at
  run time.
- Asm comparisons on pointers or 32-bit sums can wrap when an input is unbounded. Two
  such cases forced asm edits (`leal`→`leaq` in the shellsort gap, `jae`→`je` on
  `hcl + 4i`). Write the asm with the proof in mind.
- A contract `RunHex` was false at n = 0, because `Dom` requires `0 < n`. State
  contracts with the caller's facts in mind.
- Shared worktree: a full `lake build` builds agents' uncommitted edits. Expect
  failures in files under edit, and read `git status` before blaming a commit.
- Removing Clight proof files can leave pure definitions orphaned. `Trivial/Pure.lean`
  rescued `partAt`/`revAt` for `CellModel`. Grep for importers before deleting.
- The proof catches real bugs (check31): S1's unrolled sparse hit loops counted an odd degree up with
  `incl %ecx` and closed with `subl $2; jg`. For d = 2^31-1 the count is 0x80000000, so the signed `jg`
  exits after one neighbour. The frozen spec allows such d, so PSG could not finish; jg -> ja fixed it (same
  layout). Use unsigned back-edge tests for counts, and do not weaken a spec to fit an asm edit.

- Never compare native pointers with ordered or unsigned conditions in a Kraken leaf (check34, found by IK in
  nv_put_core): Abi placements are arbitrary 64-bit addresses and a block may wrap at 2^64, so `cmpq %rsi,%r9; jb`
  with rsi = &a[n] = 0 exits early. Compare indices, or test pointer equality (`jne`) with j < n guaranteed on
  entry, or use the sign of a bounded difference (`js`). The fix cost nothing (two condition codes).

## Candidates for the next iterations

1. **Rebase onto opt/track1 52f342c (clpair, sgscan, scanf token grammar).** This is not
   a plain pin rebase.
   - **sgscan** (48cbca1, 8c25bf8) changes `refine_sg` to collect hit cells by a mark scan
     instead of sorting. That is inside the code `refine_sg_pure` replaces, so
     `RefineSg/Model.lean`, the C form (c_source `sg_pure`), refine_sg.S and all three
     proofs must follow.
   - Recommendation: first measure sgscan C against the current asm (counts.py,
     sparse). If the asm still wins clearly, port the asm and model to the mark scan,
     which also removes the shellsort (candidate 2).
   - **clpair** (436e495) changes refine's two-position splitter counting, which is in
     the dense `refine_cells` region. Check whether it falls inside or outside the
     outlined pass before choosing a plan.
2. **refine_sg shellsort of hit cells.** Unmeasured. It goes away if sgscan is adopted,
   so do not spend on it separately.
3. **Further dense replacements.** gcc -O2 stand-in estimates, total instructions over
   the 214-graph corpus against window2 CompCert:

   | replacement | estimate |
   |---|---|
   | `bestcell` | 1.034x |
   | `bestcell` + whole `refine` | 1.384x |
   | whole `refine` | 1.324x (most of it already taken by `refine_cells`) |
   | `refine_trivial` outlined, gcc | 1.071x |
   | `isautom` | 1.001x (not worth it) |
   | `nv_popand` leaf | loses (0.93x to 0.98x) |

   - Lesson from these numbers: small leaves lose to call overhead. Gains come from
     register allocation across loops.
   - Next best dense targets: `refine_trivial` (the singleton-splitter pass, still
     CompCert) and `bestcell`. Re-measure them on the current clist base first, because
     the old numbers were taken against window2.
4. **Sparse:** `bestcell_sg` and `distances_sg` are unmeasured. Measure them with
   bench/sparse_proxy.py before choosing.

## Pointers

- Logs: `.lake/t2-check18.log`; measurements in `.lake/t2-cl/m18/`; the dom trace
  re-check in `.lake/t2-cl/H2/dom/results.txt` (final: 180 of 206 traces pass all
  4402 records, no Dom failure; 26 large traces timed out at 600 s and are unchecked).
- Helper scripts: `scripts/env/{blocks2.lean,fixpins.py,regen_json.py}`. They are
  copies of the ones used in this rebase. regen_json.py has the worktree path and the
  unit (nausparse) hard-coded; edit both before use.
