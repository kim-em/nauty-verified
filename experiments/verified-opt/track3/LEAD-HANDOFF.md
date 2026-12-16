# Track 3 lead handoff (dense)

Written by the third track-3 lead on 2026-12-13; updated by the fourth lead on 2026-12-14 (iterations 5 and 6 proved; next: sparse), after iterations 2 and 3 (proved) and 4 (full
check running at handoff). Worktree `/local/home/kmorrsn/nauty-verified.worktrees/opt-track3`,
branch `opt/track3`. Never push. Read `ARCHITECTURE.md`, `TRUST.md`, `lead/BRIEF.md` and
`lead/iter2-design.md` first. The coordinator owns `VERIFIED-OPTIMIZATION-PLAN.md`.

## 000000000000000d. State (eighteenth lead, a6e73cbcb7f0a4597), handoff 2026-12-16: WRITE-UP PHASE

- **Phase:** track 3 is in the write-up/cleanup phase (main, 2026-12-16). No new optimization work and no new heavy jobs.
  - Open user decision 14: extra from-scratch runs (empty .lake, no reflink). Don't start any before it is answered. It does not cover merge cts.
  - Open user decision 15: whether to fund a deeper optimization round. Main recommends wrapping up.
- **Decoupling (design C) + step D MERGED:** opt/track3 ac3bec73 = main's no-ff merge of t3/dc2 d09bdbf3 over 0b64f046 (tree = d09bdbf3). ELFs unchanged: dense fdc25843, sparse 49933eab.
  - t3/dc2 history (all on f06305cc before the merge):
    - a551799e extraction (25 Track4/Shared modules);
    - 43e35fb7 trusted diff A (gen_dense.py header without the sha);
    - build-gap fixes dfa2bdc4 and effd0b59 (verbatim moves and import lines only);
    - e8766445 merge of 02760bc6 (29 generated headers regenerated, header line only);
    - d09bdbf3 merge of t3/sd.
  - Import-only edits: 44 at extraction (73 was DC1's name-matching estimate), 45 at HEAD with effd0b59's one.
  - Evidence: `l12/dc3/REPORT.txt`. E1 definition (main): before/after on its own base, f06305cc vs effd0b59, pre-merge.
    - E1: root hashes are equal for both flavours, and every non-generated constant reached by the sparse theorem is unchanged.
    - One dense named theorem changed hash: Track4Sweep.sweep_false_some. That is a module-local matcher reuse, accepted by main after the value check (`l12/dc3/E1.txt` block SWEEP_FALSE_SOME, `l18/e1m/P-run.out`): the normalized matcher, the casesOn aux and the theorem type are all equal.
    - E2: the sparse closure has no dense image modules.
    - E3: `l12/dc3/e3.log`, PASS after a grep fix (`l12/dc4/e3-fix.diff`; run 1 kept as e3-run1.log) + `l12/dc4/e3b.log`.
    - E4: trusted paths are empty vs 02760bc6 and f06305cc.
  - E5 ct dense (`logs/check_trust_e5d.log`):
    - l.150935 "ELF bytes from the kernel term: 75184 bytes";
    - l.150936 46885 constants;
    - l.150937 "denseElf (from the kernel term): fdc25843";
    - l.150938 receipt fdc25843;
    - l.150939 the elf_from_lean.py cross-check fdc25843;
    - l.150940 built ELF fdc25843;
    - cmp OK (implied by l.150941 "passed");
    - l.150942 EXIT 0.
  - E5 ct sparse (`logs/check_trust_e5s.log`):
    - l.169611 91048 bytes;
    - l.169612 48605 constants (was 80534: the dense image left the sparse closure);
    - l.169613-6 49933eab x4;
    - l.169617 passed;
    - l.169618 EXIT 0.
  - Step D (t3/sd e4eae2d9, main-approved trusted diff + the missing-theorem else-branch): check_trust.lean `--dump-elf` reads denseElf/sparseElf from the kernel term (readElf; exact shapes only: const, `++`, cons/nil, UInt8 literals, let/bvar).
    - check_trust.sh compares its sha with the receipt (primary), then elf_from_lean.py (cross-check, no longer trusted), then the built ELF + cmp.
    - Tests: `l12/sd/REPORT.txt`, neg.log, neg-thm.log, sh-tests.log.
    - Track 4's own check still trusts elf_from_lean.py (write-up item, main).
- **it17 (dense) search: no candidate** (D17, `l12/d17/REPORT.txt`).
  - Corrected premise: it16 fdc25843 vs track 2 check42 6e2002d3 is ~1.007 total / 1.032 gm cyc, roughly level.
  - Screens vs fdc25843: RS (store-free rout out-run) 0.904/0.923; RS2 0.968/0.972; TP2 1.0067/1.0020 (sub-gate).
  - TP2 is parked at archive/t3-d17 efaff747 (ELF a986528b, outcheck 149/149, decoder 0 disagreements, no new forms, ~120-180 proof lines).
  - Everything left is <= ~1% each (m2/pw epilogue needs a contract change; isautom; nextelement). Dense has plateaued like track 2. Sparse s10 stays parked.
- **Load rule (main, pre-registered, gates and screens):**
  - Wait <= 45 min for load < 64, then start at whatever load holds. Record the start/end load and the wait.
  - Base and candidate interleaved; metric cyc. Start load > 90 means 10 rounds.
  - Never abort or restart for a lower load.
- **Archival done:**
  - Tags archive/t3-{p16a,p16b,p16c,i16,sfix,d16,dc2,sd,d17}; branches deleted.
  - Worktrees removed: wt-p16a/b/c, wt-i16, wt-sfix, wt-d16, wt-dc2, wt-dc2-base, wt-sd, wt-d17, l17/rb/wt-5a80acd8, and the ct worktrees l11/rb/wt-1dcb4371*, wt-d09bdbf3*.
  - l16/p16*-lean and l16/dc2-base-lean removed. Gated/ct ELF dirs kept (l11/rb/b-*, l17/rb/b0-5a80acd8, l12/d16/bMT2*).
  - Still on disk: l16/dc2-lean (DC project, ~private build) and many older t3/* worktrees from earlier leads (list with `git worktree list`). Remove them in the final cleanup.
- **Heavy ledger** (`l16/heavy.txt`, machine-wide, cap 2): both slots FREE.
- Lead18 notes: `~/track3-scratch/l18/STATE.txt`. Briefs: l18/proof-brief18.txt, meas-brief18.txt.

## 000000000000000c. State (seventeenth lead, a9654c7c221e1b200), handoff 2026-12-16

- **Dense it16 MERGED:** opt/track3 02760bc6 = merge --no-ff of t3/i16 b67b09a7 over a3eb5efb. Dense ELF fdc25843 (MT2 = M2 + WE2 + PW2 + TP), sparse 49933eab (unchanged).
  - i16 = P16a/P16a2 t3/p16a 78af5252 (with merges of t3/p16b 221579b6 and t3/p16c 52811af4), then merge 12c0e85c of t3/sfix b918a176, then 1dcb4371 (receipt, TRUST row 16, layout-iter16.txt), then b67b09a7 (docs-only process-gap note in TRUST.md).
  - ct d16 (l16/ct.sh 1dcb4371; `logs/check_trust_d16.log`): l.150625 3982 jobs; l.150626-34 8 theorems with the standard 3 axioms, dense_load [propext, Quot.sound]; l.150635 46846 constants; l.150636-8 fdc25843 x3; l.150640 EXIT 0.
  - ct s16 (`--sparse`; `logs/check_trust_s16.log`): l.264042 5180 jobs; l.264043-60 18 theorems standard, sparse_load [propext, Quot.sound]; l.264061 80534 constants; l.264062-4 49933eab x3; l.264066 EXIT 0.
  - Re-gate vs d34f7a0f (`l17/rg16`, at 5a80acd8 with identical t3.s; 6 rounds; pads t3_pad18-21): cyc +0 1.0500/1.0580, +16 1.0487/1.0567, +48 1.0527/1.0601; loads 39-50. ELF identity with D16's gated binaries: `l17/elf-identity.txt`.
  - E6 (`l17/e6/E6-LOG.txt`): 4 positive and 4 jcc-flip negative controls (chunks 090/092/094/096); the tampered ELF fails check_trust at the sha step.
  - Full record: `l17/MERGE-it16.txt`.
- **Sparse proof gap (found by DC2):** at f06305cc `Track4.Track3.Sparse` did not build. `Sp/Fn/T3NtCount4/Whole.lean` opens both Dense and Sparse, and it15 added `Dense.chunk086_*`. sfix b918a176 qualified the 7 uses and is folded into it16. TRUST.md now records the gap.
  - **Rule (main):** every merge to opt/track3 needs a passing ct for BOTH flavours, unless the dense/sparse split proves the other flavour's closure is untouched.
- **DC2 → DC3 a2b65978aad704224 (decoupling, design C):** t3/dc2, worktree wt-dc2, Lean project l16/dc2-lean (reseeded without .lake/build). Notes `l12/dc3/STATE.txt`, DC2's `l12/dc2/HANDOFF.txt`.
  - a551799e: extraction of 25 Track4/Shared modules (266 declarations, 25 cut modules, 44 import-only edits; main accepted 44 instead of DC1's 73, which came from name matching).
  - 43e35fb7: trusted diff A, as approved by main with its wording. gen_dense.py's HDR no longer carries the sha; 28 generated files differ in the header line only; TRUST change-log entry.
  - E2 passes: the sparse closure has 907 modules and no image module.
  - First full sparse build: 3 open/export/import gaps, fixed but uncommitted at handoff. DC3 reruns Track4.Track3.Sparse in slot 2, then Track4.Final.Dense in slot 1, which is reserved for it.
  - **DC3 must merge opt/track3 02760bc6 into t3/dc2** (told). Expect conflicts in Whole.lean (sfix) and the new Fn files. Then E2 and the header regeneration (29 files) on the merged tree, and the full builds and E1 after-dumps on the merged tree.
  - Then E3 and E4 (main-approved E3: in-place blank line plus `lake build --no-build`, porcelain and Code05 sha recorded before and after, dense control "would need to build") and REPORT.txt.
  - Then the lead runs one ct per flavour on DC2's clean commit (E5).
  - Delete wt-dc2-base and l16/dc2-base-lean after E1's after-diff.
- **Heavy jobs:**
  - `l16/heavy.txt` is the single MACHINE-WIDE ledger. All tracks write there, and the cap is 2 including track 2.
  - Before each heavy start, read the ledger AND check `ps -eo pid,rss,args` for other heavy lake/lean jobs.
  - At handoff, slot 2 = DC3 Track4.Track3.Sparse; slot 1 = reserved for DC3 Track4.Final.Dense.
- **Lake cache (user decision 13 pending):**
  - No agent writes into any .lake/build, including cp+mv of hardlinks. Seed copies without .lake/build.
  - New clean checks under env -u are allowed only with main's OK. DC3's evidence builds and DC2's cts (E5) need main's confirmation once decision 13 lands.
- **Step D** (approved, not started): check_trust.lean dumps the ELF bytes from the kernel term and compares their sha; elf_from_lean.py stays as a cross-check. It is a separate trusted diff to main, after DC2.
- **Archival (not done; main asked to list):** after DC2's re-merge no longer needs them, tag archive/t3-{p16a,p16b,p16c,i16,sfix,d16} and delete those branches. Remove these worktrees and dirs:
  - wt-p16a, wt-p16b (remove its untracked decoder-check/.lake symlink first), wt-p16c, wt-i16, wt-sfix, wt-d16;
  - ct worktrees l11/rb/wt-1dcb4371 and l11/rb/wt-1dcb437167f55fbed15f9fd5ce8e38e3c11b837f, and l17/rb/wt-5a80acd8 (git worktree remove);
  - l16/p16{a,b,c}-lean.
  - Keep l11/rb/b-1dcb4371* and l17/rb/b0-5a80acd8 (the gated and ct ELFs) until the frame is recorded.
- **Write-up notes:**
  - TRUST row 16 lists every routine spec and internal hypothesis change.
  - wn = 2 takes the old mode-0 .Lnt_go path; only wn >= 3 with a zero interior runs the mode-3 walk.
  - No proof-found code bugs in it16.

## 000000000000000b. State (sixteenth lead, ad0ebb90e5983db67), handoff 2026-12-16

- **Dense it15 MERGED:** opt/track3 f06305cc = merge --no-ff of t3/i15 46ef0a91 (parents 20702131, 46ef0a91; same tree as i15). Dense ELF d34f7a0f, sparse 49933eab.
  - i15 = t3/p15a 01479ba5 (NW by P15a/P15a2 + p15b 79a4dc1f IU/TS + p15c B4), then merge of opt/track3 20702131, then 46ef0a91 (receipt = build.json, TRUST row 15 at TRUST.md:44, layout-iter15.txt).
  - ct d15 (uncached, l15/ct.sh; `logs/check_trust_d15.log`):
    - l.145646: 3914 jobs.
    - l.145647-55: 8 theorems with the standard 3 axioms; dense_load [propext, Quot.sound].
    - l.145656: 45594 constants. l.145657-9: d34f7a0f x3. l.145661: EXIT 0.
    - 0 sorryAx, 0 ofReduceBool. So Fn/Memcpy and Fn/Shortprune's bv_decide does not reach the final closure.
  - Re-gate vs 46259eae (`l16/rg15`, 6 rounds, clean checkout): +0 1.0315/1.0356, +16 1.0364/1.0388, +48 1.0333/1.0352; loads 30-40.
  - E6 (`l16/e6/E6-LOG.txt`, small files importing the ct oleans):
    - 4 positive controls pass; 5 jcc-flip negatives fail.
    - The tampered ELF fails check_trust at the sha step.
  - `git diff --stat be3f3e47` of Final/, Statement.lean, Track3/ and Decode.lean: empty.
  - TRUST row 15 names:
    - the sentinel `Track3.Targetcell.Fx.ptnLast` (State.lean), used in ts_scan;
    - SegsOk via `Track3.Targetcell.segsOk`, whose hS = `segSD` (TcsLayout);
    - the nvw invariant chain: `Track3.NvWrite.w_entry` proves it, `w_body` carries it, `nw_fallback_pre` converts it;
    - NW itself: `Track3.Nvw.v_body` / `nvw_image`.
- **Dense it16 = MT2, approved by main for proofs** (D16 a93a6bec: t3/d16 7afbf52d, ELF fdc25843, al16 52b039a3, al48 8810ab3f; `l12/d16/REPORT.txt`, HANDOFF.txt).
  - What MT2 is: M2 + WE2 + PW2 + TP. Cell walks with state in registers, a two-end-word window walk, a pair walk, and a branchy tcR P1.
  - 4-round gate vs d34f7a0f: +0 1.0478/1.0524, +16 1.0476/1.0508, +48 1.0492/1.0511 (`l16/mt2gate.log`). 0 new forms; 149/149.
  - Fallback is A = MWP (c3df8859), gated 1.036/1.039.
  - Proof base: t3/i16 5a80acd8 = f06305cc + merge of 7afbf52d (asm only).
  - Brief `l16/p16-common.txt`, rules `l16/proof-brief16.txt`.
  - P16a a4a324f4: BASE committed t3/p16a 2aece8c0 (98 chunks, ELF fdc25843, no sorry; relayed to P16b2/P16c).
    - Open in the base: NcLoop and its importers (M2, P16a's) and TcR*/chunk070_eq (P16c's).
    - Interfaces: NcRelink.aLmr = tA 560 + 7250 (CellPostE pc = aLmr); NtWEnd.WeJ with ntw_wtest ending at tA 306 + 8212 (t3_we); rsel_p ends at t3_pw or t3_m2, rsel_w at t3_m2; t3Prog indices >= 309 shift by -1; T3Permset 10640 -> 10639.
    - P16a now works on M2 and still owes the .Lm_r dispatcher lemma.
    - Copies of p15a-lean hold read-only lake-cache hardlinks: replace each file with a private copy (cp then mv) before building with env -u.
  - P16b a15bd930 handed off (t3/p16b 143f3a16; `l12/p16b/HANDOFF.txt`). Done: WePure we_win/we_vcount and PW pieces.
  - P16b2 ac573260: WE2 + PW2 continued.
    - Approved internal change: ModeRegs window branch fr .mode = 0 ∨ 3; mode_eq disjunctive; t7_split and its callers get fr .mode ≠ 3.
    - P16b2 makes it in ONE commit after the base, then P16a merges it.
  - P16c ac39cdd6: TP segment proofs done (t3/p16c 8853088f; TcRTp1.tsegT_ok, TcROk.hT).
    - It owns every TcR* file and SegR. It waits for P16a's base, then builds TcRLayout/SegR/TcROk/T3Targetcell.Contract.
    - It is at ~178k tokens: expect a handoff.
  - TRUST row 16 must cite each new routine's main spec, we_win/we_vcount, tsegT_ok, and the ModeRegs internal change.
  - Integration: clean re-gate vs d34f7a0f (3 alignments, D16's al method), E6, ct.
- **DC2 af292457 (decoupling phase 2, approved design C + trusted diff A):** t3/dc2 from f06305cc; brief `l16/dc2-brief.txt`; plan `l15/dc1/PLAN.txt`.
  - Before committing diff A it sends it to the lead (relay to main).
  - Evidence E1-E5. E1 is a type-hash dump built from a base build in l16/dc2-base-lean / wt-dc2-base (delete both after).
  - Main's rule: whichever of DC2 and it16 integrates second re-merges the other and runs its own ct.
- **Heavy jobs** (cap 2, lead clears each): ledger in `l16/heavy.txt`. Last state: slot 1 = DC2's base builds (Sparse, then Final.Dense), slot 2 = P16a's Fn.Targetcell build (P16a reports when it frees). P16c will ask for a slot for its post-merge build.
- **Step D** (approved, not started): check_trust.lean dumps the ELF bytes from the kernel term and compares their sha. elf_from_lean.py stays as a cross-check. Separate trusted diff to main; do it after DC2.
- **New rules (main):**
  - Only one benchmark at a time across BOTH tracks: `flock ~/.cache/nv-bench.lock <cmd>` in every gate/perf script (in meas-brief15 and proof-brief16).
  - `l16/ct.sh` supersedes l15/ct.sh. It logs "packages: reflinked from X" or "packages: fetched", and the package/Kraken HEADs against the manifest.
  - opt-track3's proof/.lake and decoder-check/.lake are gone, so ct fetches clean clones at the manifest revisions (accepted by main).
  - gen_dense uses `--decodercheck ~/track3-scratch/l12/d16/dc/.lake/build/bin/decodercheck`.
- **Notes for the write-up:**
  - t3_tcR's `.Ltr_Wvout/.Ltr_Wvin` `cmpq %r14,%rsi; jb` is an ordered pointer compare, proved safe from the bound Fx.bS (pS + 8M ≤ 2^47).
  - l9/dec.sh is broken (wt-s7/.lake points to the deleted wt-n6).
  - D16 premise: t3 it15 already beats t2 c41 at 1.0141/1.0244. Track 2's Pair mode needs a symmetric g, so it is not portable.
- **Cleanup done:**
  - Worktrees d15, s10, p15a/b/c, i15, s9d, p14 and the ct checkouts removed.
  - Branches tagged archive/t3-{d15,p15a,p15b,p15c,i15,s9d,p14} and deleted.
  - l15/p15*-lean, l12/s9d-lean and l12/p14-lean removed. t3/s10 (parked) and t3/d16 kept.
  - Leave the decoder-check/.lake symlinks in wt-p16* for removal before `git worktree remove`.

## 000000000000000a. State (fifteenth lead, a340a8706e8de416d), handoff 2026-12-16 ~09:30 UTC

- **Sparse it9 MERGED:** opt/track3 70260596 = merge --no-ff of t3/s9d e04edfb3 (ELF 49933eab; dense 46259eae).
  - check_trust_s9 (uncached, `logs/check_trust_s9.log`): 256903-256919 axioms (17 theorems, std; sparse_load is [propext, Quot.sound]), 256920 "78182 constants", 256921-256923 49933eab x3, 256925 EXIT 0, 0 sorryAx.
  - The first, cached ct failed on a missing Dense/Basic.olean (`logs/check_trust_s9-cachefail.log`).
  - Re-gate on a clean checkout, vs 781872eb, r6, load 61.6 -> 53.5 (`l15/rg9`): +0 1.0499/1.0379, +16 1.0498/1.0348, +48 1.0502/1.0382.
  - S9i's E6 a/b/a'/b'/c all fail as required (`l12/s9i/e6/E6-LOG.txt`).
- opt/track3 later commits: a2c4d381 (LEAD-HANDOFF: t3_nvw warning, s10 parked, lake cache) and 681af090 (TRUST: elf_from_lean.py listed as a trusted tool).
- **Sparse s10 PARKED** (see the LEAD-HANDOFF section "Standing warnings").
- **Dense it15 = D15's C1** (t3/d15 747a7f1f, ELF d34f7a0fe1edb49557ece27060ac245e6cef1bc4e1ec44f6bdc3076803ab83c5 = NW + IU + TS + B4), approved by main for proofs.
  - 10-round gate vs 46259eae: +0 1.0315/1.0366, +16 1.0348/1.0411, +48 1.0346/1.0395.
  - 0 new forms. Report: `l12/d15/REPORT.txt`.
  - Common brief: `l15/p15-common.txt`. Main's requirements: NW proved over the full 64-bit range; t3_tcs's sentinel lemma named in TRUST; no statement changes.
  - Base: t3/p15a d33a4ab9 (L0 for d34f7a0f, 90 chunks; Dense/Transfer maxRecDepth 100000; T3Permset denseProg 10643 -> 10640).
  - IU+TS + B4 DONE: t3/p15b 79a4dc1f, which merges d33a4ab9 and t3/p15c 33855e23. T3Refine/Contract and T3Targetcell/Contract build. Sentinel: `Track3.Targetcell.Fx.ptnLast`, used in TcsLoop.ts_scan. Changed internal hypothesis types: SegsOk.hS = SegSD (discharged by segsOk/segSD in TcsLayout), fast_spec.hStart = SegStartD, seg_fast_dense.hS = SegSD.
  - NW: **P15a2 a94211b966290777c RUNNING** in wt-p15a (t3/p15a; P15a left ab579667 with Fn/T3Nvw/* segments, 1887 lines).
    - Open: T3Nvw/Main composition, the chunk082 image lemma, w_body's Old-branch hypothesis not(0<=x<=9999 and L<=65528), the T3NvWrite/Spec rewrite, then merge 79a4dc1f.
    - It must report the name of the lemma that discharges the invariant (for TRUST row 15).
    - Handoff: `l15/p15a/HANDOFF.txt`.
- **it15 integration (next lead), after P15a2 reports:**
  - Merge opt/track3 (70260596 or later) into the it15 branch.
  - Receipt (dense d34f7a0f), TRUST row 15, layout-iter15.
  - TRUST row 15 must name: the sentinel lemma; the lemma that discharges SegsOk; the nvw caller invariant and its discharging lemma.
  - E6 via small files that import the built .olean (main's rule).
  - Clean re-gate vs 46259eae (>= 6 rounds, 3 alignments; D15's al patches are in l12/d15; start only at 1-min load < 64, record the load, never rerun).
  - `l15/ct.sh C d15` (uncached).
  - Report `git diff --stat` of Statement/ and Final/ vs be3f3e47 (main expects only hash/receipt lines).
  - Main verifies before the merge.
- **Decoupling refactor (main-approved design C, trusted diff A), phase 2 AFTER it15 merges.**
  - Plan: `l15/dc1/PLAN.txt`; scripts in l15/dc1/bin. DC1 a9975f529f0b7b6cd is done.
  - Required evidence: a type-hash dump of every Track4 constant before/after with an empty diff; one full ct per flavour; a whitespace change in Dense/Code05 runs 0 sparse jobs; `git diff --stat` shows Final/, Track3/, Statement and Decode untouched.
  - Then step D, with its own trusted diff: check_trust.lean dumps the ELF bytes from the kernel term and compares the sha with the receipt and the built ELF; elf_from_lean.py stays as a cross-check only.
- **Rules added this session (in l15/proof-brief15.txt and meas-brief15.txt):**
  - LOAD: start a gate only at 1-min load < 64, record the load, never rerun.
  - CPU: dev builds only for the modules being edited; at most 2 heavy Lean jobs at once, cleared with the lead; no busy polling.
  - E6 via small importing files.
  - Lake cache: clean builds under `env -u LAKE_ARTIFACT_CACHE -u LAKE_CACHE_DIR`; use `l15/ct.sh`.
- Cleanup done:
  - Worktrees removed: wt-i13, wt-i13b, wt-s9a, wt-s9b, wt-sf, wt-dv4, l12/sf/wt-al16/al48, and the ct worktrees.
  - Branches deleted: i13, i13b, s9a, s9b.
  - t3/sf and t3/sq-dv4 were tagged archive/t3-sf and archive/t3-sq-dv4, then deleted with -D.
  - Lean projects removed: l12/{s9a,s9b,i13,i13b}-lean.
  - Kept as templates until it15 merges: wt-s9d + l12/s9d-lean (sparse), wt-p14 + l12/p14-lean (dense).
  - Remove after it15: wt-d15, wt-s10 (t3/s10 parked, keep the branch), wt-p15b, wt-p15c, l15/p15{b,c}-lean.
- Agents this session (all done except P15a2):
  - S9i: integration.
  - D15: it15 search.
  - S10: s10 search.
  - P15a/P15a2: NW.
  - P15b/P15b2: IU+TS.
  - P15c/P15c2/P15c3: B4.
  - DC1: plan.
  - Log: `l12/agents.txt`.
- Write-up items:
  - bugs #3/#4 and the latent t3_nvw x=0 defect;
  - sde-it13/sde-s9 upstream;
  - the cumulative operand-form census;
  - elf_from_lean.py honesty note.

## 000000000000000. Standing warnings and parked work (fifteenth lead, a340a8706e8de416d)

- **WARNING (t3_nvw caller invariant, it15):** t3_nvw alone would misprint x = 0 when outlen <= 65504 (bsr of 0 leaves rcx unchanged). This is unreachable: t3_nv_write prints 0 <= x <= 9999 itself whenever L <= 65528, and t3_nvw hands outlen > 65504 to the old routine. The proof carries it as the internal hypothesis not (0 <= x <= 9999 and L <= 65528) on w_body's Old branch. Any change to t3_nv_write's thresholds or to t3_nvw's 65504 cutoff must revisit this; the proof will force it. Main lists it in the write-up as a proof-found latent defect (unreachable), next to bugs #1-4.
- **Sparse s10 PARKED (main, 2026-12-16).** S10 (l12/s10/REPORT.txt, REPORT-tc2hl.txt, HANDOFF.txt):
  - TC2+HL (t3/s10 f410a650) has an exact instruction geomean of at most 1.0127, so it cannot reach 1.02. Rejected.
  - RF (t3s_rf = generated copy of refine_sg from .L855 in F, plus HL+TC2 and the first-q loops; t3/s10 e1f1865b): one pre-committed load-gated shot, 4 rounds at +0 vs 49933eab (l15/rf). rf5 b772724f: cycles 1.0147/1.0065, instructions 1.0513/1.0264. rf4 4987b187: cycles 1.0116/1.0044. Load 48 -> 47. Both FAIL the 1.02 criterion.
  - Proof cost would be 3000+ lines (44 decoder merges need trampolines; F has 67 bytes left).
  - Do not spend more on s10 without a new idea.
- **Lake cache:** ~/.zshenv exports LAKE_ARTIFACT_CACHE/LAKE_CACHE_DIR. A cached ct (check_trust_s9-cachefail.log) built "successfully" and then failed on a missing Dense/Basic.olean. Use ~/track3-scratch/l15/ct.sh, which unsets both variables, for every clean check.

## 00000000000000. State (fourteenth lead, a76cb4463d93bd84a)

- **Dense it13 MERGED:** opt/track3 066cbd47 = merge of t3/i13 b31c15dc (ELF 6639844e). check_trust_d13 (`logs/check_trust_d13.log`): 140401-140409 axioms, 140410 "42999 constants", 140411-140413 6639844e x3, 140415 EXIT 0, 0 sorryAx. Re-gate (clean build) vs fa61e9f9 r6 cycles 1.0420/1.0427 (`l14/rg13`). E6 a/b/c (+ directive-flip variants) fail as required (`l12/e6/E6-LOG.txt`).
- **Dense it14 (EW4) MERGED:** opt/track3 be3f3e47 = merge of t3/p14 80a20c83 (ELF 46259eae). check_trust_d14 on 6c428fac (`logs/check_trust_d14.log`): 141688-141696 axioms, 141697 "43841 constants", 141698-141700 46259eae x3, 141702 EXIT 0, 0 sorryAx. Re-gate vs 6639844e r6 cycles 1.0594/1.0557 (`l14/rg14`). E6 in `l12/i14/e6/E6-LOG.txt`. No new operand forms vs it13.
- **build.sh fixed (in it14):** the layout step reads track 4's ELFs from `TRACK4_ELF_DIR` (default `.lake/verified-opt/track4`), checks them against `track4/receipt.json` and fails loudly. In a worktree without them, set `TRACK4_ELF_DIR=<opt-track3>/.lake/verified-opt/track4`. ct.sh copies them, so it is unaffected.
- **Sparse it9 = ICA + DV3 + CS (ELF 49933eab), PROVED.** CS is SF's filler (t3/sf bbc4b59a): it moves refine_sg's ACTIVE loop and CELLSTART init into F as t3s_cs, entered by the retargeted `call nextelement` at 0x40ac8f, which drops its return address. Main approved it after the 3 x 10 gate vs 781872eb: +0 1.0506/1.0363, +16 1.0491/1.0367, +48 1.0491/1.0363. The dead word at -8(%rsp) is a frame fact (`T3Cs.body_of_nx`).
  - Proof chain: S9c (CA, t3/s9a fe81cfd2), S9d (L0 for 49933eab, t3/s9d e9429d4f), S9e (t3s_cs, merge, 2e653f0c: Track3.Sparse EXIT 0, 76152 constants).
  - S9i a31cc6bb667a87481 is integrating on t3/s9d (wt-s9d) and has done: the merge of 066cbd47 (8cd45bfe), receipt f32230a1, layout-sparse-iter9 7ada2708, TRUST row 9 + sde-s9 + the row-13 SDE amendment, and sparse E6.
  - S9i's next step is to merge be3f3e47 (dense 46259eae).
  - The lead then runs a clean re-gate vs 781872eb (>= 6 rounds, both measures >= 1.02) and `l11/ct.sh COMMIT s9 --sparse` under a Monitor, sends the lines to main, and merges after main confirms.
- **Forms gap found and closed (S9i/FC):** COVERAGE9 had compared DV3 against ICA, not against 781872eb, so 9 sparse forms were new rather than 2. FC's `l12/fc/COVERAGE-S9.txt` covers all 9, and main accepted it. 10/10 PASS native and under SDE, with asm_tests.py run against **Kraken built at the trusted tree 711d3a8** (pin + track 4 patches). Kraken 3ed6ee76 lacks pcmpeqd, por and legacy movq. Residual: cmpq mem[abs] is covered only by the nearest form plus precedent.
- **Standard SDE setup for track 3 (main):** a Kraken runner (krakenrunner_x64/att2intel) built from a git-archive of the trusted tree 711d3a8, in `l12/fc/kt` (657M; build log `l12/fc/build.log`). Run Kraken's asm_tests.py against it natively and under SDE 10.13.1. Test every Kraken-semantics claim against the trusted tree, never against 3ed6ee76.
- **Write-up task (main): cumulative operand-form census.** For every operand form in the final dense and sparse ELFs, record whether it is covered by a pinned test, by our exact-form SDE tests, or accepted on a clause argument. A predecessor diff missed ICA's forms, so a per-iteration diff is not enough.
- Lessons:
  - A W32 `lea` stepped to `.done` hung the kernel. Fix: a continuation lemma over any rcx value (S9e's ce_61/ce_109, the TrivLRD.tl_901 pattern).
  - S9d once used `pkill -f` on its own check process, against the rules. The kill rule is now repeated in proof-brief13.txt.
  - / reached ENOSPC once. Check `df` before clean-checkout jobs, and remove each ct worktree once it is verified (briefs updated).
- Orphaned P13 lean processes (TargetcellCore in i13-lean, ppid 1) were killed with main's approval.
- Agents this session: I13, P14c and SF (inherited, done); S9d and S9e (done); I14 (done); FC (done); S9i (running). Log: `l12/agents.txt`.

### Running at handoff (00:58 UTC 2026-12-16)
- **S9i a31cc6bb667a87481** (wt-s9d, t3/s9d, Lean ~/track3-scratch/l12/s9d-lean, scratch l12/s9i). Done: merge of 066cbd47 (8cd45bfe), receipt f32230a1, layout 7ada2708, TRUST row 9 + sde-s9 + the row-13 amendment. Builds on that tree: Sparse EXIT 0 (lsp.log, 5028 jobs), Final.Dense EXIT 0 (ld.log). Now running sparse E6 (a2 build under its monitor; patches in l12/s9i/e6: (a) t3s_cs 0x40f1e7 jns->js, (b) cheapautom2 0x40efe3 jne->je, a2/b2 directive variants, (c) tampered ELF). After E6: merge opt/track3 be3f3e47 (receipt dense 46259eae; build.sh needs TRACK4_ELF_DIR=/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/.lake/verified-opt/track4), rebuild Sparse + Final.Dense, report the final sha. S9i has twice ended its turn while builds ran: if it goes quiet, check l12/s9i/*.log and resume it with SendMessage.
- No other agents or jobs. No monitors of the lead's remain.

### Next steps (fifteenth lead)
1. When S9i reports the final t3/s9d sha C: `df -h /`; clean re-gate: `~/track3-scratch/l14/rg13/run.sh` is dense-only, so copy it to l14/rg9 with BASE=~/track3-scratch/l12/base/sparse-781872eb, `counts.py ... sparse`, `outcheck.py --sparse`, >= 6 rounds; both cycles measures >= 1.02 (bundle measured 1.036-1.051).
2. `~/track3-scratch/l11/ct.sh C s9 --sparse` under a bounded Monitor (re-arm every 30 min; d13/d14 took ~80 min). Send main: log path with line numbers for the axioms, the constant count, the sparseElf/receipt/built shas (49933eab), 0 sorryAx, EXIT 0. Merge `git merge --no-ff C` into opt/track3 only after main confirms; remove the ct/rb worktrees afterwards.
3. Commit this State section to LEAD-HANDOFF.md if not yet there (it is committed on opt/track3 by lead14), update l12/agents.txt.
4. Branch cleanup after s9 merges: t3/i13, t3/i13b, t3/p14, t3/s9a, t3/s9b, t3/s9d, t3/sf, t3/sq-dv4 worktrees (git worktree remove, no --force; then git branch -d). SF's detached l12/sf/wt-al16, wt-al48 hold uncommitted .nops patches (saved as l12/sf/al16.patch, al48.patch): ask main before discarding. l12/fc/kt (657M trusted-tree Kraken runner) is the standard SDE setup: keep.
5. Write-up items: bugs #3/#4; sde-it13/sde-s9 upstream to Kraken; cumulative operand-form census.
6. Next optimization targets are main's call (no it15/s10 candidate staffed). Parked: B4 (t3/dq 283121de) dense filler.

### Briefs
- ~/track3-scratch/l12/proof-brief13.txt, meas-brief13.txt: replace a76cb4463d93bd84a with the new lead id. They now include KILL RULE and DISK.

## 0000000000000. Next lead: start here (thirteenth lead's final update, a24dba6a4e94c26a7)

- **Dense it13 PROVED:** t3/i13 864b09ec (P13a + P13b), Final.Dense EXIT 0, 16/16 standard axioms, trusted diff empty vs d14ddbcc. Contract* has only the forced index remaps. Reports are in `l12/p13a/` and `l12/p13b/`.
  - **I13 a215f2541aae8b8bc** is integrating on t3/i13 (wt-i13): merge opt/track3, receipt, TRUST row 13 (from `l12/trust-row13.txt`, plus the stray row-12 fix and `sde-it13/`), layout-iter13.txt, and E6 (a)/(b)/(c) per `l12/e6/plan.txt`.
  - Then: run the re-gate of the integration commit's clean rebuild vs fa61e9f9 (>= 6 rounds, both measures; main may also want the 3 x 10 alignment gate). Run `~/track3-scratch/l11/ct.sh COMMIT d13` under a Monitor (re-arm on expiry). Send main the log lines (axioms, constant count, shas, EXIT 0, 0 sorryAx). After main checks them, `git merge --no-ff COMMIT` into opt/track3.
- **Dense it14 = EW4** (t3/ew4 695a38c2, ELF 46259eae; alignment gate passed). **P14c a8421d3c3d08da88a** (wt-p14, t3/p14) has phase 2 built and is doing ExSpec and the Contract glue. It rebases onto the merged it13 at integration (only Fn/T3Isautom, Dense/*, t3.s and the T3Permset remap differ).
- **Sparse it9 = d08e2a2b** (ELF b85764d8) MISSED +16 (1.0193). **SF a75097b2a1f53ade3** (wt-sf) is looking for a filler of >= 0.5%. Accept the bundle only if every placement of the 3 x 10 alignment gate vs 781872eb reaches >= 1.02 on both measures. **S9c a93fa960fd2f7dbfc** (wt-s9a, t3/s9a) does CA on d08e2a2b and then the sparse integration (IA, DV3 and the glue are done). If SF finds a filler, the proof needs one more routine.
- B4 (t3/dq 283121de) is parked as a dense bundle filler.
- Write-up items: EW3's pointer-compare counterexample (bug #3), cheapautom2's ptn[n] OOB (bug #4), and upstreaming sde-it13 / sde-s9 to Kraken.
- Brief `l12/meas-brief13.txt` now has the POINTER COMPARES and STRIDE BOUNDS rules. Proof brief: `l12/proof-brief13.txt` (change the lead id when you take over). Agent log: `l12/agents.txt`.

## 000000000000. State (thirteenth lead, a24dba6a4e94c26a7)

- Operand forms for it13 are done, and main accepted keeping the asm. The note is `~/track3-scratch/l12/forms/COVERAGE.txt`. No pinned Kraken asm test has the exact form of any of the three. Each form uses the same clause as forms proved in fa61e9f9. The clauses are identical in the pin, in pin+patches and in Kraken 3ed6ee76. Three exact-form SDE tests (`l12/forms/sde/*.S`) pass 3/3 natively and under SDE 10.13.1. `run.log` sha256 54329137fd0f1b2446c907bfd6e184a5a38b7b33813219e6c18d590681d55cec.
- The TRUST row 13 draft is `l12/trust-row13.txt`. At integration, fill in the proof names, copy `l12/forms/sde/{*.S,run.log}` to `experiments/verified-opt/track3/sde-it13/` (untrusted evidence, committed with it13), and move the stray duplicate row 12 line at the end of TRUST.md (after "Reproducing the check") out of TRUST.md.
- Write-up item (main): upstream the three sde-it13 tests to Kraken.
- P13b: B2Pure.lean built (t3/i13b cd147ae0: `tally_two_eq`, `place_two_eq_model`; statements forwarded to main). P13b's asm part waits for P13a's base. P13a: L0 for 6639844e regenerated, sha matched, literal-index remap and base commit next.
- **Alignment gate (main's definition, use it for every future track-3 gate):** keep the baseline ELF fixed and build the candidate three times: +0 (as is), +16 and +48. In the shifted builds every new or changed routine moves by that many bytes: add `.nops K, 11` after the `.nops (0x40 ...)` line of the pad before each such routine, uncommitted, in a detached worktree. Each build gets 10 rounds of counts.py and must reach >= 1.02 cycles on both total and geomean. This rules out gains that come from lucky placement against 64-byte lines and 32-byte fetch blocks. Used first for sparse it9 (`l12/g9/run.sh`, builds `l12/rb/b-al16`, `b-al48`).
- **Sparse it9 = ICA+DV3** (SQ, t3/sq-dv f6ed5fe2, ELF bda9d54f, clean rebuild checked `l12/rb/b-f6ed5fe2`) is approved by main on condition that it passes the alignment gate vs 781872eb before any proof starts. If any build falls short, add one more sparse filler and re-gate the bundle. Coverage of its 2 new forms is in `l12/forms/sde9/COVERAGE9.txt` (2/2 SDE pass). Proof estimate 2.3-3.6k lines (IA, CA, DV3; SQ `l12/sq/REPORT.txt`).
- Sparse it9 passed the alignment gate (`l12/g9`, cycles vs 781872eb, 10 rounds: +0 1.0272/1.0219, +16 1.0269/1.0212, +48 1.0267/1.0229). Proofs: **S9a aa883c0907433e402** (wt-s9a, t3/s9a, `l12/s9a-lean`: base L0 for bda9d54f, IA, CA, integration) and **S9b a7bb3680d7d51a0b6** (wt-s9b, t3/s9b, `l12/s9b-lean`: DV3 + call glue). Brief `l12/proof-brief13.txt`. At integration: receipt with both shas (the dense sha will be it13's if it13 merges first; rebuild after the merge), TRUST sparse row 9 (CPU: POPCNT, SSE4.1 pminsd if CA uses it; forms from `COVERAGE9.txt`; copy `sde9/` to `sde-s9/`), layout-sparse-iter9.txt, re-gate, check_trust_s9 --sparse.
- **E6 for it13 (approved by main, also earlier to the twelfth lead):** work in a scratch copy of the integration commit and log to `l12/e6/`.
  - (a) In the generated Dense L0, flip one byte of an instruction in t3_rcnt (chunk076). Rebuilding Final.Dense must fail.
  - (b) The same with a byte in t3_rb2's place loop (chunk078).
  - (c) A tampered ELF (one byte in t3_rb2) with the real proof must fail at check_trust's sha step.
  - Main's refinement for (a) and (b): the flipped bytes must still decode to a valid, different instruction (a jcc condition nibble, an imm/disp byte, or a ModRM reg field), so that the failure is semantic. Record the original and flipped instruction text with each first error.
- **Dense it14 candidates from DQ:**
  - SY (t3/dq f7e49da8, t3_iasym: only rows with perm[i] != i) gives 1.0628/1.0533 but is correct only for symmetric g. Main accepts it in principle as a proof-internal contract change if three conditions hold. (1) Symmetry becomes a hypothesis of Dispatch.IsautomC and its callers, discharged to the root from the reader's g (precedent: track 2's GSymm.lean, rowsOf_symm); the trusted diff stays empty. (2) A cited invariant that g is unchanged from the reader to every isautom call. (3) A cost estimate before staffing.
  - Gate the exact variant (no symmetry) first and prefer it if it is close.
  - Outcome: the exact variant **EW** (t3/dq 5cfb01a7, `t3_iaex`) gives 1.0584/1.0539 vs 6639844e, as fast as SY, so **SY is dropped** and IsautomC is unchanged.
  - Main requires a **named pair-cover lemma** in EW's proof: every pair i<j with i or j moved is checked in phase 1 (moved rows) or phase 2 (moved columns), and fixed-fixed pairs are trivial.
  - Send main the final it14 candidate with its forms and cost.
  - B4 (1.0047/1.0072) is dropped; it is a possible bundle filler only.
- **Dense it14 = EW3 alone (main approved).** t3/dq 496efeaa, ELF 98768e05, 1.0585/1.0569 vs 6639844e, no new forms. B4 is parked as a later bundle filler (283121de; cheaper once B2 is proved). The bundle B4EW3 is 432313c1 / edf913b8.
  - PASSED +0 1.0600/1.0564, +16 1.0590/1.0589, +48 1.0595/1.0566; clean rebuild 98768e05 ok. **P14 aa4c02abfae41993b** (wt-p14, t3/p14, `l12/p14-lean`) proves it.
  - Gate: a 10-round alignment gate (`l12/g14/run.sh`, DQ's builds `l12/dq/bEW3{,-al16,-al48}`). t3_iaex is shifted; t3_isautom keeps its fixed slot address, and its old body already moves by 5 bytes.
  - Proof: an agent on a branch from P13a's base (t3/i13 1e30bb0e or later) with the pair-cover lemma against PureMain's RowW, rebased at integration.
  - Conditions: IsautomC unchanged, empty trusted diff, still-decoding E6 flips in t3_iaex's phases, clean-checkout rebuild and re-gate at integration, check_trust_d14 under a Monitor.
- **it14 = EW4** (t3/ew4 695a38c2, ELF 46259eae1dfa3be2b0a94bad76c2fc8c73dec8d074958d5b82198ac918fdc4a2). Approved by main. The alignment gate PASSED (`l12/ew4`): +0 1.0593/1.0554, +16 1.0591/1.0550, +48 1.0590/1.0520. P14 has rebased onto it (t3/p14 7f136e66). EW3 (496efeaa) is unprovable.
- **Write-up example (the proof caught a bug; the third after refine_sg jg->ja and nv_put_core's pointer compares, and the second ordered-pointer-compare violation).** EW3's t3_iaex phase 2A looped `cmpq (%rsp),%rbp; jae` with rbp = &g[i][w] and the limit &g[64w][w]. IsautomC's `CellsAt 8 g .. (M*n)` allows the graph block to wrap past 2^64. P14's counterexample: M=2, n=128, perm swaps 64 and 65, the only edge is {0,64}, g = 2^64-16. For w=1, rbp = 2^64-8 is not below the limit, which wraps to 1016, so phase 2A exits at i=0. Phase 2B masks with after(0), which drops j=64, and the routine returns TRUE where isautom is FALSE. Fix (EW4): compare the index rbx against 64w. IsautomC stays frozen.
- **Rule for every measurement brief (main):** before any gate, review the new asm for ordered compares (jb/ja/jae/jbe, cmov{b,a,..}, set{b,a,..}) on pointers. The rule is now in `l12/meas-brief13.txt` (POINTER COMPARES).
- **Agent chain (latest):**
  - dense it13: P13a (t3/i13; EQ+WS proved 05b7b2fb) and P13b (t3/i13b; B2 run built baf9543b, NcLoop next).
  - dense it14 EW4: P14 handed off to P14b, which handed off to **P14c a8421d3c3d08da88a** (wt-p14, t3/p14 cb72a5dc: pure + phase 1 + half of phase 2; handoffs in `l12/p14/`, `l12/p14b/`).
  - sparse it9: S9a handed off to **S9c a93fa960fd2f7dbfc** (wt-s9a, t3/s9a: base 381b96b0, IA 9458c10e t3s_isautom_spec; does CA, then the integration). **S9b a7bb3680d7d51a0b6** (t3/s9b f77f37c4: t3s_distvals_spec; call glue building).
- **Sparse it9 asm is now t3/sq-dv4 d08e2a2b** (ELF b85764d804cf8c1619a16979d6e4f567ffe9bb183147baade5542824a1f7b5d0). Main approved it, conditional on the 10-round alignment gate (`l12/dv4/run.sh`). f6ed5fe2 is unprovable.
- **Write-up example, bug #4 (found by S9c):** t3s_cheapautom2's 8-lane block skip `addq $8,%rax; jmp .Lc2_v` can land on i = n when ptn[n-8..n) are all <= level (e.g. n = 8 with a discrete partition). `jg .Lc2_sing` then reads ptn[n], outside CellsAt 4 p ptn n. If ptn[n] > level it reads further and can return a wrong result. Fix: `cmpq %rcx,%rax; jae .Lc2_fin` after the stride. The routine grows by 9 bytes inside pad10, so t3s_distvals stays at 0x40f080.
- New brief rule (main): every block skip or unrolled loop re-checks the bound after each stride, before any read (`meas-brief13.txt` STRIDE BOUNDS).
- Main: Callees.lean's DistvalsSpec at t3sDistvalsA is proof-internal (SortintsSpec precedent); Final/Sparse.lean and the trusted list are untouched.
- **d08e2a2b MISSED the alignment gate at +16** (`l12/dv4`: +0 1.0277/1.0240, +16 1.0245/1.0193, +48 1.0260/1.0204). Main ruled: no lower-load rerun (that would be fishing). Instead **SF a75097b2a1f53ade3** (wt-sf, t3/sf from d08e2a2b, 3 h box) looks for a filler of >= 0.5%. Re-gate the whole bundle at 3 x 10 rounds vs 781872eb, and accept only if every placement reaches >= 1.02 on both measures. S9c continues with CA meanwhile.
- DQ a814eba10c8615548 (wt-dq, t3/dq from b700f3e1, brief `l12/meas-brief13.txt`, 3 h box): dense it14 candidates vs 6639844e, starting with a profile at THROTTLE = 0 (`l12/prof/d13-bysym.txt`). New baseline copy: `l12/base/dense-6639844e`.

## 00000000000. Next lead: start here (twelfth lead's final update, ad36431d8cc4d96ca)

- **opt/track3 = d14ddbcc + handoff**: dense **it12 fa61e9f9** merged (d14ddbcc; check_trust_d12 log lines 131689 "41811 constants", 131694 EXIT 0, 0 sorryAx), sparse **it8 781872eb** (844a43e5). Both verified by main.
- **Dense it13 APPROVED = DN's BW** (EQ + WS + B2; t3/dn b700f3e1, ELF 6639844e2a3cff21349978e1dad0f46b3e7bf75b7b60514025be433f98c5504a, clean rebuild checked `l12/rb/b-b700f3e1`): vs fa61e9f9 r4 1.0412 / 1.0427, r6 1.0407 / 1.0421 (`l12/dn/counts-BWr6.json`). Report `l12/dn/REPORT.txt`. No new mnemonics vs fa61e9f9 (objdump diff empty; POPCNT only).
  - Proof agents (report to the lead; SendMessage them the new lead id first): **P13a acad88fe521635198** (wt-i13, t3/i13, Lean `l12/i13-lean`: base L0/indices/T3Prog, EQ+WS (t3_rcnt, wn=2..4), integration + axioms), **P13b ac1954dc5edc68f68** (wt-i13b, t3/i13b, Lean `l12/i13b-lean`: B2 t3_rb2 with main's named lemma `place_two_eq_model` against the existing Model.place).
  - Main's conditions: RefineContract/model/Contract* statements unchanged; no trusted diff; re-gate at integration from a clean checkout of the cited commit (>= 6 rounds, both measures, vs fa61e9f9); **E6-style negative test** on t3_rcnt/t3_rb2 (plan sent to main: flip one byte in each in the generated Dense L0 in a scratch copy -> Final.Dense must fail; tampered ELF -> check_trust sha step fails; await main's ok on the plan); TRUST row 13 with CPU features + new instruction forms/SDE coverage; check_trust_d13 under a bounded Monitor (re-arm on expiry; two wake-ups were missed this session).
  - Integration recipe (as it12): when P13a reports Final.Dense EXIT 0, merge opt/track3 into t3/i13 if it moved, build.sh (check both shas), receipt = build.json, TRUST row 13 (after row 12), layout-iter13.txt = layout_check(track4 dense, new) + "## it13 vs it12" section (see layout-iter12.txt), commit, `l11/ct.sh COMMIT d13`, merge after EXIT 0.
- **Sparse:** SQ aa89ac77a96c1c651 (wt-sq, t3/sq from ICA 0d792dfe) runs a 2-hour box (started ~19:30). **Correction:** the earlier "sparse leaders memory-bound, IPC ~1" was a perf throttling artifact (max sample rate 1800/s; ~2200 THROTTLE events): real IPC 2.9-3.8 per routine, 3.23 overall; L1/L2 miss bound ~1.08; mispredicts ~6% of cycles (up to 20% on cfi/multipede). SQ redirected to branchless stand-ins at the worst mispredict sites. Main's rule: if nothing reaches >= 1.02 on both with ICA vs 781872eb, park ICA+AH and record "sparse plateaued at s8" (NOT "memory-bound") and move capacity to dense. Parked: ICA (t3/sm ddf4eaa0, 1.019-1.022 / 1.016-1.017), AH, NW (t3/sn), K1 (t3/km), dense E2 (t3/de d454e391, 1.002 / 1.010, filler only).
- **Operand-form task (main, mandatory for TRUST row 13):** a mnemonic diff is not enough (track 2 found 32-bit cmovcc and subl r32,r32 uncovered). Script `~/track3-scratch/l12/forms/forms.py ELF` (objdump -M suffix; classes: legacy r64/r32/r16/r8, r8-r15 as r64x/r32x/..., xmm vs xmmH, mem[base/index/scale], imm, rel). Diff 6639844e vs fa61e9f9 (`l12/forms/newforms.txt`): three new forms, **andq mem[r64x],r64** (0x40ae07 `and -0x10(%r13),%rax`, t3_rcnt), **cmovneq r64x,r64** (0x40b454 `cmovne %r11,%rcx`, t3_rb2), **movslq mem[r64/r64x/4],r64x** (0x40b441 `movslq 0x4(%rdi,%r8,4),%r11`, t3_rb2). TODO: find each form's SDE differential test in the pinned Kraken (7e805ea8; ask main/track 2 where the SDE tests live), or give a semantic justification, and list them in TRUST row 13. If uncovered, ask main (an asm change to covered forms is an option).
- Profiling pitfall: use periods large enough not to throttle (SQ used 4M cycles / 12M instructions) before comparing per-symbol ratios.

## 0000000000. Next lead: start here (written by the twelfth lead, ad36431d8cc4d96ca)

- Scratch `~/track3-scratch/l12` (briefs `l12/proof-brief.txt`, `l12/meas-brief.txt`, agents `l12/agents.txt`, reports `l12/<name>/REPORT.txt`, gates `l12/gate/`, profiles `l12/prof/`). Clean-checkout trust checks still use `l11/ct.sh COMMIT NAME [--sparse]` (worktrees in `l11/rb`).
- **Merged into opt/track3 (local only):** d11 TC2b (999fb5b9; check_trust_d11 lines 130648 axioms, 130657 "41225 constants", 130658-130660 e34b4a48, 130662 EXIT 0); **sparse 8 = n16 + XA2** (844a43e5 from t3/s8i ae91f19e = 999fb5b9 + t3/xr a6699263 + receipt/TRUST row 8/layout-sparse-iter8.txt; ELF 781872eb; re-gate vs 73ddc63f r6 1.0462 / 1.0308 (`l12/gate/s8-vs-s7-r6.json`); check_trust_s8 lines 239459 axioms, 239477 "73846 constants", 239478-239480 781872eb, 239482 EXIT 0). XA2's loop-level contract `Track3.SpNvReadE.t3s_nv_read_e_spec` (Pre nde <= 2^32), `MainI.l13_dead`.
- **Dense 12 = DM's M1 bundle** (approved by main): asm t3/dm e6b635e4, ELF fa61e9f9 (clean rebuild checked), re-gate vs e34b4a48 r6 1.0975 / 1.0747 (`l12/gate/d12-vs-d11-r6.json`). Proof: P12a (count side S1+M1: RselLoop, RselPop, seg_ncCountD, seg_ntD; integration) + P12b (trivial pass T1/T2 in t3_rout: seg_trivD, main's named lemma `rout_store_committed` in Fn/T3Refine/TrivRoutD.lean). t3/i12 986fc341 builds Final.Dense; a57ba8be = + opt/track3 844a43e5 + receipt (fa61e9f9 / 781872eb), TRUST row 12, layout-iter12.txt. **check_trust_d12** (clean checkout of a57ba8be, log `logs/check_trust_d12.log`, sentinel `l12/ct-d12.out`): when EXIT 0, report lines to main, then `git merge --no-ff a57ba8be` into opt/track3.
- Profiles (`l12/prof`, remove-all geomean bounds via `l11/sx/scripts/pi.py ps-X.txt`): dense e34b4a48: t3_refine 68% (by region in `l12/dm/REPORT.txt`: trivial pass ~34%, pair count 14%, window count ~22%); sparse 781872eb: refine_sg 23.7, tp963 18.3, ntc4 11.1, targetcell 10.3, nv_read_e 7.9.
- Sparse measured and parked: ICA (t3/sm ddf4eaa0: unrolled t3s_isautom + SSE cheapautom scan) 1.0217 / 1.0157, r6 1.0192 / 1.0169 (0.4% short); K1 (k=1 TPMC split, t3/km) loses. Remaining sparse idea: all-hit cells (.Ltp_rr, 65% of hit cells). Dense next ideas (DM): compacted nonzero workset word list (311M of 928M window words are 0; model/scratch change), wn==2 mode (~0.6%). Profile fa61e9f9 before choosing.
- Pitfall: a Monitor expiring after 30 min during a 70-min check_trust missed the wake-up; re-arm monitors on expiry.

## 000000000. Next lead: start here (written by the eleventh lead, adc0909f524bf6af8)

- Scratch `~/track3-scratch/l11` (proof brief `l11/proof-brief.txt`, measurement brief `l11/meas-brief.txt`, agent list `l11/agents.txt`, reports `l11/<name>/REPORT.txt`). Clean-checkout trust checks: `l11/ct.sh COMMIT NAME` (new detached worktree `l11/rb/wt-COMMIT`, reflinks opt-track3's `.lake/kraken` and the proof's `.lake/packages`, rebuilds the ELF to `l11/rb/b-COMMIT`, runs check_trust with that ELF to `logs/check_trust_NAME.log`); `l11/ct2.sh` reruns in an existing one.
- **Accepted and merged into opt/track3 (local only):** d8 IApc (59ddab68; check_trust_d8 lines 126032 axioms, 126041 "39291 constants", 126042-126044 bac6ab7b, 126046 EXIT 0), d9 A4L (73e88800; check_trust_d9 126980, 126989 "39439 constants", 126990-126992 a61af7e2, 126994 EXIT 0).
- **d10 ACCEPTED-pending-main / merged 6c73be91**: check_trust_d10 (third run, clean checkout of 9b5d7cd0) lines 128660 axioms, 128669 "40528 constants", 128670-128672 71b9b266, 128673 passed, 128674 EXIT 0, 0 sorryAx.
- d10 history (t3/i10 **9b5d7cd0**, ELF 71b9b266): proof built (I10), receipt/TRUST row 10/layout-iter10.txt in 299a77f8. First check_trust_d10 failed only at the sha step (`logs/check_trust_d10-fail1.log`): stale unimported `Dense/Code10.lean`/`Code11.lean` (track 4 leftovers) defined chunk067-069_bytes and `elf_from_lean.py` (globs Dense/*.lean) picked them up; 9b5d7cd0 deletes them. The rerun was killed by the session restart (`-killed.log`); third run passed (above).
- **d11** (t3/i11 **c2ef8852**, ELF e34b4a48, on top of i10 incl. the Code10/11 fix): proof built (I11; fix: T3Permset/Contract literal index 10645 -> 10643), receipt/TRUST row 11/layout-iter11.txt; re-gate vs 71b9b266 PASSED 1.0396 / 1.0243 (`l11/gate/d11-vs-d10-r6.json`). check_trust_d11 running. Merge only after d10 is merged and d11 passes.
- **Sparse:** n16 (t3/i8s cdeabd63, ELF 7c23b3b8, Track3.Sparse builds, standard axioms; S8G) MISSED its re-gate (1.0372 / 1.0196, `l11/gate/s8-vs-s7-r6.json`); main: no rerun, park on t3/i8s, ship only as a bundle n16 + one change gated vs 73ddc63f. SX (`l11/sx/REPORT.txt`): TC (sparse-mode targetcell) < 1.0, dropped; **XA2** (t3/sx 934d7db8, ELF 781872eb: t3s_nv_read_e runs m iterations of main's edge loop .L13; call rel32 at 0x40119d) idle gate vs 73ddc63f PASSED 1.0459 / 1.0312 (`l11/gate/xa2-vs-s7-r6-idle.json`). Main accepted a loop-level contract on conditions: proof-internal (Final/Track3/Decode/check_trust unchanged) and the contract statement sent to main BEFORE the re-proof. Agent XP (a7e13445181fbf7e0) drafts it (no proof) and reports to the lead and main. After approval: proof agents on t3/sx rebased onto t3/i8s (n16's proof), receipt/TRUST sparse row 8/layout-sparse-iter8.txt, check_trust_s8 on opt/track3 + the sparse branch (receipt must carry the current dense sha).
- Pitfalls met: stale literal indices make `rfl`/`decide` unfold huge programs (Head.lean "timeout" was tA 216 vs 398; SparsenautyDefs 13876 -> 13875; T3Permset 10645 -> 10643): grep literal indices after every L0 regeneration. Kernel "deep recursion" on a concrete step in a 486-directive program: make the step lemma generic in the program and prove the fetch fact once by `decide +kernel` (S8G's lea_rcx_rax_m1 + tp_lea298). Delete generated files gen_dense no longer emits (elf_from_lean.py globs).
- **Running at handoff:** check_trust_d11 (clean checkout `l11/rb/wt-c2ef8852`, log `logs/check_trust_d11.log`, started ~11:30): when EXIT 0, report lines to main, then `git merge --no-ff c2ef8852` into opt/track3 (it is a descendant of 9b5d7cd0). XR (aa68a8bf0af9ebb81): XA2 re-proof on t3/xr (from t3/sx 934d7db8 = t3/i8s + XA2 asm), Lean `l11/xr-lean`, report `l11/xr/REPORT.txt`; send it the new lead id first. Main's approved contract requirements: (a) k+m <= trip count, (b) reads = m successive ReadsAs steps in order, (c) r11 and other extra clobbers proved dead at .L13 explicitly. Then: receipt (both shas), TRUST sparse row 8 (n16 + XA2, CPU POPCNT), layout-sparse-iter8.txt, check_trust_s8 (--sparse) from a clean checkout of opt/track3 + t3/xr merged.

## 00000000. Next lead: start here (written by the tenth lead, a4348090a2674d8f9)

**Approved and frozen by main (all rebuild-checked from the cited commit):**

| it | flavour | asm commit | ELF | gate vs previous | proof state |
|---|---|---|---|---|---|
| dense 8 | IApc popcnt t3_isautom | t3/db f4bf56a1 | bac6ab7b | 1.0834 / 1.0715 vs a105feec | P8 on t3/d8 (wt-d8, Lean l10/d8-lean): Fn/T3Isautom.Contract builds; Final.Dense build + axioms running (`l10/p8/b-final.log`) |
| dense 9 | A4L t3_refine | t3/d9 **d1a4908f** | a61af7e2 | 1.0458 / 1.0321 vs bac6ab7b | DONE through T3Refine/Contract: t3/d9b a54ce14c (P9a+P9b) |
| dense 10 | nv port + t3_cheapautom + popcnt t3_permset | t3/dc 9045f7f8 | 71b9b266 | 1.0412 / 1.0794 vs a61af7e2 | P10a on t3/p10a (merged t3/p10b permset leaf 06191217): leaves + all switches built, call-site modules building |
| dense 11 | TC2b t3_targetcell + t3_tcR | t3/dc f22d070c | e34b4a48 | 1.0386 / 1.0229, 1.0392 / 1.0235 vs 71b9b266 | P11c on t3/p11 (wt-p11, l10/p11-lean): only TSegWv left (TcRWv2.lean); then tcROk, dense_t3_targetcell_spec', NautyState targetcellA := 0x40a140 |
| sparse 8 | n16 (ntc4 x16, scan x16, unhit prefix, sortints popcnt) | t3/xa b3a0a848 | 7c23b3b8 | 1.0351 / 1.0201 vs 73ddc63f (thin: 5 runs 1.0201-1.0233) | ntc4 body+glue DONE (t3/s8 18b84531: T3NtCount4/, Lib/Unroll.lean, JmpRaw, Whole; NtCntW/NtFront build); S8D now on T3Triv WLabels/WSegs/Shadow/Whole0 (t3/s8); S8B scan TSQ c (t3/s8b); S8E partition BPartP/BPart + sortints readout (t3/s8c e2f9ce81) |

**Main's conditions:** re-gate dense 11 vs 71b9b266 and sparse 8 vs 73ddc63f at integration (>= 6 rounds, idle host if possible; a miss on either measure = does not ship). TRUST rows must list CPU features (POPCNT for every new row; nothing needs lzcnt/BMI/AVX). Order/bounds lemmas required for every changed bit-visit order (done for isautom: Order.lean; permset: inv_step_any, taken_lt, zero_step, or2_spec; sortints: S8E to state). Recheck every ELF sha by a clean detached-checkout rebuild before freeze and check_trust (`l10/rb` pattern). Route D: only with a proposal to main showing the gain over the bsr/popcnt/SSE version (none needed so far: lzcnt +0.001, tzcnt +0.3%).

**Running agents (they report to a4348090a2674d8f9; SendMessage each the new lead's id first):** P8 a18b9ebc4b880aba0, P10a a52a670fb7c6c33f6, P11c a9dc8b5dca14a91ce, S8B acdfe8369639d75be, S8D a3b1b9926e2679ab0, S8E aebc47a015658082b. Finished: DA, DB, XA, XB, XC, DC, UR, P9a, P9b, P10b, P11, P11b, S8A, S8C (reports `l10/<name>/REPORT.txt`, handoffs `HANDOFF.txt`).

**Integration (lead's job, not yet started):** (1) when P8 reports Final.Dense + axioms: receipt (build.json), TRUST row 8 (+ CPU line), layout-iter8.txt, rebuild check, check_trust on t3/d8 (new log name check_trust_d8), report lines to main, merge into opt/track3. (2) d9: merge t3/d9b onto the merged d8; re-point isautom/targetcell/refa +0xc0 (NautyState isautomA/targetcellA/refineA, Fn/T3Isautom addresses; P8's proof is at 0x40a380, must move to 0x40a440), regenerate L0 for a61af7e2, build Final.Dense, receipt/TRUST 9/layout, check_trust. (3) d10: merge t3/p10a (NautyState conflict near targetcellA), L0 for 71b9b266, same. (4) d11: merge t3/p11, L0 for e34b4a48, re-gate, same. (5) sparse 8: merge t3/s8, t3/s8b, t3/s8c (identical regenerated Sparse/ files; check), finish T3Triv Glue/GlueW/Body/Top composition, RefineSg, Final.Sparse, re-gate, check_trust_s8. Main merged-only-after-check_trust rule applies.
**Parked:** dense nothing; sparse: XC's sparse-mode targetcell (geomean bound ~1.028, ~1.5k lines), XB's AP+A4 (~1.2%), XC's G (rejected).

## 0000000. Tenth lead (2026-12-15)

- Lead id a4348090a2674d8f9, scratch `~/track3-scratch/l10` (common brief `l10/common-brief.txt`). Baselines: dense a105feec, sparse 73ddc63f. Track 2 check30 leads dense by ~1.04 geomean / 1.09 total (frame 46), so dense candidates are weighed again.
- Dense profile of a105feec (`l10/dprof/perf-d7.data`; total / per-process-normalised): t3_refine 60.6/59.4, t3_targetcell 12.6/10.0, t3_isautom 11.7/9.3, nv_read 5.1/8.7, main 1.9/3.3, permset 1.7/2.4, cheapautom 1.5/1.0, nv_write 1.0/1.5.
- Measurement agents (worktrees `~/track3-scratch/wt-<x>`, branches t3/<x> from 5630db70, reports `l10/<x>/REPORT.txt`): DA dense t3_refine; DB dense nv_read/nv_write port of the sparse leaves, isautom, permset, targetcell; XA sparse tp950/ntcount own-code tuning; XB sparse NT first position / divide; XC sparse leaves.

- **Dense it8 = IApc** (approved by main): t3/db f4bf56a1, t3_isautom rewritten in place with popcnt (b = popcnt(x ^ -x), x &= x-1, lowest bit first; bsr is slow on this Zen 4 host), ELF bac6ab7b..., 0 bytes outside F, counts vs a105feec 1.0834 / 1.0715 (r6). Integration t3/d8 (wt-d8, merge 0664e33b), Lean `l10/d8-lean`; proof agent P8 re-proves Fn/T3Isautom (main requires named order-independence and in-bounds lemmas; TRUST row 8 must list POPCNT).
- **Dense it9 = A4L** (DA, t3/da 920c4664; 4-word window count loop + singleton init fast path): rebased on IApc as t3/d9 df42d35a, ELF a61af7e2..., vs bac6ab7b 1.0458 / 1.0321 (r6, `l10/d9/counts-d9-vs-IApc.json`), outcheck 149, decoder 0. Moves targetcell/isautom/refa +0xc0 (3 data slots). Proof: P9a (base: L0, T3Prog, k*, ModeRegs rbp; then Init/TrivCell/NcLoop*), then P9b (NcCountT1/T2/T3/Blocks) from P9a's base; Lean `l10/d9-lean`. Integrate after check_trust_d8.
- **CORRECTION**: it9 asm commit is t3/d9 **d1a4908f** (df42d35a is a stale partial cherry-pick: never use). Rebuild checks from clean checkouts (`l10/rb`): f4bf56a1 -> bac6ab7b, d1a4908f -> a61af7e2, 9045f7f8 -> 71b9b266 (sparse 73ddc63f). Recheck before every freeze/check_trust.
- **Dense it10 FROZEN = F** (main confirmed): t3/dc 9045f7f8, ELF 71b9b266 (it9 + nv port + t3_cheapautom + popcnt t3_permset), vs a61af7e2 1.0412 / 1.0794 (r6), outcheck 149, decoder 0, layout `l10/dc/layout.txt` (25 call rel32s + slot 0x4100a8). Proofs start after it8 lands (nv/cheapautom re-address ~300-500, permset new ~500-700). DC now on t3_targetcell vs F (possible it11).
- Running: P8 (it8 proof, wt-d8), P9a (it9 base f97a3544 + Init/TrivCell/NcLoop, wt-d9), P9b (it9 NcCount*, wt-d9b from f97a3544, Lean l10/d9b-lean), DC, UR (parametric-unroll design for sparse n16, wt-ur from t3/xa b3a0a848; estimate to main before full proof).
- Sparse: XA final: n16 1.0345-1.0367 / 1.0206-1.0233 (4 runs) but ~12k proof lines; parked pending UR. XB rejected (1.014 / 1.006). XC rejected (G 1.017 / 1.023; targetcell sparse-mode idea, geomean bound ~1.028, unbuilt).
- **Dense it11 APPROVED = TC2b** (DC): t3/dc f22d070c, ELF e34b4a48 (rebuild checked), vs it10 F 1.0386 / 1.0229 and 1.0392 / 1.0235 (r6); outcheck 149, decoder 0; contract unchanged (workset Owned scratch). New t3_tcR 0x40a980, 15-byte jmp patch at 0x40a298. Proof agent P11 (wt-p11, t3/p11, Lean l10/p11-lean), ~1.1-1.3k new lines. Main: re-gate vs it10 at integration on an idle host; misses -> doesn't ship.
- **Sparse it8 APPROVED = n16** (parametric unroll): frozen b3a0a848, ELF 7c23b3b8 (rebuild checked), freeze re-gate 1.0351 / 1.0201 (r6, load 175; `l10/s8/counts-n16-r6.json`). Main's conditions: #print axioms on Unroll lemmas; re-gate again at integration (>= 6 rounds); dispatch + kernel findIdx timing before full proof; TSA/TSB -> TSQ c restatement is lead's call (approved). Agent S8A (wt-s8 = b3a0a848 + t3/ur, Lean l10/s8-lean): phase 1 de-risk, then ntc4 body. Still to staff: TPMC scan x16 (~1.0k), unhit-prefix partition (~0.5k), sortints popcnt readout (~0.8k), glue.
- it10 proofs: P10a (t3/p10a: L0 07194090, nv/cheapautom leaves, all call-site switches incl. permset's two calls in Updatecan/Testcanlab, parametrised by a permset hypothesis = dense_permset_spec's statement at 0x40a900), P10b (t3/p10b: leaf Fn/T3Permset, theorem Track3.Permset.dense_t3_permset_spec; L0 2f2eb8d6).
- it9: P9a done (t3/d9 eeb828e2); P9b (t3/d9b; NcCountW.lean dd97f203; kNCounted2 = 410; NcCount.lean one-line edit) then merges t3/d9 and builds through Contract.
- Integration order: d8 (P8) -> check_trust_d8 -> merge opt/track3; then d9 on top (re-point isautom/targetcell/refa +0xc0); then d10 (P10a+P10b; NautyState conflict near targetcellA); then d11. Each: rebuild-check sha, receipt, TRUST row (CPU: POPCNT for it8+), layout file, check_trust, report to main.
- Status 2026-12-15 ~05h: it8 P8: Fn/T3Isautom.Contract builds (t3/d8; L0 d6b438e7; Order.lean run_order_indep / reads_in_bounds), Final.Dense building. it9 refine proof complete through Contract (t3/d9b a54ce14c). it10: P10b permset leaf done (t3/p10b 06191217, dense_t3_permset_spec at 0x40a900), P10a (t3/p10a a8e557e8) leaves + all switches, merged p10b, building call sites. it11: P11 stopped (t3/p11 48afd821, Contract modulo hT : TcROk, HANDOFF l10/p11/HANDOFF.txt); P11b continues there. Sparse it8: UR de-risk done (t3/ur c64fcc62: dispatch, kernel times 1-10 s, axioms OK); S8A (t3/s8 16619383, Lib/Unroll.lean, ntc4 body), S8C (t3/s8c ef68ef72: L0, tpProg 486, siProg, post-scan renumbering, partition), S8B (t3/s8b = ef68ef72 + t3/s8: TSQ c scan x16).
- (superseded) Dense it10 (queued): DB's nv_read/nv_write port (t3/db 5fab7453) + t3_cheapautom port + popcnt permset (3fd66e23); vs IApc nv alone 1.0115 / 1.0286, ALL vs nv 1.026 / 1.048. Must be re-measured on top of it9.
- Sparse: XA n16 (t3/xa b3a0a848: ntcount x16, scan x16, unhit-prefix partition, sortints popcnt) 1.0345 / 1.0206 r6, asked for piece split / smaller unrolls. XC G (main loop fast-forwards) 1.019 / 1.022: rejected (changes main's loop state). XB pending.

## 000000. Ninth lead (2026-12-15): sparse it7 (TPMC) proved

- Lead id ab65c88a751347305, scratch `~/track3-scratch/l9` (brief `l9/s7-brief.txt`). Integration on t3/s7 (`~/track3-scratch/wt-s7`): merges of t3/tb + t3/tb2, TS asm (a4917b3a), L0 for ELF **73ddc63f** (51976dd9), refineSgProg traps at 344, 353..417 (step 8), 442; sparseSparsenauty 13879 -> 13876 (piece 060 lost the unused labels L40b5e3/L40b5e6/L40b63c: chunk060 indices after them are 3 below refineSgProg's, e.g. L40bc72/L40bc33 at 1177/1162). Merged into opt/track3 as 0d42a955 (coordinator: in future merge only after check_trust passes).
- Proof: S7S `Dense/LayoutShadow2.lean` (eventually_window_shadow: shadow over several consecutive pieces), `T3Triv/{WLabels,WSegs,Shadow,Whole0}.lean`; S7T `T3Triv/{GlueGcc,Glue,GlueW,Body,Top}.lean` (`seg_trivial_tp : SegTrivialTP SortintsSpec tpA`, `tpA_22`); S7P pick runs stop at the traps (`RefineSg/PickWS.lean` PkStop), whole-program chain `RefineSg/PickW.lean` (`segPickTP`), `IfaceAt.lean` (SegPickAt/SegTrivialAt), MainLoop/MainTop over e, `RefineSg/Top.lean` (`sparse_refine_sg_spec_of`); RefineSg.lean applies it. TrivA/NtReset import PickC (no cycle T3Triv -> TrivZ -> Pick). Final/Track3/Decode/gen_*/check_trust unchanged.
- Checks: outcheck 149/149, decoder 0 (14460 instructions), counts vs e9c5befa cycles 1.032 / 1.020 (rerun 1.032 / 1.022), instructions 1.072 / 1.051 (`l9/s7/counts-{1,2}.json`). receipt 73ddc63f, TRUST row 7, layout-sparse-iter7.txt.
- **check_trust_s7 PASSED** at 0d42a955 (`~/track3-scratch/logs/check_trust_s7.log`): Track3.sparse_elf_correct axioms line 233203 (standard three), "trust check passed: 71208 constants" 233221, shas 233222-233224 (all 73ddc63f), EXIT 0 233226, no sorryAx. Frame `.lake/verified-opt/track3/frames/73ddc63f/sparse`. Reported to main.

### State after s7 (ninth lead's handoff)
- Sparse it7 is proved and on opt/track3 (merge 0d42a955 plus the handoff merge 2c6bddd8). No agents running. Agents used (all finished): S7S acf4b30ae0afe370c (shadow/labels/WSegs, then the profile: `l9/s7s/PROFILE.txt`, `perf-s7.data`, done), S7P a16b6ce5fdf9ba100 (pick), S7T a0472c5dc9598012a (SegTrivialTP), CS a018a8120eaeb447d (CELLSTART init, rejected).
- Worktrees: wt-s7 (t3/s7, merged), wt-cs (t3/cs, measurement only, rejected). Lean projects `l9/s7-lean` (fully built at t3/s7 d404011c; copy it for the next iteration), `l9/s7{s,p,t}-lean`.
- Open items: TrivZ's k775/k781 are duplicated in `T3Triv/GlueGcc.lean` (segTrivial_of could be rewritten from triv781/triv775; cosmetic). gcc's trivial-pass proofs (Triv*.lean) and pk_748/pk_hit stay: GlueGcc/T3Triv use them. Next candidates per the profile: NT count's first position (7.2%), NT divide (6.7%), isautom/cheapautom (4.7%), calloc (2%); none measured yet.

- Profile of 73ddc63f (`l9/s7s/PROFILE.txt`): refine_sg 23.2 (NT count gcc part 7.2, NT divide 6.7, CELLSTART init 6.6, pick 1.4), t3s_tp950 19.3, t3s_ntcount 11.6, t3s_targetcell 10.1, t3s_nv_read 8.0, t3s_sortints 3.9, isautom_sg 3.8, t3s_nv_write 3.7, calloc 2.1. CELLSTART init REJECTED by CS (`l9/cs/REPORT.txt`, t3/cs): no rel32 enters it (only via refine slot wrapper, as dense t3_refa); best stand-in 1.005 / 1.009 (load/store bound). Next candidates: NT count's first position (7.2%, would need an earlier F entry), NT divide via `jmp .L921` (6.7%, large proof), isautom/cheapautom (4.7%), calloc (2%).
- Lesson: zsh does not word-split `$T`; pass lake targets literally. Agents editing in the shared worktree while a base build runs can break it (PickWS race): build the base first, edit after.

## 00000. Next lead: start here (written by the eighth lead at handoff)

- **Proved:** sparse it5 (ddb03f2d, check_trust_s5 passed, accepted by the coordinator). **Sparse it6** (NT count slice, route M) merged at opt/track3 8716b492, ELF e9c5befa; **check_trust_s6 PASSED** (`~/track3-scratch/logs/check_trust_s6.log`): Track3.sparse_elf_correct axioms line 225649, "trust check passed: 69798 constants" 225667, shas 225668-225670 (all e9c5befa), EXIT 0 225672, no sorryAx. Reported to main. Frame `.lake/verified-opt/track3/frames/e9c5befa/sparse`. Counts vs ddb03f2d: 1.039 / 1.027 (`l8/n6/counts-e9c5.json`). TRUST row 6, receipt, layout-sparse-iter6.txt are in.
- **Route M tooling (now on opt/track3):** gen_dense emits merged decode regions + per-symbol proof pieces; `Dense/LayoutShadow.lean` (trap, shadowWalk, labelsAgree, eventually_chunk_shadow, chunk_jcc_detour, chunk_jmp_back); refine_sg's proof runs on its old literal `refineSgProg` with `trap 6` at every retargeted jcc (`RefineSg/Addr.lean` sg_walk/sg_labels/sg_shadow). For the next slice: add a trap at each new retargeted jcc index in Prog.lean, re-run sg_walk/sg_labels (decide +kernel), cut the segments that step it, and detour with chunk_jcc_detour (pattern: `RefineSg/NtCntW.lean`, `T3NtCount/Whole.lean`, `Labels.lean`).
- **Pitfall:** never put `.p2align` between a routine and the next pad symbol (it pads the previous proof piece); use `.nops` inside the pad. outcheck needs `--inputs /local/home/kmorrsn/nauty-verified.worktrees/opt-bench/.lake/verified-opt/inputs` outside the main worktree. kstep on imul with a large literal immediate: parametrise the immediate (WR5).
- **Iteration 7 = TS TPMC (whole trivial pass in F, 11 jcc retargets)**, measured on e9c5befa 1.034 / 1.023 (rerun 1.036 / 1.026), asm t3/ts3 a1894d04 (ELF 73ddc63f; built from a20b4663, i.e. it6 asm; rebase onto opt/track3 8716b492 is a clean asm-only cherry-pick of t3s.s/nausparse.s). Body proof in progress against frozen `Sp/Fn/T3Triv/{Prog,Segs}.lean` (TB, fb6fcf39; tpProg = pieces 082-084, traps at 26/31 (the overflow jg's), 213 (PassEnd jmp), 216 (BotIn jmp)):
  - half A DONE: t3/tb head 61680053 (`~/track3-scratch/wt-tb`, Lean `l8/tb-lean`): Stamp, Head/Head2, Ret, Sort3, Loop, Pick, Layout (tpLayout 0x40de80, 926 bytes, tp_addr*, tp_call94), Tail; all Segs half-A statements proved as frozen.
  - half B: t3/tb2 head a047a3f2 (`~/track3-scratch/wt-tb2`, Lean `l8/tb2-lean`, files `T3Triv/B*.lean`, 1166 lines): seg_cell_setup, seg_partition, seg_cell_next, seg_cells_of : SegSplit -> SegCells; `bp_part_ne` (MkRelNT model lemma). **SegSplit and seg_cells PROVED** by TB4 (t3/tb2 a047a3f2..faaff1f4, files BSplA-G, BSpl; `#print axioms seg_cells` standard, `l8/tb4/axioms-build.log`). Pitfall: gcc's `pk_bit_addr` carries a `[WellFormedLayout refineSgProg]` section instance; TB4 copied it as `bq_bit_addr`.
  - **So every Segs.lean segment of the TPMC body is proved (halves A on t3/tb 61680053, B on t3/tb2 faaff1f4).** Next: compose SegTrivialTP (pick -> stamps -> head -> loop -> tail -> sort -> cells) with the own layout, then the integration described below.
  - Remaining after both: composition of SegTrivialTP, then integration on a new branch from opt/track3 (merge t3/tb + t3/tb2 + TS asm; regenerate L0 with gen_dense; add traps at the 11 jcc indices in refine_sg's Prog.lean (9 `jge .L887`, `jle .L963`, `jle .L950`: they live in track 4's SegPick, Pick*.lean), shadow facts, glue via chunk_jcc_detour into tp963/tp887/tp950, chunk_jmp_back for 213/216, and for the overflow jg traps step them in the whole program into gcc's memset blocks (k775/k781 of segTrivial_of become standalone lemmas). Estimate glue 300-400 lines. Then receipt/TRUST row 7/layout-sparse-iter7.txt, counts vs e9c5befa, check_trust_s7.
- Other measured candidates: OW C (batched canong.e row loop, +0.8-1%, needs a non-returning contract; not pursued); NT A4 (+0.6% total over A2; not pursued).
- Worktrees made by the eighth lead (all local, never pushed): wt-{nt,ts,ow,nt2,ts2,ts3,s5,g,g2,la,rm,ns,n6,tb,tb2}; merged: s5, n6 (which contains g, la, ns). Lean projects under `~/track3-scratch/l8/*-lean`.

## 0000. Eighth lead (2026-12-14)

- Coordinator ruling on 2b: approved in principle, measure first; route M if a stand-in clears 1.02 (route D only with explicit approval). Lead id a5de85c2ff2256989; scratch `~/track3-scratch/l8` (common brief `l8/common-brief.txt`).
- Measurement agents (worktrees `~/track3-scratch/wt-{nt,ts,ow}`, branches t3/{nt,ts,ow} from 674cbd2e, reports `l8/<name>/REPORT.txt`): NT = nontrivial count + HITS-zero slice via jcc retargets (variant A back-edge `jg .L919`, variant B loop-head entry, as the coordinator asked); TS = trivial scan + split under 2b (and SQ's S1 split-only ported); OW = nv_write outlen register chain. Gate: counts vs 3a6f8182 >= 1.02 total or geomean.
- **Results vs 3a6f8182** (counts, cycles total / geomean): OW A2 (t3/ow 184a023a, ELF ddb03f2d, same NvWrite contract, 0 bytes outside F) 1.036 / 1.057; OW C (batched row loop, new contract) 1.045 / 1.067; NT A2 (t3/nt d21222b4, ELF a6b05f3f, one jcc `jg .L919` 0x40b255) 1.037 / 1.024, A4 1.042 / 1.021; TS TPMC (t3/ts b41dead1, ELF 33473eda, 11 jccs) 1.034 / 1.024. Loop-head entry for NT impossible by jcc retarget. Reports `l8/{ow,nt,ts}/REPORT.txt`.
- Coordinator: order OW A2 (sparse it5), then route M (scoping agent RM, `l8/rm/REPORT.md`), NT A2, TS TPMC; re-measure NT/TS on top of each new base; moving t3s_targetcell within F is allowed.
- **Sparse iteration 5 in progress**: worktree `~/track3-scratch/wt-s5` (t3/s5: 245e26df asm, b8717cbc L0), ELF `l8/s5/b1/sparse` ddb03f2d, Lean project `l8/s5-lean` (base build log `l8/s5/base-build.log`); agent WR5 re-proves `Sp/Fn/T3NvWrite/` (copy `l8/wr5-lean`). NT/TS re-measuring on t3/nt2, t3/ts2.
- Re-measured on ddb03f2d: NT A2 (t3/nt2 e6f7e243, ELF 6d8178f5) 1.038 / 1.023; NT A4 (55bdd680, f6c2d13d) 1.045 / 1.025 (rerun 1.046 / 1.025); TS TPMC (t3/ts2 b95486f3, e9da081c) 1.031 / 1.023 (rerun 1.032 / 1.022). Reports `l8/{nt,ts}/REPORT2.txt`.
- **RM route-M design** (prototype t3/rm ef92e579, worktree `~/track3-scratch/wt-rm`, `P/Track4/Dense/LayoutOpen.lean` 109 lines: Eventually.sim, `Embeds`, `embeds_chunk`, `eventually_chunk_own`; tool `T/tools/cmp_pieces.py`; gen outputs `l8/rm/gen-{nt,ts}`). No TRUST/Decode/check_trust/Final change.
  - 3a: gen_dense keeps decode regions coarse (merged) but emits proof pieces per symbol (old numbering; new slice = 080, t3s_free 081); open pieces (refine_sg, cleanup_sg, the slice) get no _closed; `sparse_eventually` takes `Closed sparseProgs[i]` (eventually_chunk_own). Identical output when nothing merges. Leaves re-elaborate unchanged.
  - 3b: relaxed lemma by trap + shadow: refine_sg keeps its OLD literal with `.word 6 (.int64 0)` (a trap, never steppable) at each retargeted jcc; `eventually_chunk_shadow` (shadowWalk + labelsAgree, 250-350 lines) transfers runs; `sparse_step_jcc/jmp` step the jcc/exit in the whole program (~100 + ~30 per edge).
  - 4: keep F in order (slices before t3s_free); only refine_sg re-points, plus `sparseSparsenauty` index 13878 (SparsenautyDefs:107, emit from chunk069_off).
  - Work: G generator, A LayoutOpen lemmas (parallel), R refine_sg re-point after G (Prog trap literal, Addr sgA own layout, Base.xfer via sparse_shadow), then NT slice agents (cut NtCntF/NtCntL at index 509; exit L40b25b = sgA 510). Risks to measure: kernel time of the 13.3 KB region decode and of labelsAgree on refine_sg.
- **Sparse iteration 5 PROVED**: opt/track3 1765e31b (merge of t3/s5: WR5 c4a2c023 `Sp/Fn/T3NvWrite/` 869 lines, receipt/TRUST row 5/layout-sparse-iter5.txt 3592daf8). check_trust_s5 (`~/track3-scratch/logs/check_trust_s5.log`): Track3.sparse_elf_correct axioms line 223731, "trust check passed: 69226 constants" 223749, shas 223750-223752 (all ddb03f2d), EXIT 0 223754, no sorryAx. Counts vs 3a6f8182 (OW, same sha): 1.036 / 1.057, rerun 1.037 / 1.052. Frame `.lake/verified-opt/track3/frames/ddb03f2d/sparse`.
- Coordinator: route M approved as designed; NT A2 (not A4); L0 shape change OK if Final/Statement, Decode.lean, check_trust unchanged; each report must confirm check_trust's sha lines match and list generated files whose shape changed.
- Agents running (design brief for them `l8/rm-design.txt`): WR5 (it5 leaf, wt-s5, `l8/wr5-lean`); G (3a generator, t3/g + t3/g2 for the NT L0, wt-g, `l8/g-lean`); LA (3b shadow/step lemmas, t3/la, wt-la, `l8/la-lean`); NS (NT A2 slice body proof `Sp/Fn/T3NtCount/`, t3/ns, wt-ns, `l8/ns-lean` = built 3a6f8182 project). Still to do after G: agent R (refine_sg re-point) and the glue.
- **Iteration 6 (NT) on t3/n6** (worktree `~/track3-scratch/wt-n6`, Lean `l8/n6-lean`, agents copy it): merges of t3/g, t3/la, t3/ns; asm 68b77806 + pad fix a20b4663 (no `.p2align` before a pad symbol: it pads the previous piece); L0 for ELF e9c5befa (`l8/n6/b2/sparse`; outcheck 149/149, decoder 0, counts vs ddb03f2d 1.039 / 1.027 `l8/n6/counts-e9c5.json`). R2: `T3NtCount/Labels.lean` f3efb109, `Whole.lean` nt_whole c0027de3. R1: refine_sg re-point bc1c8566 (13 files, +260/-160; RefineSg builds); Track3.Sparse build pending. G done (users build of Final.Sparse with the new Transfer OK).
- **Iteration 7 (TS TPMC) prepared**: t3/ts3 a1894d04 (ELF 73ddc63f, counts vs e9c5befa 1.034 / 1.023, rerun 1.036 / 1.026; tp963 0x40de80, tp887 0x40de83, tp950 0x40deda; `l8/ts3/REPORT.txt`). TB (t3/tb, wt-tb, `l8/tb-lean`): plan + frozen `T3Triv/{Prog,Segs}.lean` fb6fcf39, proving half A; TB2 (t3/tb2, wt-tb2, `l8/tb2-lean`) half B (`T3Triv/B*.lean`). Glue later (overflow hand-off: k775/k781 of segTrivial_of become standalone lemmas).
- TB stopped at context limit (handoff `l8/tb/HANDOFF.txt`; t3/tb a6bfe06b: Stamp.lean seg_stamp1/2, Head/Head2 seg_scan_head). TB3 continues half A in wt-tb (ScanLoop, ScanTail, SortRet, Sort3, Pick963/887, Layout). it6 receipt/TRUST row 6/layout-sparse-iter6.txt committed on t3/n6 1c538470 (also restores the it2-4 notes lost from layout-sparse-iter5.txt). R1 building Track3.Sparse (`l8/r1/b5.log`).
- **NS done**: t3/ns ac6b625a, `Sp/Fn/T3NtCount/` 2181 lines (Prog `ntProg` = 70 directives, trap at 45 for the exit jmp; `nt_body` [WellFormedLayout ntProg], OH(q) at addrOf 0 -> addrOf 45 with OX; `nt_body_own` under ntLayout 0x40dd80 -> 0x40de03; standard axioms). Glue needed: ot_step's taken branch via jg 509 into 0x40dd80 in OH(q+1) (oh_loop's kT first branch; hcell/hce from split_cell, CInv from cinv_next), lift nt_body_own by the shadow lemma, step jmp 0x40de03 -> 0x40b25b (refine_sg 510) with OX.
- **LA done**: t3/la 29efde69, `P/Track4/Dense/LayoutShadow.lean` (560) + `LayoutShadowTest.lean` (159), standard axioms. Main: `eventually_chunk_shadow cs l i h a qd pd (hp : chunk i placed = placedExe a pd) hqok hqsz hqnd (hw : shadowWalk qd pd) (hl : labelsAgree qd pd) (hev : Eventually (step1 (placedExe a qd)) post init)`; `chunk_jcc_detour`, `chunk_jmp_back`, `chunk_label_addrOf`, `sizedWF`/`sizedWF_apply`, `exe_eq_placed`. Kernel: shadowWalk 10.8 s, labelsAgree 11.8 s on refine_sg. Notes: Executable.labels is WF recursion (not decidable; use labelOffs/labelAddr/label?_placed); Directive.interp_mono is private (use Directives.interp_mono). In G's gen-nt2, the jg is index 508 and L40b25b is 509 in the new chunk060.

## 000. Seventh lead (2026-12-14)

- **No sub-agents running at handoff.** Sparse iterations 3 and 4 proved (below). Worktrees wt-io (t3/io, merged), wt-io1 (t3/io1, merged), wt-ch (t3/ch, merged), wt-ca (t3/ca, merged); Lean projects io-base, rd-lean, wr-lean, cl-lean, ch-lean (ch-lean is the newest built copy, srcDir wt-ch).
- Started from 3fd6eaad. Coordinator: work sparse first, from a fresh profile of s2 (350e707b); scratch `~/track3-scratch/l7`.
- Fresh s2 profile (`l7/perf-s2.data`): refine_sg 50.9, nv_read 8.4, t3s_targetcell 7.7, nv_write 6.9, isautom_sg 4.5, cheapautom_sg 3.6, t3s_sortints 3.4, sortindirect 2.2.
- Plan (approved, measure first, gate counts >= 1.02 vs 350e707b): branch-free `t3s_nv_read` (8-byte load, SWAR or unrolled cmov) and `t3s_nv_write` (multiply-shift digits, one 8-byte store) on SN's t3/sn plumbing (23 call rel32s). Coordinator: loads/stores in-buffer by construction for every contract state; no bv_decide/native_decide; fallback jmps are new code in F. Prototype agent IO1 (branch t3/io1, `~/track3-scratch/io1`, worktree wt-io1).
- **IO1 gate passed**: U = unrolled branchy t3s_nv_read (one ws byte + 1..6 digits in an 8-byte window; branch-free versions were slower: inpos memory chain) + SN's SWAR t3s_nv_write; ELF 699e780f, cycles 1.038 / 1.035, instructions 1.099 / 1.124 vs 350e707b (`io1/counts-U*.json`, `io1/REPORT.txt`). Read-only 1.017/1.019, write-only 1.013/1.004.
- Proof in progress on **t3/io** (worktree `~/track3-scratch/wt-io` = opt/track3 + merge of t3/io1; ported ELF identical 699e780f, dense a105feec; L0 regenerated ca6aadf4). Base Lean project `~/track3-scratch/io-base` (srcDir wt-io; build log `l7/base-build1.log`); agents copy it. Agents: RD (`Sp/Fn/T3NvRead/`, `t3s_nv_read_spec` at `Int64.ofInt 0x40dac0`), WR (`Sp/Fn/T3NvWrite/`, at 0x40dc00), CL (callers Harness/Main*, EmitGenerator; temporary sorry stub `Sp/Fn/T3NvStub.lean` never committed; layout-sparse-iter3.txt). Common brief `l7/common-brief.txt`.
- **Iteration 3 proved in Lean and merged** (opt/track3 646b5169, merge of t3/io): RD 874 lines (`Sp/Fn/T3NvRead/`), WR 1065 lines (`Sp/Fn/T3NvWrite/`), CL call sites (Harness/Main{Addr,A,B,E,H,Q,S,T,U,V,W}, EmitGenerator), `layout-sparse-iter3.txt`, receipt 699e780f, TRUST row 3. CL's scratch build of Track4.Track3.Sparse: standard axioms. outcheck 149/149. **check_trust_s3 PASSED** at 646b5169 (`~/track3-scratch/logs/check_trust_s3.log`): Track3.sparse_elf_correct axioms line 223516, "trust check passed: 69032 constants" 223534, shas 223535-223537 (all 699e780f), EXIT 0 223540, no sorryAx. Final/Track3/Statement/check_trust unchanged vs 0cdadc94. Final counts vs 350e707b (`l7/c3/counts-final.json`, under check_trust load): cycles 1.036 / 1.034, instructions 1.099 / 1.124. Reported to main. Frame copy `.lake/verified-opt/track3/frames/699e780f/sparse`.
- Profile of 699e780f (`l7/perf-s3.data`): refine_sg 51.5, t3s_targetcell 8.9, t3s_nv_read 7.3, t3s_nv_write 6.9, cheapautom_sg 4.0, t3s_sortints 3.4, isautom_sg 3.3, calloc 2.3. Next: measurement agent CA (t3/ca, `~/track3-scratch/ca`): cheapautom early exit (slot), calloc zero fill, isautom_sg.
- **CA result**: t3s_cheapautom (early FALSE exit; 93.8% of 112.8k calls are FALSE, scan 182M -> 41M elements) at 0x40dd00 via the cheapautom slot 0x4140c8 (data edit only), ELF 3a6f8182, cycles 1.046 / 1.037 vs 699e780f (`ca/REPORT.txt`). calloc (16-byte movups, first-touch bound) and isautom_sg (random mark/check) have no cheap win. Approved by the coordinator (layout file must list the slot: done, `layout-sparse-iter4.txt`).
- **Iteration 4 proof in progress** on t3/ch (worktree `~/track3-scratch/wt-ch`, L0 f7dfb836); agent CH does leaf `Sp/Fn/T3Cheapautom/` + switch (cheapautomSgA/cheapautomA -> 0x40dd00, SparseDispatch), Lean project `~/track3-scratch/ch-lean`.
- **Iteration 4 merged** (opt/track3 1d95ff52): CH leaf 822 lines (`Sp/Fn/T3Cheapautom/`), switch (Lib/SparseDispatch cheapautomSgA 0x40dd00 + oldCheapautomSgA, Sp/Lib/NautyState cheapautomA, CheapautomSg at old address, SparseDispatch uses t3s_cheapautom_spec), receipt 3a6f8182, TRUST row 4. outcheck 149/149. Counts vs 699e780f (`l7/c4/counts-final.json`): cycles 1.044 / 1.034, instructions 1.043 / 1.030. **check_trust_s4 PASSED** at 1d95ff52 (`~/track3-scratch/logs/check_trust_s4.log`): axioms line 223811, "trust check passed: 69297 constants" 223829, shas 223830-223832 (all 3a6f8182), EXIT 0 223835, no sorryAx; Final/Track3/check_trust unchanged vs 0cdadc94. Frame copy `.lake/verified-opt/track3/frames/3a6f8182/sparse`. Reported to main.
- Seventh-lead process notes: the measure-first loop worked well (one prototype agent, then leaf agents in parallel with a call-site agent; a scratch-only sorry stub let the call-site agent compile before the leaves landed, deleted before commit). Lean projects: copy an already-built project (`cp -a --reflink=always ~/track3-scratch/cl-lean NEW`, then sed its two srcDir lines to the new worktree) instead of the template: saves about an hour. `build.sh OUTDIR` writes an empty layout file unless `.lake/verified-opt/track4/sparse` exists in that worktree; run `tools/layout_check.py` against opt-track3's track-4 ELF by hand.
- **Coordinator question: what would amendment 2b (in-place jcc rel32 retargets into F) cost?** These are the seventh lead's findings, from reading only; nothing was measured.
  - **(a) Tooling.** The chunk merging is not just a gen_chunks convention.
    - The trusted decoder itself requires every jcc target to be an instruction start inside the decoded region. See `Decode.lean` §Branches (lines 84-85 and the region check around line 816).
    - The reason is that Kraken's `jcc` takes only a label, so each region must be a closed program. That is `Dense/Layout.lean`'s `Closed`, and `eventually_chunk` needs every chunk closed.
    - gen_chunks merges chunks to keep that property. With a jcc from refine_sg (chunk 060, 0x40aa40) into F, everything from refine_sg up to the target becomes one region: sortlists_sg..sparsenauty and every F routine before the target.
    - There are two routes, and both need the same new lemma. That lemma is a relaxed `eventually_chunk`: a run inside a chunk that is closed except for listed jccs transfers to the whole program, provided it stops before such a jcc. The whole program is still closed. The jcc itself is then stepped once in `sparseProg`.
    - **Route M (merge), no trusted change.**
      - gen_dense emits the merged region as `catAll` of the old per-function pieces, and each existing proof lifts through a two-level transfer.
      - Cost: the relaxed lemma plus the two-level transfer, about 300-600 lines next to the 257-line `Layout.lean`; generator changes; mechanical re-pointing of the proved functions in the merged range (sortlists_sg, sparsenauty and the F routines t3s_targetcell, t3s_sortints, t3s_nv_*, t3s_cheapautom).
      - Placing the new slice first in F (moving t3s_targetcell, which is only layout constants) keeps F's existing routines out of the merge. Then only chunks 061-069 merge.
    - **Route D (decoder), simpler tooling but a TRUST change.**
      - Decode.lean would accept a jcc whose target lies outside the region, still as `.jcc cc (addrLabel t)`. The whole image's closedness is then checked once, by `closedCheck`, on `catAll`.
      - gen_chunks would stop merging on such jccs.
      - Cost: about 50 lines in the decoder plus a decodercheck update, the relaxed lemma, and a TRUST.md paragraph. Chunks stay as they are.
  - **(b) What 2b unlocks** (shares of whole-program cycles in 350e707b). The hot loops are entered only by jcc (SQ, `rel32.txt`).
    - CELLSTART init, 5.0%. SR found it already a tight scatter, so at most about 1.01.
    - Nontrivial count plus HITS zeroing, 18.9%. This is the largest phase and has no stand-in yet.
      - In SR's native harness, track 2's register-allocated refine_sg asm retires 1.24x fewer instructions but is only 1.02-1.10 (about 1.05) faster in cycles in the slot.
      - SR's "clear HITS during the divide" idea is about 2%.
      - My guess for a count-loop slice is 1.02-1.03 whole program. That needs a stand-in before anything else.
    - Trivial scan, 8.4%, plus trivial split, 8.7%.
      - The split alone is already reachable without 2b, through the existing `jmp .L899` rel32 at 0x40bbe5. SQ's stand-in S1 (t3/sq cf1b5151) measured cycles 1.020 / 1.013 (`sq/counts1.json`) and 1.012 / 1.009 for the final build (`sq/counts2.json`) vs 350e707b.
      - 2b would let the scan join the split in one F routine. Estimated 1.02-1.03 together; unmeasured.
    - Everything SR measured suggests gcc's refine_sg is load-bound at IPC 3.2. Slices give about 1.01-1.03 each, not the 1.1x of the dense refine work.
  - **(c) Proof size for the best slice** (nontrivial count plus HITS, assuming a stand-in confirms at least 1.02).
    - The slice proof is against the existing segment statements of track 4's proof. The gcc version of those segments (`Sp/Fn/RefineSg/NtCnt*`, `NtCount`, `NtHit*`) is 2.5k lines, so a replacement is about 2-3k.
    - Add splice glue at the jcc and the jmp back, a few hundred lines, and the one-time infrastructure of (a), 0.5-1k lines.
    - Total about 3.5-4.5k lines, 2-4 days with 3 agents, comparable to sparse iterations 3 and 4 together. Every further slice then costs only its own segment proof.
  - **Suggested order if 2b is approved:** first a measurement-only stand-in of the count slice (merge allowed, since it is not proved). Choose between routes M and D only if it clears 1.02.
- Remaining sparse ideas after iteration 4 (none measured): refine_sg is 53% but blocked (jcc rule; C2 is track-4 size); nv_write's outlen round trip through memory (as nv_read's inpos was); isautom_sg and calloc have no cheap win (CA).

## 00. Sixth lead (2026-12-14): dense iteration 7 PROVED; sparse refine_sg shelved

- **Dense iteration 7 (TL)** approved by the coordinator: track 2's count-loop shape in t3_refine
  (cmov bmin/bmax, separate pair/window loops, bucket zeroed and tallied only for cells that
  split; the unsplit path stores bucket[bmin] = cell size so the result is exactly
  `Model.members`'s and no model or statement changes). Design `lead/iter7-design.md`; asm
  frozen on `t3/dn` bf427b5b, ELF a105feec (`~/track3-scratch/dn/build5/dense`): outcheck
  149/149, decoder 0, randtest 3x120 identical, counts vs ef354d36 cycles 1.047 / 1.050,
  instructions 1.027 / 1.026 (`dn/counts5.json`). Later routines move +0x40 (targetcell 0x40a080,
  isautom 0x40a380, refa 0x40a440). Agents: D1 (L0, Progs, remap, move), D2 (`seg_ncCount` re-proved, `Fn/T3Refine/NcCountT{1,2,3}.lean`, NcCount/NcCountBlocks rewritten); NcCountWin/NcCountSplit deleted.
  - **check_trust7 passed** at 43f0ec5b (`~/track3-scratch/logs/check_trust7.log`): dense_elf_correct axioms 125966-125967, "trust check passed: 39183 constants" 125975, shas 125976-125978, EXIT 0 125981. Final counts vs ef354d36 (`dn/counts-final.json`): cycles 1.047 / 1.049, instructions 1.027 / 1.026. Frame `.lake/verified-opt/track3/frames/a105feec`. Statement/Final diff vs 5b0a8f6b empty.
  - Kraken pitfalls (D2): kstep's simp turns `Nat.cast` into `NatCast.natCast` in hypotheses (omega then fails; derive bounds before kstep); an inline `refine at_eq (fr_load ...) ?_` as a first step timed out in whnf (bind with `have` first).
  - No agents running. Remaining dense candidates are small (targetcell `.Ltc_P`, trivial pass ~34% of t3_refine but lab order is observable).
- **Sparse refine_sg shelved** (coordinator). SQ's findings (`t3/sq` cf1b5151, `~/track3-scratch/sq`):
  - a jcc cannot be retargeted into F: `gen_chunks.py` merges every chunk a jcc crosses (tried:
    refine_sg's chunk swallowed all of F); amendment 2a names only call/jmp and is **not** to be
    widened to jcc (bring any such case to the coordinator). The hot loops (CELLSTART init 5.0%,
    nontrivial count + HITS zero 18.9%, trivial scan 8.4%) are entered only by jcc (or a jmp on the
    mark-overflow path); `rel32.txt` lists all 107 rel32s of refine_sg.
  - usable hot `jmp rel32`s: 0x40bbe5 (`jmp .L899`, trivial split) and 0x40bc01 (`jmp .L921`,
    nontrivial divide). S1 (trivial split in F, ELF 468bb10a) measured cycles **1.012** / 1.009
    vs 350e707b; S2 estimated 1.005-1.01. About 3k proof lines each plus new jmp-out/back glue.
  - C2 re-ranked: its 1.10 was vs gcc and included the bitmap sort (banked in sparse it2); the
    rest is about **1.04-1.05** whole program for a track-4-size proof.

## 0. SPARSE state (fifth lead, 2026-12-14; read first)

- **S0 = sparse iteration 0, proved and accepted by the coordinator.** ELF `d00cf1f9372d142445fcbd96f7259b5710913ff858d24d17fcd352b4cebb0907` (frame `.lake/verified-opt/track3/frames/d00cf1f9/sparse`), check_trust at 42459cd7: `~/track3-scratch/logs/check_trust_s0.log` (alias axioms line 218087, "trust check passed: 65675 constants" 218105, EXIT 0 218111).
  - opt/track4 f48b9d9d merged (3eb55023); conflicts only lakefile.toml (globs unioned) and check_trust.lean (auto).
  - Sparse sources: `asm/sparse_main.s`, `asm/nausparse.s` (gcc -S; reassembles to track 4's 867f7cd0 byte for byte), shared units, `asm/t3s.s` (sparse F = 0x40d730..0x410c85); `nauty.s`'s seven unreachable schreier calls use `.ifdef .Lt3_sparse` (as --defsym, no symbol emitted).
  - `build.sh` builds both ELFs (build.json: `commands`, `commands_sparse`, `elf_sha256.{dense,sparse}`; `layout-{dense,sparse}.txt`). `check_trust.sh [--sparse|--all] [ELF]`. `tools/outcheck.py --sparse`.
  - `Track3.sparse_elf_correct` in `track4/proof/Track4/Track3/Sparse.lean` (track 4's Final/Sparse.lean byte-identical); check_trust.lean sparse mode is rooted there.
  - Sparse L0: `python3 -I track4/gen/gen_dense.py ELF track4/proof/Track4/Sparse --name Sparse --decodercheck track4/decoder-check/.lake/build/bin/decodercheck` (delete stale CodeNN files). Chunks 0..69 retained, 70+ are F.
  - Template `~/track3-scratch/tmpl` now has the sparse globs and W's built oleans (old dense build in `.lake/build.old-dense`).
- **Profile of d00cf1f9:** refine_sg 43.9, targetcell_sg 24.4, sortints 9.3 (from refine_sg), nv_write 6.1, cheapautom_sg 3.9, nv_read 3.1, isautom_sg 2.9 (`~/track3-scratch/sp/perf-s0.data`; SR's finer one `~/track3-scratch/sr/perf2.data`).
- **Sparse iteration 1 = t3s_targetcell, PROVED** (42bc370b): ELF `9adfdb0e7b767123f4373802a689c03a0eacf6899d907f21a2695a31644cb54f` (frame `9adfdb0e`), `~/track3-scratch/logs/check_trust_s1.log` (alias 221267, "passed: 67510 constants" 221285, EXIT 221291); cycles 1.193 / 1.139 vs d00cf1f9. Reported to the coordinator. Design `lead/sp-iter1-design.md`; proof `Sp/Fn/T3Targetcell/*` (Spec.lean `sparse_t3s_targetcell_spec`); `targetcellSgA` = 0x40d730, `oldTargetcellSgA` = 0x409610. Corrected Seg statements: SegScanned', SegFirst', SegCmp'/SegCnext', SegC', SegBody'/SegFast'.
- **Sparse iteration 2 = C1 bitmap `t3s_sortints`, PROVED** (merge 0cdadc94; amendment 2a): ELF `350e707b834fd5317ad80a0fb6069954f04c8d4c9a373eda919dd8055f6aaa50` (frame `350e707b`), `~/track3-scratch/logs/check_trust_s2.log` (alias 222296, "passed: 68300 constants" 222314, EXIT 222320); cycles 1.088 / 1.038 vs 9adfdb0e (`~/track3-scratch/ss4/counts2.json`). `t3s_sortints` at 0x40d9c0 (after `t3s_pad0`), tail-jumps to the old sortints 0x408000 on repeats or a window over 64 words; refine_sg's two call rel32s edited (layout-sparse-iter2.txt lists old/new bytes). Proof `Sp/Fn/T3Sortints/*` (`Track3.SpSortints.t3s_sortints_spec`); call sites in `Sp/Fn/RefineSg/{Calls,Prog,TrivF,NtHitC,NtFront,NtHitB,Callees}.lean` and `RefineSg.lean`, `t3sSortintsA` in SortStmt.lean.

| sparse it | ELF sha | routine | check_trust | cycles vs previous (total / geomean) |
|---|---|---|---|---|
| 0 | d00cf1f9… | schreier/naurng freed (F 0x40d730..0x410c85) | s0, 65675 constants | track 4's code |
| 1 | 9adfdb0e… | t3s_targetcell 0x40d730 (slot) | s1, 67510 | 1.193 / 1.139 |
| 2 | 350e707b… | t3s_sortints 0x40d9c0 (rel32) | s2, 68300 | 1.088 / 1.038 |
| 3 | 699e780f… | t3s_nv_read 0x40dac0 + t3s_nv_write 0x40dc00 (23 call rel32s) | s3, 69032 | 1.036 / 1.034 (IO1: 1.038 / 1.035) |
| 4 | 3a6f8182… | t3s_cheapautom 0x40dd00 (slot 0x4140c8) | s4, 69297 | 1.044 / 1.034 (CA: 1.046 / 1.037) |

- **No sub-agents are running** at handoff. Worktrees under `~/track3-scratch/`: wt-s0 (t3/s0, merged), wt-sa (t3/sa, merged), wt-sp1 (t3/sp1, merged), wt-ss (t3/ss, merged), wt-sr (t3/sr, survey only, unmerged: keep for the note), wt-sn (t3/sn, rejected candidate, unmerged), wt-tk1 (uncommitted iteration-2 dense work, keep), wt-rp (measure-only, keep). Merged ones may be removed with `git worktree remove` (no force).
- **Next (recommended):** refine_sg, 51.5% of cycles. SR's survey (`lead/sp-refine-survey.md` on t3/sr 1d57a1cb): track 2's hand-written refine_sg is only ~1.05x gcc; the bitmap sort is now done (C1). C2 = a full hand-written refine_sg in F, estimated 1.20–1.25x in the slot (~1.10–1.12 whole program; ~1.19 if the distvals branch falls back to gcc's), with `count` free as scratch, `active` fixed by the contract, sortindirect not foldable (equal-key order is observable); the proof is track-4 size (track 4's refine_sg proof is 44k lines; track 2's comparable one 14.3k). Smaller items (CELLSTART init O(n) per call 4.8%, HITS zeroing 2.6%) are listed in SR's note. Other: cheapautom_sg + isautom_sg ~7%.
- Kraken pitfall (new): a read-modify-write to a base+index+displacement memory operand (`orq %r9,-512(%rsp,%rdx,8)`) makes the kernel hit deep recursion in kstep's term; use `leaq` into a register and `(%reg)`.
- Lead tools: `~/track3-scratch/lead/commit.sh "msg" FILES` (files relative to Sp/Fn/T3Targetcell; refuses sorry/native_decide/bv_decide); Seg brief template `~/track3-scratch/lead/segbrief-sp1.txt`. Agents must SendMessage the lead by agent id (they cannot see names); give the id in every brief.
- **Profile of 350e707b** (`~/track3-scratch/sp/perf-s2.data`, fixed period): refine_sg 51.5, nv_read 9.2, t3s_targetcell 8.6, nv_write 6.7, cheapautom_sg 4.0, isautom_sg 3.3, t3s_sortints 3.2, distvals 1.7, sortindirect 1.5, calloc 1.5, main 1.4.
- **Measured and rejected (iteration-3 candidate, SN, t3/sn b1d47e44, design `lead/sp-iter3-design.md` there):** fast-path `t3s_nv_read`/`t3s_nv_write` (tail-jump to the old routines otherwise; 23 call rel32 edits), ELF d2100100: cycles 1.019 / 1.014 vs 350e707b, all from nv_write; nv_read is mispredict-bound (one per number) and needs `inpos` in a register across calls (interface change). Below the 1.02x bar for 23 call-site edits.
- **Candidates after iteration 2:** (a) nv_read (9.2%; direct call from main, redirect by amendment 2a; the digit loop `v*10+c` with inpos in memory; existing proof Fn/NvRead / Sp harness); (b) nv_write (6.7%); (c) SR's C2 full refine_sg in F (~1.10x whole program, track-4-size proof; see `lead/sp-refine-survey.md` on t3/sr); (d) cheapautom_sg / isautom_sg (~7% together).

## 1. State (dense)

| it | ELF sha (frame `.lake/verified-opt/track3/frames/<sha8>/dense`) | routine | check_trust | cycles vs previous (total / paired geomean) |
|---|---|---|---|---|
| 1 | `dd34893a…` | t3_refine 0x4098c0 | passed, 35355 constants (`~/track3-scratch/logs/check_trust1.log`) | 1.624 / 1.530 vs it 0 |
| 2 | `c6b654f9…` | t3_targetcell 0x40a000 | passed, 37540 (`check_trust2.log`) | 1.272 / 1.123 (`~/track3-scratch/lead/counts-c6b654f9.json`) |
| 3 | `fabe1075…` | t3_isautom 0x40a300 | passed, 37977 (`check_trust3.log`) | 1.031 / 1.032 (`counts-fabe1075.json`) |
| 4 | `f4c0817b002111a808e931e002f34a7bf325b858c1c345d6084ceff3119c0f3b` | t3_refa 0x40a3c0 (refine slot; grows naugraph's blocks on the first call, then jumps to t3_refine) | passed, 38398 (`check_trust4.log`) | 1.0064 / 1.0155 (`~/track3-scratch/ra/counts-1.json`) |
| 5 | `8f340347897e2d475ea5514425d4d66208d31df003d1c18c486de579cf83e198` | t3_refine T1 (bottom-tested partition and scans); targetcell 0x40a040, isautom 0x40a340, refa 0x40a400 | passed, 38474 (`check_trust5.log`) | 1.147 / 1.129 (`~/track3-scratch/r5/counts-1.json`) |
| 6 | `ef354d36faaabc78967b85ee731303a1dc2f2975c1d4afeb551a7f31d695fb80` | t3_refine CT3 (cellend in count[c+1], start-tested split2, shl bit test) | passed, 39110 (`check_trust6.log`) | 1.133 / 1.120 (`~/track3-scratch/c3/counts-4.json`) |
| 7 | `a105feec006a362f615ce7f33c05ae81a2a5d7993942e189efb0a62e3ee72db5` | t3_refine TL (track 2's count-loop shape); targetcell 0x40a080, isautom 0x40a380, refa 0x40a440 | passed, 39183 (`check_trust7.log` 125975, EXIT 125981) | 1.047 / 1.049 (`~/track3-scratch/dn/counts-final.json`) |

- Iterations 2 and 3 were accepted by the coordinator, and iteration 2 is in the benchmark.
- Iteration 4's check_trust passed (38398 constants, standard axioms) and was reported to the coordinator, who benchmarks 3 and 4 together. **First action now:** land iteration 5 (§4).
- Every iteration so far: outcheck 149/149, decoder check 0 disagreements, random differential tests identical.

## 2. Iteration loop used here (worked well; reuse)

1. Design file with a reference C (`lead/iter2-design.md`) that the asm implements exactly and the model mirrors loop by loop.
2. In parallel:
   - asm agent (own git worktree under `~/track3-scratch/wt-*`, own branch);
   - model+tracer+pure agent (new files in W, scratch project from `lead/mkscratch.sh`);
   - plumbing agent (own worktree for shared-file edits): rule-2 step A with the old routine instantiated, guard composition, State/Segs statements.
3. Freeze the asm: merge its branch; regenerate L0 into W (`gen_dense.py` into a scratch dir, diff chunk sections, copy in); rebuild the template (`cd ~/track3-scratch/tmpl && lake build <modules>`) so new scratch projects start built.
4. Merge the plumbing; freeze `Prog/State/Segs`; then one agent per Seg group, then a composition agent (entry/exit/hfast/Contract) that delivers the switch as a diff file.
5. Apply the switch; `build.sh`; copy `build.json` to `receipt.json` and `layout.txt` to `layout-iterN.txt`; run `check_trust.sh` (about 2 h on this loaded host) with a new log name; TRUST row; report.

Tools:
- `~/track3-scratch/lead3/check_decoder_to.sh ELF DIR` is a decoder check with a private work dir.
- `~/track3-scratch/lead3/tc/tcstats.c` is a ptrace census of targetcell calls.
- `~/track3-scratch/lead3/runall.sh` runs the corpus for perf.

Placement rule: each new routine is preceded by its own `t3_padN` symbol (`.p2align 6`), so the previous routine's chunk never gains padding. F order now:
- t3_refine 0x4098c0;
- t3_pad0;
- t3_targetcell 0x40a000;
- t3_pad1;
- t3_isautom 0x40a300;
- t3_pad2;
- t3_refa 0x40a3c0..0x40a505;
- t3_free (filler to 0x40ce15).

## 3. Rule-2 shape after iteration 4

- `Lib/NautyState.lean`: `isautomA 0x40a300`, `refineA 0x40a3c0`, `targetcellA 0x40a000`.
- `Lib/Target.lean`: `targetcellContractAt entry`; `targetcellContract` is its instance at the old `denseTargetcell`.
- `Fn/Targetcell.lean`: `dense_targetcellA_spec` is the one instantiation (t3 spec with the old one as `hold`). `dense_maketargetcell_spec`, which ChooseCall uses, is built from it.
- `Lib/Dispatch.lean`: `denseDispatch` takes the isautom contract as an argument. `Fn/DenseDispatch.lean` nests refine as `dense_t3_refa_spec (dense_t3_refine_spec (old refine))`.
- `Fn/Search/Othernode/AutoProcL.lean` uses `dense_t3_isautom_spec`.

## 4. Next work: SPARSE (coordinator's decision, 2026-12-14)

Dense track 3 stops at iteration 6 (accepted by the coordinator; frame 37 benchmarks it).
Deferred dense candidates (poor trade now): RP's v6-style count loop (pair counts and bmin/bmax in
registers, about +2% over CT3, about 1.4k proof lines); targetcell `.Ltc_P` (about 1%); isautom
sign-bit test measured 1.0014 / 1.0028 (rejected, branch t3/m2).

**Plan for the next lead (sparse):**
1. Wait for the coordinator to confirm track 4's sparse clean-clone check_trust
   (`Track4.Final.sparse_elf_correct`, opt/track4 af8ad9d3). Do not start before.
2. Sparse iteration 0, as dense iteration 0 was done (ARCHITECTURE.md §2, §5):
   - bring opt/track4's sparse proof into opt/track3 (merge, mind conflicts with track 3's
     changes under track4/proof; the dense side must still build and hash to ef354d36);
   - make the sparse unit sources maintained assembly (`gcc -O4 -mpopcnt -S` of track 4's sparse
     compile commands) and check they reassemble byte-identically to track 4's sparse ELF;
   - extend `build.sh`/`check_trust.sh` with a sparse mode and receipt field, add the
     `Track3.sparse_elf_correct` alias and list it in check_trust;
   - write `layout-sparse-iter0.txt`; free any code region the sparse ELF never reaches (as
     schreier/naurng for dense), proving the theorem still holds with no proof edits.
3. Profile sparse (perf over the 149 `.sparse.in` inputs). `refine_sg` dominated in tracks 1 and 2;
   track 2's `refine_sg_pure` asm beats gcc and is a source of ideas.

**Loose ends from iteration 6:**
- Agent CM is re-running the full-coverage trace check of the FIXED model (ELF ef354d36,
  ModelCE sha256 prefix 6b287c37) and will write `~/track3-scratch/cm/REPORT-ef354d36.md`. The
  model is proved (`run_refineE`), so this check is no longer a gate; relay the exact coverage to
  the coordinator, then remove `~/track3-scratch/wt-cm` (branch t3/cm) and `~/track3-scratch/cmlean`.
  For the first CT3 model (3867c9a3): 149 files, 127608 calls, 2586/2586 records agree for Hex,
  run, runE and EndInv, 0 not run (`~/track3-scratch/cm/sweep1`).
- Old worktrees with uncommitted work left in place: `wt-tk0`, `wt-tk1` (and `wt-rp`, measure only).

## Iteration 6 record

- **Iteration 5 proved** (8f340347, check_trust5 38474 constants), reported.
- **Iteration 6 = CT3, merged into opt/track3** (merge 6ea285fc, receipt 9db5228b, design note `lead/iter6-design.md`).
  - ELF `ef354d36faaabc78967b85ee731303a1dc2f2975c1d4afeb551a7f31d695fb80` (frame `ef354d36`). outcheck 149/149, decoder 0 (10480 instructions), randtest 3x120 identical, counts vs 8f340347 cycles 1.133 / 1.120, instructions 1.129 / 1.123 (`~/track3-scratch/c3/counts-4.json`).
  - CP found the first CT3 (33294b63) false against RefineContract (`active` may hold a non-start; `~/track3-scratch/cp/ce/Cex.lean`); fixed in 88143072: the count load only at a cell start, else the scan. RefineContract unchanged.
  - Proof structure: old Model/Pure* untouched; `ModelCE.lean` (E functions), `SegsE.lean` (frozen E segment statements; CT and CN proved `SegTCellE'`/`SegNCellKE` with an added `cell1 < 2^31`), `PureE*.lean` (simulation to the old model: `run_refineE`, `InvE`, `invE_*`), composition in ContractLoop/Fast/Contract.
  - **check_trust6 passed**: 39110 constants, standard axioms (`~/track3-scratch/logs/check_trust6.log`); TRUST row 6. Statement diff vs a7c25255 checked empty.
  - **CM re-running the full-coverage trace check** of ef354d36 against the fixed ModelCE (sha prefix 6b287c37), worktree `~/track3-scratch/wt-cm`, `cmlean`; first CT3 model was 2586/2586 on all verdicts. Remove wt-cm and cmlean when it reports.
- **Profile of iteration 6** (`~/track3-scratch/c3/perf-c3b.data`, `c3/prof/refine-bylabel-b.txt`): t3_refine 65.6%, t3_targetcell 13.1%, t3_isautom 12.6%, cheapautom 2.0%, permset 1.8%, nv_read 1.3%, nv_write 1.1%. In t3_refine: count loop (`.Ln_bump` 16, `.Ln_word` 14, `.Ln_elem` 10, `.Ln_counted` 4.5) about 45%, partition (`.Lt_test` 18, `.Lt_out` 11) 29%.
- Measured and rejected: isautom sign-bit test (1.0014 / 1.0028, branch t3/m2). Remaining candidates are all small: RP's v6-style count loop (pair counts and bmin/bmax in registers, about +2% over CT3, about 1.4k proof lines); targetcell `.Ltc_P` (42% of targetcell, maybe 1%). The trivial pass cannot walk neighbours instead of cells: lab order inside cells is observable in the output.
- Rejected earlier: track 2's "ends" path, nextelement inlining.

## 5. Pitfalls met in iterations 2–4 (add to the agent handoffs')

- Published Seg statements were wrong twice again:
  - `SegSdone` had no `nnt` bound (corrected `SegS'`/`SegSdone'`);
  - `Fx` asked for 2^47 end bounds on g/lab/ptn that the contract can't give (fields dropped in the switch).
  Tell block agents to prove corrected statements under new names and report.
- RA2: `nautilBit` vs `bitTbl` (0x40dba0) — check rodata table addresses.
- A side-branch L0 (e.g. t3/ik's) makes `Fn/Harness/Entry.piece_split` fail until all slot literals match the ELF's `.data`; that is expected until merged.
- `gen_dense.py` needs `decoder-check/.lake` (symlink W's into a new worktree).
- Never edit sources in W while check_trust is building there; prepare merges in a side worktree (`~/track3-scratch/wt-it4` pattern).
- Agents with long kstep proofs: hypotheses of the form "eventually reaches X" in context break kstep (IK: wrap them in a structure).

## 6. Worktrees and branches (local only, never pushed)

`~/track3-scratch/wt-{ta,tk0,ia,it3,ik,ra,it4,rp,r5,tk1}`, all merged except rp (measure-only) and r5 (running). They can be removed after iteration 5 lands (`git worktree remove`).
