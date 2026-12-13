# R5: T1 (RP's variant) applied to t3_refine, proof repair -- handoff

Status: DONE (asm, tests, L0, all proofs). Track4.Fn.DenseDispatch and Track4.Fn.Harness.Entry build
with no sorry; Track4.Final.Dense was not built (lead's step). Worktree `~/track3-scratch/wt-r5` (branch `t3/r5`, not pushed),
scratch `~/track3-scratch/r5`, Lake scratch project `~/track3-scratch/r5lean` (both srcDir lines
point at wt-r5).

## 1. asm

T1 ported exactly: the diff of RP's snapshot 0359ad91 against 163a52da, applied to wt-r5's
`T3/asm/t3.s`. Only t3_refine's code changed; the only other edit is the t3_pad0 comment.

- `.Lt_part` is bottom-tested (`c1 <= c2` holds at entry). The out path loads the new `lab[c1]`
  (`movslq lab[c2]`, previously `movl`), keeps it in rcx and jumps to the new label `.Lt_test`.
  Memory writes are unchanged.
- `.Linit_scan`, `.Lt_scan`, `.Ln_scan` and `.Ln_subscan` each have an entry test followed by a
  bottom-tested loop.
- t3_refine is 1875 bytes, up from 1852, and ends at 0x40a013. That is past 0x40a000, so the
  later routines move by +0x40 (their bytes are identical except for the external rel32s):
  - t3_pad0 [0x40a013, 0x40a040)
  - t3_targetcell 0x40a040
  - t3_pad1 0x40a33d
  - t3_isautom 0x40a340
  - t3_pad2 0x40a3f0
  - t3_refa 0x40a400 (`.Lra_grow` 0x40a431)
  - t3_free 0x40a545
- ELF: `~/track3-scratch/r5/build-3/dense`, sha256
  `8f340347897e2d475ea5514425d4d66208d31df003d1c18c486de579cf83e198`. build-1 is byte-identical.

Alternative measured and rejected: a 1854-byte variant that fits before 0x40a000. It uses
`leaq -1(x), y; L: inc; cmp; jg L` for the four scans, with no entry test. ELF
`r5/build-2/dense` (70a0f7ac...). Its cycles are 1.125 / 1.094, against T1's 1.147 / 1.129. A
rotated variant (`r5/build-R`) gives 1.113 / 1.085. Both are worse than T1, so T1 exact was kept
and the routines move. The new t3_refine slot (0x4098c0..0x40a040, 1920 bytes) should also hold
RP's CT3 (about 1900 bytes).

## 2. Tests (all on build-3, against f4c0817b = `~/track3-scratch/lead3/it4/build-1/dense`)

- layout_check (`r5/layout-3.txt`):
  - only [0x4098cf, 0x40ce15) differs in code (t3_refine plus the moved routines and filler);
  - .data differs only in 0x410080..0x4100b1 (the three dispatch slots);
  - rodata and headers are unchanged.
  - A byte compare of the moved routines at +0x40 differs only in the external rel32s: 1 byte
    in targetcell, 9 in refa, 0 in isautom.
- decoder check (`r5/dc-3`): 0 disagreements, whole (10473 instructions) and chunked (62
  regions).
- outcheck: OK 149/149.
- randtest seeds 1, 2, 3 × 120: all identical (`r5/rand-3-s*.log`).
- counts (`r5/counts-1.json`, same ELF):
  - instructions 1.0480 total / 1.0414 paired geomean;
  - cycles 1.1473 / 1.1288;
  - user time 1.152 / 1.145.

## 3. L0 and programs

- L0 regenerated with W's `gen/gen_dense.py` from build-3: 62 chunks, chunk054 has 540
  directives (533 before). It is copied into `P/Track4/Dense`. The stale `Code10/11.lean` were
  left as they were.
- `T3Refine/T3Prog.lean` was regenerated with chunk2prog (chunk054). The `Prog.lean` of
  T3Targetcell (chunk056), T3Isautom (chunk058) and T3Refa (chunk060) were regenerated too:
  their labels are address-named and the external displacements moved by -64.
- Program points: the instruction indices moved, and the definitions were updated.
  - `State.lean`: kInit 39, kInitScan 43 (the entry test), kInitCell 49, kInitNext 57, kInitDone 60,
    kMain 65, kCall1 79, kRet1 80, kCall2 85, kRet2 86, kFound 88, kPicked 90, kSplit2 101,
    kSplit2Done 106, kT 115, kTCell 120, kNt 224, kNCell 305, kNDone 513, kFinish 518, kOld 538.
  - `NcSegs.lean`: kNScan 312 (the entry test), kNScanned 318, kNSingle 324, kNSplit 327,
    kNElem 331, kNWindow 344, kNWord 347, kNCounted 354, kNBmin 362, kNBmax 368, kNBump 374,
    kNEnext 377, kNMash 384, kNGroups 391.
  - Literal `tA N` / `addrOf N` indices in all T3Refine files were remapped mechanically:
    - +1 for [49,123], +2 for [130,141], +5 for [159,306], +6 for [313,486], +7 for [493,533];
    - the scan heads and exits are mapped by hand: 43/44 to 43, 48 to 49, 124 to 125,
      129 to 131, 307 to 312, 312 to 318, 487 to 493, 492 to 499.
    - The script is `r5/tools/remapT1.py`.
  - Other literals that changed:
    - the nextelement call displacements, -16657/-16683 to -16662/-16688;
    - the `.Lold` jmp, -8940 to -8963;
    - ContractNext's `dA3 80/86` and `chunk054_addrOf' 80/86`, and the bound 533 to 540.
  - Docstring and comment numbers outside the rewritten lemmas still use the iteration-4
    numbering. The statements are authoritative.

## 4. Proof files changed

T3Refine (Tier A unless noted):
- `TrivPart.lean`: the loop proof is rewritten.
  - The pieces are `tp_load` (143 to 145), `tp_bits` (145 to 150, from rcx),
    `tp_test` (150; the in path is now `inc` to 153), `tp_cmpA` (153: back to 143 or jmp to 164),
    `tp_swap` (156 to 162, `rcx := lab[c2]` via `movslq`) and `tp_cmpB` (162: back to 145 with
    rcx, or 164).
  - Plus `split_gt` and the induction `t_partT` at 145 (invariant
    `rcx = lab[c1]`, `c1 <= c2`).
  - `t_part`'s statement changes from `c1 <= c2 + 1` to `c1 <= c2`; TrivGlue's call site is
    unchanged (its `by omega` proves the new bound).
- `TrivScan.lean`:
  - `ts_step` is the entry test (125, to 131 or to 129 with `j+1`);
  - the new `ts_bot` is the bottom test (129);
  - the new `t_scan_bot` is the induction at 129;
  - `t_scan` keeps its statement (at 125, by one case split).
- `Init.lean`: `ini_scan_step` (entry, 43), the new `ini_bot_step` (47), the new `ini_scan_bot`;
  `ini_scan` keeps its statement.
- `NcCountHead.lean`: the same pattern, with `nc_scan_step` (312), `nc_bot_step` (316) and
  `nc_scan_bot`; `nc_scan` is unchanged in statement.
- `NcRelink.lean`: the same pattern, with `nc_sub_step` (493), `nc_sub_bot` (497) and
  `nc_sub_scan_bot`; `nc_sub_scan` is unchanged in statement.
- Index or literal remaps only:
  - State, NcSegs, Guard, ContractGuard (C), ContractNext (C), ContractLoop, MainHead, MainRet,
    Segs (call displacements);
  - NcPlace, NcRelinkAct, NcSplit*, NtW*, Split2, TrivGlue, TrivLink, TrivSplit, and others
    (`tA N` remaps).
- Not changed: Model, the pure layer, StateLib/State's statements apart from the k-indices, and
  the Seg statements apart from the indices and displacements.

Moved routines (address and displacement literals, all mechanical):
- T3Targetcell:
  - Contract and ContractGuard: 0x40a000 to 0x40a040, fast 0x40a038 to 0x40a078, old-jmp
    -4429 to -4493;
  - FastC, PlumbGuard, State (`tOld`), Prog.
- T3Isautom: Contract (docstring) and Prog.
- T3Refa:
  - Contract and Entry: 0x40a3c0 to 0x40a400, 0x40a3f1 to 0x40a431, jmp t3_refine -2865 to -2929;
  - Grow, GrowB, GrowCall, GrowPP, GrowWS: the free/zalloc call displacements -64, and the
    old-refine jmp -3131 to -3195;
  - Prog.
- `Lib/NautyState.lean`: isautomA 0x40a340, refineA 0x40a400, targetcellA 0x40a040.
- `Fn/DenseDispatch.lean`: docstring only.

Nothing under `P/Track4/Statement*` or `P/Track4/Final/` changed. RefineContract and the bundle
interface are unchanged.

## 5. What builds (scratch `r5lean`)

- `Track4.Fn.T3Refine.Contract`: builds (`r5/lake-5.log`).
- `Track4.Fn.DenseDispatch` and `Track4.Fn.Harness.Entry`: build (1518 jobs,
  `r5/lake-6.log`, no `sorry`).
  - The L0 and NautyState change rebuilt everything downstream, including Fn/Refine and Search;
    all of it passed with no edits beyond §4.
- `#print axioms` (`r5/ax/axioms.log`) shows `[propext, Classical.choice, Quot.sound]` for:
  - `Track4.Dispatch.denseDispatchFull`
  - `Track4.Fn.Harness.Entry.dense_entry_mem`
  - `Track3.Refine.dense_t3_refine_spec`
  - `Track3.Refa.dense_t3_refa_spec`
  - `Track3.Targetcell.dense_t3_targetcell_spec'`
  - `Track3.Isautom.dense_t3_isautom_spec`
- No `sorry` and no `native_decide` in any changed file. `git diff 5e59c92f` touches nothing
  under `Statement*` or `Final/`.

## 6. Commits on t3/r5

- e4f94927: asm + L0 (8f340347) + Prog regeneration + all proof edits above (on 5e59c92f).

## 7. What remains

- Lead:
  - merge t3/r5;
  - build `Track4.Final.Dense` and the trust check;
  - record the receipt and layout for 8f340347.
- Optional cleanup: some docstring and comment directive numbers in T3Refine files outside the
  rewritten lemmas still refer to the iteration-4 numbering (see §3).
- Next step per RP: cellend in CT3 form. The new slot gives t3_refine 1920 bytes before
  t3_targetcell at 0x40a040. If CT3 fits, the other routines need not move again.
