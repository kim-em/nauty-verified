# K4: nontrivial cell loop, count part

## INTERFACE PUBLISHED (2026-12-13)

File `P/Track4/Fn/T3Refine/NcSegs.lean` (imports `Segs`; namespace `Track3.Refine`; builds in
`~/track3-scratch/k4`). Statements (Props under `[WellFormedLayout t3Prog]`):

- `SegNcHead`: `kNCell` 300 (`.Ln_cell`, `r8 = cell1 < 2^31`, `r11 = prev < n`) to one of
  (a) `kNDone` 506 with `¬ cell1 < n`, nothing changed;
  (b) back at `kNCell` (singleton `cell1 = cellEnd s.ptn level (n - cell1) cell1`), state
      `if cell1 = 0 then s else { s with count := upd s.count prev (s.count cell1) }`,
      `r8 = BitVec.ofInt 64 (s.count cell1)`, `r11 = prev`;
  (c) `kNSplit` 321 (`.Ln_split`, `cell1 ≠ cellEnd ...`), state unchanged, `r8 = cell1`,
      `r9 = cellEnd ...`, `r10 = ofInt (s.count cell1)`, `r11 = prev`.
  Frame `fr` and `MapN P sp fr` unchanged. Hyps: `Fx P`, `At t P s fr d`, `MapN P sp fr d`,
  ptn I32, `ptn (n-1) ≤ level`, count I32.
- `ncFr fr cell1 next := setF (setF fr .cell1 cell1) .next next`.
- `SegNcCount`: `kNSplit` 321 (`r8 = cell1 < r9 = cell2 < n`, `r10 = ofInt next`, `I32 next`)
  with `members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 = some r`
  to: `At t P { s with count := r.1, bucket := r.2.1 } (ncFr fr cell1 next)`, `MapN P sp (ncFr ..)`,
  `r8 = cell1`, `r9 = cell2`, `r10 = bmin` (`r.2.2.1`), `r11 = bmax` (`r.2.2.2`), `rdi = P.pB`,
  `∀ i < n, I32 (r.1 i)`, `∀ i < n+2, I32 (r.2.1 i)`, `bmin ≤ bmax ≤ n + 1`, and
  `(pc = tA kNMash ∧ bmin = bmax) ∨ (pc = tA kNGroups ∧ bmin ≠ bmax)`.
  Hyps also: `SpOk P sp`, lab in `[0, n)`, count I32, bucket I32 (`i < n + 2`).
- Directive indices (abbrevs in NcSegs.lean): kNScan 307, kNScanned 312, kNSingle 318,
  kNSplit 321, kNElem 325, kNWindow 338, kNWord 341, kNCounted 348, kNBmin 356, kNBmax 362,
  kNBump 368, kNEnext 371, kNMash 378 (`leaq (%r10,%r8), %rcx`, the MASH fall-through),
  kNGroups 385 (`.Ln_groups`).

## Progress
- `seg_ncHead : SegNcHead` **PROVED** (`NcCountHead.lean`, helpers `NcCountLib.lean`; axioms
  propext, Classical.choice, Quot.sound). Built against git-HEAD `State/StateLib/Segs` (K1's
  working copy was mid-edit; my scratch `~/track3-scratch/k4` uses a symlink mirror
  `k4/mirror` with HEAD copies of those three).
- Blocks of `SegNcCount` proved (`NcCountWin.lean`: `nc_word_step`, `nc_window` = the popcount
  loop summing to `winCount` (`ncPS`, `ncPS_win` rfl); `NcCountBlocks.lean`: `nc_count`
  (`.Ln_elem` -> `.Ln_counted`, `rax = vcount`, both modes), `nc_counted`, `nc_bmin`, `nc_bmax`
  (zeroing loops = `members.zeroDown/zeroUp`), `nc_bump`, `nc_enext`). Remaining: the `.Ln_split`
  stores and the member-loop induction (`SegNcCount`).
