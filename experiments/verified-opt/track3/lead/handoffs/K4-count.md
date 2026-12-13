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

## DONE (final, 2026-12-13): `SegNcHead` and `SegNcCount` PROVED

`#print axioms` of `seg_ncHead` and `seg_ncCount`: `[propext, Classical.choice, Quot.sound]`.
No sorry, no native_decide. Built in `~/track3-scratch/k4` against git-HEAD and (re-checked at
the end) against K1's current working copies of `State/StateLib/Segs`: both build.

Files (all `P/Track4/Fn/T3Refine/`, namespace `Track3.Refine`, Tier A), import chain
`Segs <- NcSegs <- NcCountLib <- {NcCountHead, NcCountWin <- NcCountBlocks <- NcCountSplit <- NcCount}`:
- `NcSegs.lean`: the interface (`SegNcHead`, `ncFr`, `SegNcCount`, the `kN*` indices). Unchanged
  since INTERFACE PUBLISHED.
- `NcCountLib.lean`: value/flag helpers (`nc_sx`, `nc_zf`, `nc_zero`, `nc_low4*` (copy of the
  main-loop agent's `low4`), `nc_negaddr`, `nc_addpop`, `nc_inc32`, ...), `At.ncCongr`,
  `MapN.ncCongr`/`MapN.ncFr`, `NcKeep`/`NcKeepR` (what blocks keep).
- `NcCountHead.lean`: `nc_scan_step`, `nc_scan` (the `.Ln_scan` loop = `cellEnd`), `nc_head_pre`,
  `nc_head_post`, **`seg_ncHead : SegNcHead`**.
- `NcCountWin.lean`: `ncPS` (partial window sum; `ncPS_win : ncPS P ws wlo v wn = winCount P.par
  ws wlo wn v` by rfl), `nc_word_step`, `nc_window` (the `.Ln_word` loop; popcnt = `BitVec.cpop`).
- `NcCountBlocks.lean`: `nc_count` (`.Ln_elem` -> `.Ln_counted`, `rax = vcount P.par s.ws sp v`,
  pair and window), `nc_counted`, `nc_bmin`/`nc_bmax` (= `members.zeroDown/zeroUp`), `nc_bump`,
  `nc_enext`.
- `NcCountSplit.lean`: `NcMI` (pure loop invariant: int ranges, bucket window cells in
  `[0, i - cell1]`), `NcMI.first`, `NcMI.step`, `nc_split` (`.Ln_split`).
- `NcCount.lean`: `NcMS`, `NcEnd`, `nc_after`, `nc_members` (induction on `members`' fuel),
  **`seg_ncCount : SegNcCount`**.

The `none` case of `members` (count > n+1) is excluded by the hypothesis `members ... = some r`
(the segment convention); the bucket `incl` overflow is excluded by `NcMI` (proved, not assumed).

Notes for K5 / the composer:
- After `SegNcHead`'s split branch, `SegNcCount` needs `I32 (s.count cell1)` (as `next`), lab in
  `[0,n)`, count/bucket I32, `SpOk`, `cell1 < cell2` (from `cell1 ≠ cellEnd` and `cellEnd_spec`).
- `Loc s (ncFr fr cell1 next)` follows from `Loc s fr` (`simp [ncFr, setF]`); `FrFix` is in `At`.
- Post of `SegNcCount` at `kNGroups`: `r8 = cell1`, `r10 = bmin`, `r11 = bmax`, `rdi = bucket`,
  `r9 = cell2`; slots S_CELL1 = cell1, S_NEXT = next.

Pitfalls found (Kraken):
- A theorem variable named `next` breaks `kstep` (whnf timeout): `next` is Kraken's effect.
- `refine at_eq (fr_load ha.mem SF.cell1) ?_` inline in a store's `h_mem` timed out in one
  lemma; `have h1 := fr_load ha.mem SF.cell1` before `sym` and `at_eq h1` works.
- A post containing `{ d.regs with rdi := st.data.regs.rdi }` (a `let __src`) makes kstep time
  out; state the register equalities one by one.
- `movl S_LEV(%rsp)`: 4-byte load of an 8-byte slot: `nc_low4`/`nc_low4_len`/`nc_low4_val`.
- `test` leaves `af` undefined (an extra `Bool` binder) and no `status` let: `rename_i w _`,
  then `nc_zero`; the jcc after `cmp` needs `kstep 1; kstep 0; rename_i v st`, a
  `have : st.<flags> = decide ...`, `clear_value`, then `kstep 1` on the jcc.
- omega sometimes treats `↑P.n` from a theorem binder and its own cast as different atoms;
  derive the needed bound by a separate `have` first (see `nc_bump`'s `hb2`).
- My scratch uses a symlink mirror (`k4/mirror`) with copies of `State/StateLib/Segs`; the copies
  now equal K1's working files of 2026-12-13 ~14:30.
