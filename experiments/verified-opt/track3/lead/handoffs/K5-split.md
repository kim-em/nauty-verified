# K5: nontrivial cell tail (groups, placement, relink) and the `SegNCell` loop

## Status (handoff at the context limit; `SegNCell` is NOT yet proved)

Every file below builds in `~/track3-scratch/k5` with no `sorry`, no `native_decide` and no
new axioms. `#print axioms` for every top-level block gives `[propext, Classical.choice,
Quot.sound]`. Namespace: `Track3.Refine.Nc`. Nothing is committed.

Files, all in `P/Track4/Fn/T3Refine/`:

| File | Contents |
|---|---|
| `NcSplitBase.lean` | `RegK` (+ `trans`/`mono`/`refl`/`v`, the `regk` macro), `Wrap` (CPS wrapper); value lemmas `sx64_ofNat`, `sub_beq64`, `z32_nat`, `zx32_nat`, `inc64`, `inc32`, `v32_rt`, `mash_bv`, `mash_lt`, `lea1`, `lea1'`, `ushr6`, `act_slot`, `low4*`, `addr_m4` |
| `NcSplitPure.lean` | `occ`/`occGe` and their lemmas, `copy_eq`, `scanStep_eq`, `N`/`G`; `ScanInv` (+ `init`/`visit`/`step`/`final`); `PlaceInv` (+ `init`/`step`/`final`). Adapted from track 2's CellsCount. |
| `NcSplitMem.lean` | `occ_mult`; `MemOK`; **`members_ok`**: `members ... = some r` on `cell1 < cell2` gives the new counts `0 ≤ C j`, `bmin ≤ C j ≤ bmax` in the cell, `C j = count j` outside it, and `B v = N C cell1 cell2 v` on `[bmin, bmax]` |
| `NcSplitScan.lean` | blocks of one scan step: `nc_grp_head` (387), `nc_grp_mash` (393→404), `nc_grp_or`, `nc_grp_act` (404→421), `nc_grp_end` (421→387) |
| `NcSplitGrp.lean` | `FrK`, `scS`, `grpFr'`, `grpS0`/`grpS`, `scanStep_nat`, `scan_nc` (numcells is monotone), `GrpM`, `body_eq`, `nc_grp_body` (393→387); **`nc_grp_loop`**: 387 at `i` → 433 with `GrpM ... (bmax+1) (scan P.level cell1 cell2 k i sc)`, by structural recursion on the fuel `k = bmax+1-i` under `ScanInv` |
| `NcSplitEntry.lean` | **`nc_mash`**: 378 → 476 (`bmin = bmax`: `S_LC = MASH(lc, bmin+cell1)`); **`nc_groups`**: 385 → 387 (`S_MAXCELL = -1`) |
| `NcPlace.lean` | `nc_place_step`, **`nc_place_loop`** (436 → 447, `place`, under `PlaceInv`; uses `plSt s B W`); `nc_copy_step`, **`nc_copy_loop`** (449 → 456, `copy`); **`nc_grouped`** (433 → 436: `r10 = S_CELL1`, `rsi = S_WP`); **`nc_placed`** (447 → 449: `r10 = S_CELL1`); `i32_nat`, `sxb`, `sw_inc` |

## What remains (in order)

1. **`.Ln_copied` (456 → 476)**, the active fix.
   - Code (indices 457–475; T3Prog file line = index + 9):
     - `r8 = S_CELL1`, `rsi = S_ACT` (rsp+192);
     - `rax = r8 >> 6`, `rdx = rsi + 8*rax`, `rcx = r8`, `rax = 2^63 >> cl`;
     - `test (rdx), rax; jnz 476`;
     - `or (rdx), rax`;
     - `rcx = S_MAXPOS`, `rax = rcx >> 6`, `rdx = rsi + 8*rax`, `rax = 2^63 >> cl`, `not rax`, `and (rdx), rax`.
   - Model: `if isElt r.active cell1 then r.active else delElt (addElt r.active cell1) r.maxpos.toNat`.
   - The `or` and shr-by-`cl` patterns are already done in `nc_grp_act` / `nc_grp_or` (`NcSplitScan.lean`): reuse them, with the 3-way `split` on the shift count and a separate continuation lemma per case. `act_slot`, `ushr6` and `low4` are in NcSplitBase.
   - Note that `r8 = cell1` again after this block (`.Ln_tail` needs it).
2. **`.Ln_tail` (476) and the relink loop**, 476 → 503 → 300.
   - 476–482: `r10 = S_NEXT`; `count[r8] = r10d`; `r11 = r8`; `rsi = S_PTN`; `edx = S_LEV`; `rax = r8`.
   - `.Ln_sub` 483: `cmp rax, r9; jg 503`; `rcx = rax`.
   - `.Ln_subscan` 487: `cmpl edx, (rsi,rcx,4); jle 492`; `inc rcx`; `jmp 487`. This inner loop is `cellEnd ptn level (n - c1) c1`. Prove it by induction on cellEnd's fuel; K1's `cellEnd` lemmas are in State.lean.
   - `.Ln_subcell` 492:
     - `cmp rcx, rax; je 500`; `cmp rax, r8; je 500`;
     - `count[rax] = r10d`; `count[r11] = eax`; `r11 = rax`.
   - `.Ln_subnext` 500: `rax = rcx + 1`; `jmp 483`.
   - `.Ln_subdone` 503: `r8 = r10`; `jmp 300`.
   - Model: `relink P s'.ptn cell1 cell2 next (cell2+1-cell1) cell1 cell1 (upd s'.count cell1 next)`. Induct on the relink fuel. The fuel `cell2+1-cell1` suffices because each fragment advances `c1` by at least 1.
   - Exit state: `r8 = ofInt next`, `r11 = ofNat r.2`, at `kNCell` (300).
   - Note that `.Ln_tail` is reached from both `nc_mash` and the split path.
3. **One nonsingleton cell, composed.** Go from K4's `SegNcCount` post to 300:
   - case `kNMash`: `nc_mash` → tail;
   - case `kNGroups`: `nc_groups` → `nc_grp_loop` (init with `ScanInv.init`, using `members_ok`) → `nc_grouped` → `nc_place_loop` (with `PlaceInv.init`, `S0 := r.bucket`) → `nc_placed` → `nc_copy_loop` → copied → tail.

   Facts the composition needs:
   - `ScanInv.final` gives the `cover` and `start` facts that `PlaceInv.step`/`final` need. `PlaceInv.final` gives `0 ≤ wp p < n` on the cell, which `nc_copy_loop` needs (I32 of workperm) and which keeps `HInv.lab`.
   - Frame bookkeeping: from K4's `ncFr fr cell1 next`, the scan writes only `grpSl = [lc, hint, maxpos, maxcell]` (`FrK`). `Loc` is rebuilt from `GrpM.lc/hint/maxpos`. `At.fix` (FrFix) holds because only non-fixed slots change. I checked `FrFix`'s fields (pnc m stride ws bucket wp g ptn lev n and the saved registers): `lc`/`hint`/`maxpos`/`maxcell`/`cell1`/`next` are not among them, so `FrFix` is preserved.
   - `numcells`: `nc_grp_loop` needs `(scan ...).numcells < 2^31`. Get it from the final `s'.numcells < 2n` and monotonicity: `scan_nc` here, plus later cells/relink not touching `numcells`. You need a pure lemma that `ntCells` never decreases `numcells`.
4. **`seg_nCell (h1 : SegNcHead) (h2 : SegNcCount) : SegNCell`** in `NcLoop.lean`.
   - Induction on `ntCells`'s fuel `k`, with `h1` at the head.
   - The `k = 0` case: `ntCells 0 cell1 ... = some s'` forces `cell1 ≥ n`, so take h1's first disjunct.
   - The singleton case: h1's second disjunct, then recurse with `next.toNat`. You need `r8 = ofInt next = ofNat next.toNat` from `next > cell1 ≥ 0`.
   - `none` cases are excluded by the hypothesis `ntCells ... = some s'`.
   - Pure preservation lemmas are still to write: `HInv P next.toNat` after one cell + relink (lab range via PlaceInv.final + copy; ptn I32 since only `level` is written; hint/maxpos `< n` via `ScanInv.final`; `Scr` via K4's I32 post plus the scan/place writes, which are all in `[0, n+1]`), and `Scr P s'`, `Loc` at the end.
   - `prev < P.n` for the recursion: after a split, `prev = r.2`, the last relinked fragment start `≤ cell2 < n`.

## Pitfalls (for whoever continues)
- CPS: `have hk' := Wrap.mk hk; clear hk`. Call it with `refine (hk'.out _ ?_ ?_ ?_) ...` and bullets `· rfl` / `· regk`. Do not use `exact hk'.out _ rfl rfl`: it unifies `d' := d`.
- **Cast atoms.** `(x : Int)` ascriptions vs unifier coercions give different atoms to omega. Use `i32_nat` (`NcPlace.lean`) for `I32 (c : Int)` and `(i32_nat h).2` for `(P.n : Int) < 2^31`. `exact_mod_cast` on 2^31 literals hits max recursion.
- **Multi-line `{ s with a := .., b := .. }` in a theorem statement fails to parse** ("expected '}'"). Use a one-line helper def (`plS`, `plSt`, `grpS0`).
- **movslq loads.** Use `nc_sx` (K4, `NcCountLib`); for an already-substituted Nat use `sxb`. After `idx_addrK`, `cellAddr 4 p c` matches by `rfl`.
- **Store values.** `lea 1(rcx)` then `movl` gives `sw_inc`; a 32-bit round trip gives `v32_rt`.
- **`body_eq`** (NcSplitGrp): `Body` only sees the arrays and `numcells`, so `rw [body_eq ...]` with per-field `rfl`/case splits proves record-shape mismatches. Mathlib's `split_ifs` is not available: use `by_cases` + `simp only [h, ite_true, ite_false]`. Simp with an equation `c1 = cell1` can rewrite away the other case hypothesis.
- Builds take 3–10 s per file. Do not build `Finish.lean` (whnf timeout in the scratch, not ours).
