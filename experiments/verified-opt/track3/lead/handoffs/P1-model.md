# P1: model and pure layer of `t3_refine` — interface (published statements)

## Files
- `P/Track4/Fn/T3Refine/Model.lean` (namespace `Track3.Refine`, no imports): the model.
  BUILDS, no sorry. Checked against traces (below).
- `P/Track4/Fn/T3Refine/PureCells{Model,Count,Corr,Hex,HexList,Pop}.lean`: track 2's
  CompCert-free pure layer (`opt-track2/NautyVerified/Proofs/RefineCells/*`), copied, namespace
  `Track3.Refine.Cells`. ALL BUILD here, no sorry (imports: NautyVerified.Spec.*,
  NautyVerified.Proofs.Refine.CellList, HexGraphIso only). Provides `Cells.run_refineNontrivial :
  Cells.RunHex` (track 2's list-walk nontrivial pass = HexGraphIso `refineNontrivial`).
- Tracer/checker: `~/track3-scratch/p1/rtrace` (format: `trace-format.md`),
  `~/track3-scratch/p1lean/P1/Checker.lean` (`lake build p1check`;
  `.lake/build/bin/p1check [--hex-only] FILES`).

## The model (Kraken agents code against these definitions; exact text in Model.lean)
State: `Par := {n m : Nat, level : Int, g : Nat → BitVec 64}` (row v = words `g (m*v + k)`),
`St := {lab ptn count bucket workperm : Nat → Int, active ws : Nat → BitVec 64,
numcells hint maxpos : Int, longcode : Nat}`. Bits: `bit c = (1#64 <<< 63) >>> (c % 64)`,
`isElt a c = a (c/64) &&& bit c != 0`, `adj P v c = P.g (P.m*v + c/64) &&& bit c != 0`.

One function per loop head of A1's t3.s (A1-asm.md §1):
| model | A1 label | signature |
|---|---|---|
| `cellEnd ptn level k j` | `.Linit_scan`, `.Lsplit2`, `.Lt_scan`, `.Ln_scan`, `.Ln_subscan` | `→ Nat` (fuel `n - j`) |
| `build P ptn k cell1 prev count` | `.Linit` | `→ Nat → Int`; run as `build P s.ptn n 0 0 (upd s.count 0 n)` |
| `pick m active hint` / `nextFrom` | `.Lmain` (nextelement calls) | `→ Option Nat` |
| `split P v k lab c1 c2` | `.Lt_part` | `→ Option (lab × c1 × c2)` (c1 c2 : Int) |
| `trivSplit P cell1 cell2 next c1 c2 s` | `.Lt_parted`..`.Lt_link` | `→ St × prev` |
| `trivCells P v k cell1 prev s` | `.Lt_cell` | `→ Option St`; run with `k = n+1, 0, 0` |
| `wsClear k ws` | `.Lnt_clear` (top word first) | |
| `wsFill lab k i ws` | `.Lnt_add` | |
| `wsLo ws k j`, `wsHi ws k j` | `.Lnt_wlo`, `.Lnt_wn` | run as `wsLo ws m 0`, `wsHi ws m m` |
| `Spl {wlo wn : Nat, pair : Bool, v1 v2 : Nat}` | mode regs / S_MODE | `pair := split2 = split1 + 1` |
| `winCount P ws wlo wn v`, `vcount P ws sp v` | `.Ln_window`/`.Ln_word`, pair bits | `→ Nat` |
| `members P ws sp lab cell1 k i count bucket bmin bmax` | `.Ln_elem` (branch `i = cell1`), `.Ln_bmin`/`.Ln_bmax` closed form (`members.zeroDown/zeroUp`) | `→ Option (count × bucket × bmin × bmax)`; `none` iff a count `> n+1` |
| `scanStep`, `scan level cell1 cell2 k i (sc : Scan)` | `.Ln_grp` | |
| `place count lab k i bucket workperm` | `.Ln_place` | |
| `copy workperm k i lab` | `.Ln_copy` | |
| `ntCell P sp cell1 cell2 s` | `.Ln_split`..`.Ln_copied` | `→ Option (St × Bool)` |
| `relink P ptn cell1 cell2 next k c1 prev count` | `.Ln_sub` | `→ count × prev` |
| `ntCells P sp k cell1 prev s` | `.Ln_cell` (tail `.Ln_tail` after every nonsingleton cell) | `→ Option St` |
| `pass P split1 split2 s` | `.Lsplit2_done` → T or `.Lnt` | `→ Option St` |
| `loop P k s` | `.Lmain` | `→ Option St`; run with `k = 4n+8` |
| `run P s` | whole routine | `→ Option (St × Nat)` (final state, `*code`) |
Per-loop step lemmas = Lean's generated equation lemmas (`trivCells.eq_2`, ... or `rw [trivCells]`).
Not modelled: the entry guard `.Lold` (blocks too small → old refine, its own contract).

## Main pure statement (to be proved in `P/Track4/Fn/T3Refine/PureMain.lean`)
```lean
namespace Track3.Refine
open NautyVerified.Spec (SetRep) Hex.GraphIso.Nauty (VSet RefineSt Ctx)
structure Holds {n : Nat} (M : Nat) (s : St) (st : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (st.ptn[i]! : Int)
  active : SetRep s.active M st.active
  numcells : s.numcells = (st.numcells : Int)

theorem run_refine {n M level : Nat} (ctx : Ctx n) (gw : Nat → BitVec 64)
    (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) (s : St)
    (hpre : Track4.RefineC.RefinePre n M level lab ptn numcells)
    (hg : ∀ v < n, SetRep (fun w => gw (M * v + w)) M ctx.g[v]!)
    (hs : Holds M s (Track4.RefineC.initSt lab ptn active numcells)) :
    let r := Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells
    ∃ s', run ⟨n, M, level, gw⟩ s = some (s', r.longcode) ∧ Holds M s' r
```
(`hg` is the first conjunct of `GraphAt g M gw ctx.g`.) Kraken side then needs only:
asm from memory holding `s` ends with memory holding `(run P s).get` and `*code = code`.

## Clpair lemma (to be in PureCount.lean)
`vcount P ws sp v = ws_set.cardInter ctx.g[v]!` when `sp.pair`, `ws` represents `{v1, v2}`
(`worksetOf n lab split1 (split1+1)`), `v1 v2 < n`; for `v1 ≠ v2` this is
"two bit tests = popcount of workset ∧ row".

## Proved so far (all build in `~/track3-scratch/p1lean`, no sorry, no new axioms)
- `PureCount.lean`: `cardInter_pair` (**clpair**: `({a,b}).cardInter x = [a∈x] + [b≠a ∧ b∈x]`),
  `worksetOf_pair`, `adj_eq`, `vcount_pair` (pair mode count = `worksetOf`-set count),
  `winCount_eq` (= track 2 `Cells.rowCount`), `vcount_window` (window mode, under `Cells.Hyp`).
- `PureList.lean`: `toC`, `upd_eq`, `cellEnd_eq` (model = track 2), `relink_eq`, `build_eq`
  (`build` = `relink` over `[0, n-1]`, next `n`), `build_ok`:
  `CellList.ListOk (Cells.cvOf (build P f P.n 0 0 (upd count 0 P.n))) A level P.n`.
- `PureCells*.lean`: track 2's layer, incl. `Cells.run_refineNontrivial : Cells.RunHex`,
  `Cells.refineNontrivial_bounds : Cells.BoundsHex`, `Cells.relink_sim`, `Cells.isElt_eq`,
  `Cells.setRep_addElt/delElt`, `Cells.rowCount_eq`.

## Remaining plan for `run_refine` (not yet done)
1. Nontrivial pass `ntCells P sp` vs track 2's `Cells.cells (toC P wlo wn ws)`: equal on every
   field but `bucket` (track 2 skips the zero/fill when bmin = bmax; ours writes bucket in the
   member loop) and the no-op relink after an unsplit cell. Needed lemmas:
   (a) `members` (ours, from cell1, seeds 0/0, first-member branch) gives track 2's
   `(count, bmin, bmax)` (track 2 seeds `n+1`/`0`; equal when all counts ≤ n, `Cells.members_spec`)
   and a bucket equal on `[bmin, bmax]` to `Cells.fill count (Cells.zero b ...)` (multiplicities,
   `Cells.fill_eq`/`zero_eq`/`occ`);
   (b) `scan`/`place` congruence in the bucket outside the window (they read bucket only at
   `[bmin,bmax]` and `count i ∈ [bmin,bmax]`); (c) `relink` on an unsplit cell is the identity
   on `count` except `count[cell1] = next`; (d) counts ≤ n (`Cells.rowCount_le`/cardInter_le), so
   the `> n + 1` guards never fire. Then `Cells.run_refineNontrivial` with `vcount` = rowCount
   (window mode, `vcount_window`) — for the pair mode, track 2's RunHex is stated with
   `rowCount`; either generalise its `members` to any count function equal to `cardInter`
   (cleanest: replace `rowCount P` by a `Par` field `cnt : Nat → Nat` with hypothesis
   `∀ v < n, cnt v = ws.cardInter ctx.g[v]!`, which is all `counts_eq` uses) or prove the pair
   mode window count equal (wlo/wn computed from {v1,v2}, `vcount_pair`).
2. Trivial pass `trivCells` vs `refineTrivialFast.go` = `CellList.passGo (trivialCell ..)`
   (`CellList.trivialGo_eq`): simulation by `CellList.PassL` (`prune` for a singleton, `keep`
   when no split, `split` with `c2 + 1 = c1` when it splits — note `trivSplit` links `c1` after
   `cell1`, i.e. `PassL.split` at `c2 = c1 - 1`), `passGo_node` to skip singleton runs, and
   `split` vs Hex `splitCellLoop` (ours fuel `cell2+1-cell1`, Hex `cell2-cell1+2`; each step moves
   one pointer, so both stop with `c1 = c2 + 1`). Bounds as in `NautyVerified.Spec.RefineFuel`.
3. `pick` = Hex `pickSplit` under `SetRep active` (`Cells.isElt_eq`; `nextFrom` = `nextElem`).
4. `loop` vs `refineLoop`: induction with `NautyVerified.Spec.refineLoop_next/_stop`
   (fuel `4n+8` both sides; ours returns `none` on exhaustion with the guard true, which
   `refineFuel_lt_init` excludes), invariant `Holds` + `ListOk` + `StOk` + track 4's `StI`-like
   bounds (`Cells.BoundsHex` for the nontrivial step).
5. `run_refine` from `build_ok`, the loop lemma, and `mash`/`cleanup` equalities (`rfl`:
   `Cells.mash_eq` style).

## Trace check
See the end of this file (updated as runs finish).
- ELF `.lake/verified-opt/track3/frames/f4234e15/dense` (iteration 0), entry 0x407d10 (old refine):
  `runall.sh ... f4234e15 20 500 40` traced all 149 dense inputs: 127608 calls, 2586 recorded
  (calls 1..20, then every 500th, at most 40 per instance), `~/track3-scratch/traces/f4234e15/`.
- HexGraphIso `refine` vs recorded outputs (lab, ptn, active, numcells, code): **2586/2586 agree**
  (`check-f4234e15-hex.log`). Validates tracer and checker.
- Model `Track3.Refine.run` (Model.lean as aligned with A1-asm.md) vs recorded outputs and Hex:
  0 mismatches so far (log `~/track3-scratch/p1/check-f4234e15-2.log`, running: up to 20 records
  per instance with n ≤ 600, 2 for larger; ~200 s per record at n = 3072 because the model's
  `Nat → Int` arrays are closure chains). Earlier spot checks: cubic128, ag2-9 (20 each),
  gnp3072-seed1, hadamard512, johnson61-2 (1 each): all agree.
- To check t3_refine itself once built: `~/track3-scratch/p1/runall.sh ELF 0x<t3_refine> LABEL 20 500 40`
  then `~/track3-scratch/p1/checkall.sh LABEL` (and `p1check --hex-only` for all records).

## Status / handoff (P1 stopping at context budget)
Builds, no sorry: Model.lean, PureCells{Model,Count,Corr,Hex,HexList,Pop}.lean, PureCount.lean,
PureList.lean. NOT done: `run_refine` (plan above, items 1-5). The scratch lakefile has the
`P1` lib and the `p1check` exe; nothing new under `NautyVerified/`, so `P/lakefile.toml` needs no
glob change. Pitfall: in the checker, "tabulating" the closure arrays between iterations
(`runFlat`) was 60x slower than plain `run`; cause not found, `run` is used everywhere.
