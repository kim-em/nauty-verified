# TM: model and pure layer of `t3_targetcell` — DONE

The model is checked against traces with 0 mismatches (gcc targetcell and TA's t3_targetcell).
The main pure theorem `Track3.Targetcell.run_targetcell` is proved **exactly as published**.
No sorry, no native_decide. `#print axioms` gives [propext, Classical.choice, Quot.sound] (or fewer)
for `run_targetcell`, `Pure.rinv_bucket_le`, `Pure.rinv_wp_lt`, `Pure.nnt_le`, `Pure.xor_and_eq`
and `Pure.wRange_spec`.
Everything was built in the scratch project `~/track3-scratch/tm`
(`lake build Track4.Fn.T3Targetcell.PureMain Track4.Fn.T3Targetcell.PureFacts`).
Nothing new under `NautyVerified/`, so `P/lakefile.toml` needs no new glob.

## Files (all new, `P/Track4/Fn/T3Targetcell/`)
| file | imports | content |
|---|---|---|
| Model.lean | none | the model, namespace `Track3.Targetcell` (unchanged since it was published) |
| PureBasic.lean | Model, NautyVerified.Spec.{Bestcell,Setwords} | `Pure.PHyp` (partition and memory-view hypotheses), `bit_eq`, `adj_eq`, `cellEnd_some`, `starts_spec`/`starts_run` (S), `first_spec` (F), `init_spec` (I), `argmax_eq` (A) |
| PureRow.lean | PureBasic, HexGraphIso.Nauty.Equitable.Basic | generic row `gRow`, `pairRow_eq`/`winRow_eq` (model rows = `gRow`), `hexTest`, `rowStep_val`, `gRow_spec`/`row_spec` (= `Bestcell.rowStep` fold), `pairCell_test` (track 1), `part`, `WinRep`, `winRep_insert`, `wClear_spec` (W2), `winWords_spec` (W5), `win_test` (window test = Hex test) |
| PureRows.lean | PureRow | `cellEnd_pair`, `wRange_spec` (W1, with `lo ≤ hi < m`), `wFill_spec` (W3), `S_get`, `RInv` (the R-head invariant), `rows_spec` (R) |
| PureMain.lean | PureRows, Track4.Lib.Target | **`run_targetcell`** |
| PureFacts.lean | PureRows | side facts for Kraken (see below) |
Helpers are in `Track3.Targetcell.Pure`. Only `run_targetcell` is in `Track3.Targetcell`.

## The model (exact text in Model.lean)
`Par := {n m : Nat, level tcLevel hint : Int, g : Nat → BitVec 64, lab ptn : Nat → Int}`
(read-only inputs; row `r` is the words `g (m*r + w)`), `St := {workperm bucket : Nat → Int,
ws : Nat → BitVec 64}` (the three work blocks). Helpers: `bit c = (1#64 <<< 63) >>> (c % 64)`,
`isElt`, `addElt`, `adj P r c = P.g (P.m*r + c/64) &&& bit c != 0`, `upd`.

| model | label | signature / call in `run` |
|---|---|---|
| `hintOk P : Prop` (Decidable) | H | |
| `first P k i : Nat` | F | `first P P.n 0`; result `if i = n then 0 else i` |
| `cellEnd P k j : Option Nat` | S inner loop `while (ptn[j] > level) ++j` | `cellEnd P (P.n - i) i` |
| `starts P k i nnt wp : Option (Nat × (Nat → Int))` | S | `starts P P.n 0 0 s.workperm` |
| `init P nnt k i s : St` | I (`bucket[i]=0` then `workperm[nnt+i]=lab[workperm[i]]`) | `init P nnt nnt 0 s` |
| `pairRow P wp nnt a b v2 k v1 bk c2 : (Nat → Int) × Int` | P | `pairRow P wp nnt lab[s] lab[s+1] v2 v2 0 bucket 0` |
| `wRange P k j lo hi : Option (Nat × Nat)` | W1 (`j` = position before `++j`) | `wRange P P.n s w0 w0`, `w0 = lab[s]/64` |
| `wClear hi k w ws` | W2 | `wClear hi (hi+1-lo) lo ws` |
| `wFill P k j ws : Option ws` | W3 | `wFill P P.n s ws` |
| `winWords P ws r hi k w s1 s2 : BitVec 64 × BitVec 64` | W5 | `winWords P ws r hi (hi+1-lo) lo 0 0` |
| `winRow P wp ws nnt lo hi v2 k v1 bk c2` | W4 | `winRow P wp ws nnt lo hi v2 v2 0 bucket 0` |
| `rows P nnt k v2 s : Option St` | R (`bucket[v2] = c2` stored after the row) | `rows P nnt nnt 1 s` |
| `argmax bk nnt k i v1 best : Nat` | A | `argmax bk nnt nnt 1 0 (bk 0)` |
| `run P s : Option (Nat × St)` | the whole routine after the guard G | result and final work arrays |

Conventions: loops with a bound in the exit test (`i < n`, `i < nnt`, `v1 < v2`, `w ≤ whi`) stop
when the fuel runs out. Loops bounded only by `ptn[j] > level` (`cellEnd`, `wRange`, `wFill`)
return `none` when the fuel runs out while still going. Per-loop step lemmas are Lean's equation
lemmas.

### Alignment with TA-asm.md (frozen asm, ELF c6b654f9)
No model change was needed. All of TA's §3 deviations are inside loop bodies and leave every
value the same:
- **Bottom-tested P, W4, W5.** At the asm head (body start, with `v1 < v2` or `w ≤ hi` known),
  one model step is "body, then the model at `k`, `v1+1`". The asm's bottom test `v1+1 < v2`
  is the model's top test at `v1+1`. When it fails, the model returns `(bk, c2)` for every
  fuel value.
- **F's folded exits.** The asm returns 0 at the `i ≥ n` exit, which is the model's
  `if i = n then 0 else i`. The model's `first` exits at `i = n` because of `i < P.n`.
- **Branchless steps.** setne/xor for `d` gives the model's `if adj != adj then 1 else 0`.
  cmov for W1's min/max is the model's `if w < lo then w else lo` and its `hi` counterpart.
  cmovg in A is the model's `if bk i > best` (Int, on sign-extended values).
- **W5's `t ^ (t & g)`.** It equals the model's `t &&& ~~~g` by `Pure.xor_and_eq`.
- **c2 in a 64-bit register, `bucket[v1] += d` as a 32-bit addl.** This is sound by the bound
  `Pure.rinv_bucket_le` (counts `≤ nnt - 1 < 2^30`).

## Main pure theorem (PureMain.lean, proved)
```lean
theorem run_targetcell {n M level tcLevel : Nat} {hint : Int} (rows : Array (VSet n))
    (labv ptnv : Array Nat) (P : Par) (s : St)
    (hpart : Track4.NautyState.PartOk n level labv ptnv)
    (hb : Track4.NautyState.TBounds n M level tcLevel hint)
    (hn : P.n = n) (hm : P.m = M) (hlev : P.level = level) (htc : P.tcLevel = tcLevel)
    (hh : P.hint = hint)
    (hg : ∀ v < n, SetRep (fun w => P.g (M * v + w)) M rows[v]!)
    (hlab : ∀ i < n, P.lab i = (labv[i]! : Int)) (hptn : ∀ i < n, P.ptn i = (ptnv[i]! : Int)) :
    ∃ s', run P s = some (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint, s')
```
- `s` is arbitrary (the work arrays' entry contents are don't-care).
- `hg` is `GraphAt`'s first conjunct with `P.g = gw`.
- `hlab`/`hptn` come from `PartAt`'s `CellsAt 4 _ (arrInt _) n`.
- Only `PartOk.{ptnSize, ptnLast, labSmall}` and `TBounds.{nM, hintlt}` are used (`labSurj` is
  not needed).

## Facts for the Kraken side (PureFacts.lean, PureRows.lean)
- `Pure.nnt_le hs hlast : 2 * (startsOf (cells.go ptnv level n (n - 0) 0)).length ≤ n`.
  (`starts_run` gives `nnt` = that length and `workperm i` = the i-th start.)
- `Pure.RInv grows nnt v2 s` (R-head invariant): `workperm i = S[i]`,
  `workperm (nnt+i) = labv[S[i]]` and `bucket x` = Hex's count after rows `1..v2-1`, all for
  `i, x < nnt`. `rows_spec` gives `RInv` at the end; the I-loop facts give it at `v2 = 1`
  (see the proof of `run_targetcell`).
- `Pure.rinv_bucket_le` (needs `1 ≤ v2 ≤ nnt`): `0 ≤ bucket x ≤ nnt - 1`.
  `Pure.rinv_wp_lt`: `0 ≤ workperm i, workperm (nnt+i) < n`.
- `Pure.wRange_spec`: `wRange` returns `some (lo, hi)` with `lo ≤ hi < m`, and every cell
  member's word lies in `[lo, hi]` (so W2/W5 indices are `< m`).
  `Pure.cellEnd_some`/`starts_spec`, `wFill_spec`: these loops return `some`, and all `ptn`/`lab`
  indices read are `≤ cellEnd < n`. The pair test reads `ptn[s+1]` with `s + 1 < n` (see
  `rows_spec`, `hs1`).
- `Pure.xor_and_eq t g : t ^^^ (t &&& g) = t &&& ~~~g`.
Kraken must still supply the per-loop memory simulations. The pure facts above cover the
bounds those simulations need.

## Tracer and checker
- **Tracer.** `~/track3-scratch/tm-tools/tctrace` (source `tctrace.c` beside it, built with
  `cc -O2`), adapted from P1's rtrace. Usage: `tctrace [-e ENTRY] [-K k] [-j j] [-L max] ELF
  INPUT OUT`. Each call is classified at entry:
  - `H`: hint path (`hint >= 0 && hint < n && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level)`);
  - `F`: `level > tc_level`;
  - `B`: bestcell path.

  Per class it records calls 1..K, then every j-th, at most L records. Each recorded call puts a
  breakpoint on its return address; `eax` is read there.
- **Batch run.** `runall.sh ELF ENTRY LABEL K J L` writes
  `~/track3-scratch/tm-traces/LABEL/<inst>.trace`. `checkall.sh LABEL` runs the checker over
  all of them.
- **Checker.** `~/track3-scratch/tm/TM/Checker.lean`, exe `tmcheck` (`lake build tmcheck` in
  `~/track3-scratch/tm`). Usage: `tmcheck [--hex-only] [--max=N] FILES`. It compares
  `Hex.GraphIso.Nauty.targetcell` and the model's `run` (from zero work arrays) with the
  recorded result.
- **Trace format.** Text, one item per line:
  ```
  tctrace 1 elf <path> input <path> entry 0x.. K .. j .. L ..   (header)
  graph n <n> m <M>              (before the first record, and when g/n/m change)
  row <M hex words>              (n lines; row v = words g[v*M ..])
  call <idx> class <H|F|B> level <level> tc <tc_level> hint <hint> m <M> n <n>
  lab <n ints>
  ptn <n ints>
  out <eax as signed int>
  end
  calls <total> H <..> F <..> B <..> records <..> status <exit>   (trailer)
  ```
  `unfinished` before the trailer means a recorded call never returned.

### Results (all 149 dense inputs; no `unfinished`, every exit status 0)
| ELF | entry | sampling K/j/L | calls (H/F/B) | records (H/F/B) | Hex mismatches | model mismatches |
|---|---|---|---|---|---|---|
| dd34893a (gcc) | 0x4091b0 | 20/200/60 | 110045 (167/29296/80582) | 2572 (32/141/2399) | 0 | 0 |
| dd34893a (gcc) | 0x4091b0 | 50/37/300 | 110045 | 7458 (64/625/6769) | 0 | 0 |
| c6b654f9 (TA, t3_targetcell) | 0x40a000 | 50/37/300 | 110045 (167/29296/80582) | 7458 (64/625/6769) | 0 | 0 |

Logs: `~/track3-scratch/tm-tools/{runall,check}-{dd34893a,dd34893a-b,c6b654f9}.log`. The B
records include both pair cells and window cells (every instance's bestcell calls). The
`nnt = 0` path (return n) is never reached by real calls; it is covered by the proof only.
A full check takes about 4 minutes. The model's closures are fast enough at these sizes, so
no tabulation was needed.

## Pitfalls
- In PureRows, a section variable named `rows` shadows the model's `rows`, so it is called
  `grows` there. `RInv` needs `(level := ..) (labv := ..) (ptnv := ..)` named arguments.
- `List.getElem!_toArray` used in `rw` can match an `Array` term `a[i]!` as `a.toList.toArray`.
  Use it with an explicit `show`.
- Lean core here has no `by_contra`/`push_cast`/`split_ifs`; use
  `Classical.byContradiction`, `Classical.not_forall`, and `by_cases`.
- `if_pos`/`if_neg` are deprecated; use `ite_eq_left`/`ite_eq_right`.
