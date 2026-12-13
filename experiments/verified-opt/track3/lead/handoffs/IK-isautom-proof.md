# IK: Kraken proof of `t3_isautom` (iteration 3, ELF fabe1075) — handoff

Status: DONE. `Track3.Isautom.dense_t3_isautom_spec` proved (no sorry, no native_decide;
`#print axioms` of it and of `ia_spec` = [propext, Classical.choice, Quot.sound]). Rule-2 edits
applied; `Fn.DenseDispatch` and `Fn.Search.Othernode.AutoProcL` build. Commit **56a8a100** on
`t3/ik` (not pushed). One pre-existing blocker outside isautom: see §6. Worktree `~/track3-scratch/wt-ik` (branch `t3/ik`); scratch Lake project
`~/track3-scratch/ik` (srcDir -> wt-ik); logs `~/track3-scratch/ik-logs/`.

## 1. L0
Regenerated in wt-ik from `.lake/verified-opt/track3/frames/fabe1075/dense`
(`python3 -I experiments/verified-opt/track4/gen/gen_dense.py <ELF> <P>/Track4/Dense`):
60 chunks in 10 groups; chunks 0..56 (`_bytes` and `_expected`) textually identical to the
committed iteration-2 L0 (checked by script); chunk057 `t3_pad1`, **chunk058 `t3_isautom`
[0x40a300, 0x40a3b0), 61 directives** (Code09.lean), chunk059 `t3_free`. Stale
`Dense/Code10.lean`, `Code11.lean` (committed earlier, not imported) left untouched.
gen_dense needs `track4/decoder-check/.lake/build/bin/decodercheck`: I symlinked
`decoder-check/.lake` -> W's built one (untracked; not committed).

## 2. Files (all new, `P/Track4/Fn/T3Isautom/`, namespace `Track3.Isautom`)
| file | tier | content |
|---|---|---|
| `Prog.lean` | A | `iaProg` = chunk2prog of chunk058 |
| `Model.lean`, `PureBits.lean`, `PureMain.lean` | pure | IA's, unchanged (= opt/track3 9fde1a07) |
| `Frame.lean` | A | `Fr3` (3 saved regs, `Owned 72`, RetCell, Rest), `Done`, `Fix`, `IRest`, `fr3_entry`, `fr3_ret`, loads `ld_b0/1/2`, `ld_ret`, `ld_g`, `ld_p` |
| `Exit.lean` | A | `pops_spec`, `true_spec` (49), `false_spec` (55) |
| `Maps.lean` | A | `MapR` (head 7), `MapB` (head 19), `par`, `Bnd`, `Hid`, bitvector helpers |
| `Row.lean` | A | `and_spec` (18), `shr_spec` (15), `row_spec` (7) |
| `Word.lean` | A | `next_spec` (45), `word_spec` (39), `head_spec` (19) |
| `Bit.lean` | A | `tst_spec` (36), `pgp_spec` (31), `idx_spec` (25), `bsr_spec` (22) |
| `Loop.lean` | A | `bits_loop`, `rows_loop` (induction on the model's fuel) |
| `Entry.lean` | A | `push3_spec` (0), `movs_spec` (3), `pro_spec`, **`ia_spec [WellFormedLayout iaProg]`** |
| `Contract.lean` | C (Lib.Dispatch) | `chunk058_eq` (decide), `t3_isautom_entry`, **`dense_t3_isautom_spec`** |

```lean
theorem dense_t3_isautom_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat) (M : Nat) (R : Mem 64 → Prop)
    (ra : Int64) : IsautomC (Int64.ofInt isautomA) rows g gw pp perm M R ra
```
(uses IA's `run_isautom`; IsautomC unchanged; `rdx` (digraph), `rom`, `Absent bitTbl` unused.)

## 3. Proof structure
Two loop heads, one register map each (`MapR` at 7 `.Lia_row`, `MapB` at 19 `.Lia_bits`).
Memory is fixed after the 3 pushes (`Fix`: rsp = r-24, df, `dmem =⋆ Fr3 …`, r13..r15).
Segments end in continuations (wrapped in `Hid`, see pitfalls); the loops are inductions on IA's
fuel: `bits_loop` follows `bits P i w x fuel` (invariants `w < M`, `Sub P i w x`; load bounds
from `idx_lt`, `load_lt`), `rows_loop` follows `rows P i fuel` to `Done … b`; `ia_spec` =
prologue + `rows_loop (n+1) 0` with `run P = some b`; `dense_t3_isautom_spec` takes
`b := isautom ⟨rows⟩ perm` from `run_isautom` (pv := `fun i => (perm[i]! : Int)`, i.e. `arrInt`).
Model `perm` is `fun i => (perm[i]! : Int)`; graph cells `fun k => (gw k).toInt` (rfl with
`words`, `arrInt`): Tier A imports only Kraken, `Fn.KStep`, IA's pure files.

## 4. Rule-2 diff (exact; full diff `~/track3-scratch/ik-logs/rule2.diff`)
- `Lib/NautyState.lean`: `abbrev isautomA : Int := 0x4078a0` ->
  `abbrev isautomA : Int := 0x40a300  -- track 3: t3_isautom (gcc's isautom at 0x4078a0 is unused)`
- `Lib/Dispatch.lean`: removed `theorem entry_isautom` (false now); `denseDispatch` gets a first
  hypothesis
  `(hisautom : ∀ {n : Nat} (rows : Array (VSet n)) g gw pp perm M R ra, IsautomC (Int64.ofInt isautomA) rows g gw pp perm M R ra)`
  and the field becomes `isautom := hisautom` (Lib.Dispatch cannot import the new proof: the
  proof imports Lib.Dispatch for `IsautomC`). `import Track4.Fn.Isautom` stays (for `bitTbl`
  in `IsautomC`), so the old proof stays in the import graph, unused.
- `Fn/DenseDispatch.lean`: `import Track4.Fn.T3Isautom.Contract`; first argument of
  `denseDispatch`: `(fun rows g gw pp perm M R ra => Track3.Isautom.dense_t3_isautom_spec rows g gw pp perm M R ra)`.
- `Fn/Search/Othernode/AutoProcL.lean`: `import Track4.Fn.T3Isautom.Contract`; `oiso_call`:
  dropped `← Track4.Dispatch.entry_isautom` from the `rw`, and
  `Track4.Fn.dense_isautom_spec` -> `Track3.Isautom.dense_t3_isautom_spec` (same arguments);
  docstring updated. No other direct user (grep `dense_isautom_spec|entry_isautom|denseIsautom`).
- Nothing under `Statement*` or `Final/` changed (git diff empty). Stale doc comments in
  Lib/Dispatch.lean (module header / denseDispatch docstring still say isautom comes from the
  dense theorem) left as is to keep the diff small.

## 5. Builds (scratch `~/track3-scratch/ik`, logs in `~/track3-scratch/ik-logs/`)
- `lake build Track4.Fn.T3Isautom.Contract` after the L0 change: 879 s wall (bc1.log);
  biggest: Fn.Testcanlab 555 s, Fn.Calloc 263 s, Fn.Updatecan 38 s, Fn.Isautom 32 s, Code files
  15-20 s; every T3Isautom file < 4 s.
- `lake build Track4.Fn.DenseDispatch Track4.Fn.Search.Othernode.AutoProcL`: 2419 s wall
  (bd1.log), EXIT 0 (Search/Othernode Rip 1638 s, Rip4 1450 s, LeafAutoB3 1429 s, LeafAutoB2
  1357 s, LeafAutoB 607 s, AutoFirst2 363 s).
- `lake build Track4.Lib.NautyTop Track4.Fn.Harness.Entry Track4.Fn.Nauty.Seg1` (be1.log):
  NautyTop and Seg1 OK; **Harness.Entry fails**, see §6.
- Not built: Track4.Final.Dense (lead).

## 6. Blocker outside this task: `targetcellA`
`Fn/Harness/Entry.lean:183` (`piece_split`, `decide`: `densePiece_10000 = optBytes ++ (dispBytes ++ …)`)
is false on fabe1075 because the ELF's targetcell slot (`.data` 0x4100b0) holds **0x40a000**
(t3_targetcell, iteration 2) while `Lib/NautyState.lean` still has
`abbrev targetcellA : Int := 0x4091b0`. The ELF's dispatch_graph slots are
`[0x40a300, 0x407a30, 0x407be0, 0x4098c0, 0x4087e0, 0x4090d0, 0x40a000, 0x407980, 0x409150, 0, 0]`;
with this commit all agree with `dispVals` except targetcell. It resolves with the targetcell
track's rule-2 edit (`targetcellA := 0x40a000` + its contract in the bundle); not mine to make.

## 7. Pitfalls found
- **An `Eventually …` hypothesis in the context makes `kstep` fail** ("could not step through
  the remaining k steps", even from the first instruction) when its pc is reachable: kstep tries
  it. Wrap continuations in `structure Hid (p : Prop) : Prop where out : p` (Maps.lean).
- Shifts: by imm, kstep leaves `count := 6` as a let: `rename_i cnt; have : cnt = 6 := by simp
  (config := {zetaDelta := true}); clear_value cnt; subst`, then `simp only [(6 == 0) = false,
  6 < 64, (6 == 1) = false, ↓reduceIte]` with `kstep 0` between. By `%cl` the count is
  `(… ).toNat &&& 63`; rewrite it to `k % 64` (`Nat.and_two_pow_sub_one_eq_mod`), then
  `by_cases k % 64 = 0` and, in the other branch, `split` (count == 1) — both branches continue
  with the same lemma.
- `bsr` gives a let-bound whole state `s1 := if x == 0 then s else {…rcx := 63#64 - x.clz…}`:
  prove `s1 = {s with regs := {s.regs with rcx := …}}` by `simp (zetaDelta)` with `(x == 0) = false`.
- `test r,r` leaves `v := …` and an undetermined `af` Bool, no flags record: state the fact about
  `v == BitVec.zero 64` directly. `inc` values appear as `BitVec.ofNat 64 (x.toNat >>> 0 + 1)` or
  `BitVec.ofNat 64 x + 1` depending on simp: normalise with both `inc_ofNat` and `ofNat_succ`.
- Pushes: kstep solves the first store's `h_mem` by itself (`exact`) if the hypothesis' address
  is syntactically `rsp - 8#64`; the next push's address is `rsp - 8#64 - 8#64` (not `rsp - 16#64`):
  shape the hypothesis that way (`sub16`, `sub24`). A single big prologue lemma with many sep
  hypotheses ran > 20 min (heartbeat timeouts at whnf); split into small lemmas it takes 3 s.
- Name clash: a local `rows : Array (VSet n)` shadows IA's model function `rows` inside
  `namespace Track3.Isautom` (Loop.lean uses `rws`).
