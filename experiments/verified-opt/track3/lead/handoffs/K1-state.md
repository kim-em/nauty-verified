# K1: t3_refine state relation and segments

## STATE PUBLISHED (2026-12-13)

Files (all under `P/Track4/Fn/T3Refine/`, namespace `Track3.Refine`, Tier A: import only
Kraken, `Fn.KStep`, `Lib.Cells`, `Lib.NautyStateRegion`, `PlumbDefs`, `Model`, `T3Prog`).
All build in `~/track3-scratch/k1`, no sorry.

- `StateLib.lean`: generic helpers copied from track 4 (Dense-dependent there): `CellsAt.load/store/
  append/row`, `at_eq`, `toInt_ofNat64`, `signExtend_ofNat32`, `ofInt_ofBytes_toBytes`,
  `toInt_ofInt32`, `toInt_sx32` (movslq of an int), `idx_addrK`, `addr_4`, `addr_8`,
  `gen_status`, `cond_{le,l,ge,g,z}{32,64}` (jcc condition after cmp), `THide`, macro `tsimp`.
- `State.lean`: the relation.
  - `TP` (n M level r ra g gw pl pp pnc pcnt pact pcode pW pS pB vM vN Other), `TP.par : Par`
    (= `⟨n, M, level, gw⟩`), `Fx P` (RefinePre bounds, `vM/vN.setWidth 32 = m/n`, `r % 16 = 8`).
  - `SF` (23 slots: pnc lc hint maxpos m stride ws bucket wp g ptn lev n cell1 next maxcell mode
    r15 r14 r13 r12 rbp rbx, offsets = A1's S_*; saved regs at 136..176), `frameR r` (slot f at
    `r - 184 + f.off`, 8 bytes each).
  - `items`/`Body P s fr` (s : St, fr : SF → Int): 0 nextelement slot `Owned 8 (r-192)`, 1 frame,
    2 `RetCell ra r`, 3 `ArgCells` (r+8 active ptr, r+16 code ptr, r+24 vM, r+32 vN, 8-byte cells),
    4 `Owned 4 pcode`, 5 lab, 6 ptn, 7 `cell 4 pnc numcells`, 8 count (n), 9 active (M words,
    values `wd`), 10 workset (M), 11 workperm (n), 12 bucket (n+2), 13 graph (M*n words), 14
    `NgPtrs` (the three block pointers at 0x4303a8/b8/c8), 15 `Other`. `BodyC` (= Body without
    item 0; `body_eq_C` rfl), `BodyF P s fr code` (*code = code).
  - Loads: `lab_load ptn_load nc_load count_load active_load ws_load wp_load bucket_load g_load
    ret_load act_arg_load code_arg_load ng_get args_get` (∃ F form; obtain BEFORE `sym`),
    `fr_load` (explicit frame: usable inside `sym`). Stores: `lab_store ptn_store nc_store
    count_store active_store ws_store wp_store bucket_store fr_store code_store` (state updates
    use Model's `upd`), and `fr_store'`/`slot_eq` for kstep's `rsp + ofInt k.toInt` address.
  - `FrFix t P fr` (constant slots: pnc m stride ws bucket wp g ptn lev n = `.toInt`/Nat casts,
    saved regs = t's), `FrFix.set` (writing a `SF.var` slot), `Loc s fr` (lc hint maxpos slots),
    `At t P s fr d` (rsp = r - 184, df, rom = t.rom, mem : Body, fix), `MapT P d` (r12 pl, r13 pp,
    r14 pcnt, r15 = level, rbp = n, all 64-bit), `MapT.congr`, `ModeRegs`/`MapN P sp fr d` (A1's
    Map N, `S_MODE` slot), `SpOk P sp`, `I32`, `Glob P s` (lab ∈ [0,n), ptn I32, ptn(n-1) ≤ level,
    numcells ∈ [0,n], hint, maxpos ∈ [0,n), active ⊆ [0,n): supplied by the composer/pure side),
    `Scr P s` (count/bucket/workperm I32, longcode < 2^31: each segment proves it of its output),
    `AtT t P s d := ∃ fr, At ∧ Loc ∧ MapT`, `body_locals` (rfl), `cellEnd_spec` (scan bounds).
- `Segs.lean`: model terms `initS`, `run_eq` (rfl), `split2Of`, `delS`, `ntWs`, `ntSp`, `ntS`,
  `pass_triv`, `pass_nt`; `CallSt` (state at nextelement's entry after a call), `Done` (after
  `ret`), `HInv` (suggested inner-head invariant); `tA k := t3Prog.toExecutable.addrOf k`; and
  the segment statements (all `Prop`s under `[WellFormedLayout t3Prog]`):

| Seg | from -> to (directive index) | owner |
|---|---|---|
| `SegPro` | kPush 9 -> kInit 39 (.Linit) | K1 |
| `SegInit` | kInit 39 -> kInitDone 59 (`build`) | K1 |
| `SegInitDone` | 59 -> kMain 64 | K1 **PROVED** (`InitDone.lean`, `seg_initDone`) |
| `SegStart` | 9 -> 64 (`initS`) | K1 |
| `SegHead` | kMain 64 -> kFinish 511 / kPicked 89 / call1 (`tA 79 + -16657`, `CallSt` ret 79) | main-loop agent |
| `SegRet1` | kRet1 79 -> 89 / call2 (`tA 85 + -16683`, `CallSt` ret 85, pos -1) | main-loop agent |
| `SegRet2` | kRet2 85 -> 89 / 511 | main-loop agent |
| `SegSplit2` | 89 -> kT 114 (split1 = split2) / kNt 219 | K1 |
| `SegTriv` | kT 114 -> 64 (`trivCells P.par (lab split1) (n+1) 0 0`) | trivial agent |
| `SegTCell` | kTCell 119 -> 64 (head, suggestion) | trivial agent |
| `SegNt` | kNt 219 -> 64 (`ntCells P.par (ntSp ..) (n+1) 0 0 (ntS ..)`) | nontrivial agent(s) |
| `SegNtW` | 219 -> kNCell 300 (workset, window, mode, Map N) | nontrivial agent |
| `SegNCell` | 300 -> kNDone 506 (head, suggestion) | nontrivial agent |
| `SegNDone` | 506 -> 64 | K1 |
| `SegFinish` | kFinish 511 -> ret (`Done` with code `cleanup (mash lc nc)`) | K1 |

Not stated: the guard (instructions 0..8, kOld 531); K0's toy `guard_spec` is the template
(the real guard's `movslq 32(%rsp)` is a 4-byte load from the 8-byte stack word).

Working pattern (see `InitDone.lean`, 7 s): obtain `∃ F` loads before `sym`; inside
`case h_mem => tactic => exact at_eq hX (by tsimp; rw [...])`, `case h_len => exact
Int.toBytes_length _ _`; after a load/store `simp only [Kraken.Effects.All_require_read_access
(or _write_access), Kraken.Effects.All]` then `tsimp`; frame loads/stores of an earlier store's
memory by nesting `fr_store' ... _` (unification fills the value), not `generalize`. For `rfl`
offsets pass `(k := 8)` explicitly to `fr_store'`.

## CHANGED: Glob.nc (and Glob.ptn, Glob.act removed), pass Segs (2026-12-13)

- `Glob.nc : 0 ≤ s.numcells ∧ s.numcells < 2 * P.n` (was `≤ P.n`). `Glob.ptn` is now
  `0 ≤ s.ptn i ∧ s.ptn i < 2^31` (`Glob.ptn32` gives `I32`); `Glob.act` REMOVED. Glob's fields
  are now exactly P2's `inv_glob` conjuncts (`PureInv.lean`). Whoever needs `split1 < n` after
  the pick (SegSplit2 takes `split1 < P.n` as a hypothesis) must get it from the pure side.
- 32-bit `*numcells`: `HInv.nc` is now just `0 ≤ s.numcells`; `SegTriv`, `SegTCell`, `SegNt`,
  `SegNCell` take `s'.numcells < 2 * P.n` for their result `s'` (numcells only grows inside a
  pass, so every intermediate value is < 2n < 2^31; the composer gets the bound from `inv_glob`
  at the next loop head). With n < 2^30, `numcells + 1 < 2^31` at every `incl`.
- Also proved: `SegNDone` (`Finish.lean`, `seg_nDone`).
- Pitfall: a frame-slot LOAD into a register (`mov disp(%rsp), %reg`) times out if
  `fr_load ha.mem .f` is elaborated inside `case h_mem` (kstep's goal has
  `Int.toBytes (match Width.W64 ..) ?v`); `have hf := fr_load ha.mem .f` BEFORE `sym`, then
  `refine at_eq hf ?_; tsimp; exact slot_eq ha.rsp .f rfl`. Stores are fine inline.

## Progress
- `Finish.lean` builds, no sorry: `seg_nDone : SegNDone`, `seg_finish : SegFinish` (+ `mash_bv`,
  `cleanup_bv`: the asm's MASH/CLEANUP in BitVec = Model's). Axioms: propext, Classical.choice,
  Quot.sound. State.lean gained `frF_load`, `retF_load` (final body), `slot_eq0` (offset-0 slot:
  kstep drops the `+ 0`).
- Pitfall: `rename_i` names after a multi-instruction `kstep N` don't line up with intuition;
  `set_option pp.deepTerms true` shows the let values; then `simp only [v...]` + `clear_value`.
- Prologue.lean builds, no sorry (~75 s): `seg_pro : SegPro`. Axioms: propext, Classical.choice,
  Quot.sound. Tips: `shl` → `rename_i cnt; cnt = 3` by zetaDelta simp then reduceIte (as Isautom);
  `xorl` → `rename_i vx _ vy _`, zetaDelta `BitVec.xor_self`. FrFix of a setF chain closes by
  `constructor <;> simp [setF, toInt_ofNat64 …, ha.*, h*]`.
- Init.lean builds, no sorry: `seg_init : SegInit`, `seg_start : SegStart` (imports Prologue,
  InitDone). Helpers `ini_scan_step`/`ini_scan` (the `.Linit_scan` ptn scan, by induction),
  `ini_cell` (`.Linit_cell` → `.Linit`), `ini_head`, `ini_loop` (induction on fuel). Axioms:
  propext, Classical.choice, Quot.sound.
- Split2.lean builds, no sorry: `seg_split2 : SegSplit2` (imports Init, Finish for `mash_bv`).
  Helpers `sp_del` (kPicked→97; the `shr %cl` count `split1 % 64` may be 0, so it case-splits and
  both branches call) `sp_del_b` (97→.Lsplit2, the `andq` store to `active`), `sp_scan_step`/
  `sp_scan` (the split2 ptn scan), `sp_mash` (.Lsplit2_done → kT/kNt). Axioms: propext,
  Classical.choice, Quot.sound.
- K1 TASK 2 COMPLETE: SegPro, SegInit, SegInitDone, SegStart, SegSplit2, SegNDone, SegFinish all
  proved (Prologue/Init/InitDone/Split2/Finish.lean), layout-generic, standard axioms only.
  Pitfall: after a memory-destination ALU op (`andq %rax,(%rdi)`) kstep leaves
  `All post (require_access …)`: `rw [Kraken.Effects.All_require_write_access]` then
  `change Eventually _ _ _` (simp/dsimp [Effects.All] make no progress there).
