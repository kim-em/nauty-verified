# Handoff: agent SS (track 3 sparse, candidate C1 = sparse iteration 2, `t3s_sortints`)

Branch `t3/ss` (worktree `~/track3-scratch/wt-ss`, based on opt/track3 8dfd8402 = 6041b73e + a
LEAD-HANDOFF edit). Scratch `~/track3-scratch/ss`. Nothing pushed.

## Done (steps 1 and 2)

- Design: `T3/lead/sp-iter2-design.md` (reference C, the argument for `SortintsC`, register map,
  blocks and invariants, measurements).
- Asm (commit 38795ca4): `T3/asm/t3s.s` gets `t3s_pad0` (0x40d990..0x40d9c0) and
  `t3s_sortints` (0x40d9c0..0x40daa9, 233 bytes). `T3/asm/nausparse.s` lines 5526/5533 become
  `call t3s_sortints`. The filler still ends at 0x410c85.
  - **Deviation from the brief:** the padding is `.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11`,
    not `.p2align 6`. `.p2align 6` raises t3s.o's section alignment to 64; the linker then
    moved F to 0x40d740 and grew the segment by 16 bytes. The `.p2align 4` after t3s_targetcell
    stays, so chunk070 is byte-identical to iteration 1's ([0x40d730, 0x40d990), 201 directives).
- ELF `c661b410353856f2ab58abb93c2b83ea66a3cdb8367c46f06ce31c4cb203d863` (`ss/b1/sparse`);
  dense is unchanged (`ef354d36…fb80`).
- Loaded bytes vs 9adfdb0e: F, plus the 8 rel32 bytes, plus e_shoff (file offset 0x28, 48→88,
  the section table moves because of the two new symbols):
  0x40bbdc..df `20 c4 ff ff` → `e0 1d 00 00` (call at 0x40bbdb, Calls `c1144`);
  0x40bbf8..fb `04 c4 ff ff` → `c4 1d 00 00` (call at 0x40bbf7, Calls `c1151`).
- Checks: the decoder check finds 0 disagreements (14197 instructions); outcheck 149/149;
  randtest_sp seed 1 400/400; a native unit test (`ss/ut`, 2M calls, with repeats and the
  fallback) passes.
- Counts vs 9adfdb0e, 3 rounds (`ss/counts1.json`): **cycles 1.089 total / 1.038 geomean**,
  instructions 1.040 / 1.017. The 1.02 bar is cleared.
- The L0 for this ELF is in `~/track3-scratch/ss/L0` (gen_dense, 74 chunks;
  chunk071 = t3s_pad0, chunk072 = t3s_sortints [0x40d9c0, 0x40daa9), 74 directives,
  chunk073 = t3s_free). Outside chunks 071-073 the only L0 change is in Code07 (chunk060's two
  call directives) plus the generated Chunks/File/Load/Program/Whole/Pieces tables.

## Step 3 (the proof): state

Files `P/Track4/Sp/Fn/T3Sortints/` (namespace `Track3.SpSortints`). All compile without sorry:
- `Model.lean` (pure). It has `offs B θ` (the set offsets below θ), `offs_succ`, `offs_gap`,
  `offs_prefix`, `offs_getElem_prefix`, `and_shl_eq_zero` (the asm's `test`), `getLsbD_or_shl`,
  `Rep base W B pre` with `rep_nil` and `set_step` (the set loop's step: the bit is set iff the
  value repeats; the `or` extends `Rep`), `offs_zero_word`, `offs_bit` and `word_clear` (the
  extraction's steps; the top bit `b` of the word, with `word = B j` masked below `c`),
  `bitmap_sorted` (**the written list `(offs B (64W)).map (base+·)` = `sortCells xs`**, given
  `Nodup`, the window and `Rep`), `offs_length`, `splice X start ys` with `splice_size/get/out/extract`.
- `Prog.lean`: `siProg`, the literal of chunk072. The bridge `chunk072_eq : chunk072 = siProg :=
  by decide` belongs in the wrapper, which needs the new L0.
- `Frame.lean`: `Par`, `Par.Ok` (= SortintsC's pre), `Body P Bv xv` (the bitmap `CellsAt 8 (r-512) Bv 64`,
  the array, the RetCell, `Owned 208 (r-720)`, `R`), `Fix`, `Done` (= Sortints.Done for P),
  `Old P tgt` (the fallback: pc = tgt, Fix, rsi unchanged, ∃ Bv, Body with `arrInt X`).
  The memory views are `body_of_entry`, `entry_of_body`, `ret_of_body`. The flags are
  `cf_sub32/64` and `zf_sub32/64`. Also `ld_entry` (an array cell from the entry memory),
  `zx_nat` (movl zero-extension), `x_addr`.
- `Small.lean`: **`small1_spec` proved** (k ≤ 1 → `Done`).
- WIP, not in the repo: `~/track3-scratch/ss/wip/Small2-part.lean`, the k = 2 path, with sorry. It
  gets through cmp/ja/jb, both loads (h_mem via `ld_entry` + `kaddr`) and cmp/jbe (flags named
  `hcf1/hzf1`). Still to do: split on `X[start] ≤ X[start+1]`. Sorted: `kstep 0; kstep 1` to
  ret, then `Done` with Z = X, proved like small1. Swapped: two stores (`Track3.Refine.CellsAt.store`
  in `Fn/T3Refine/StateLib.lean` gives the new memory; the stored values are `setWidth 32` of
  rdx/rax, so use `Track3.Refine.ofInt32_toInt`), ret, then Z = `splice X start [b, a]`. For
  that, `sortCells #[a,b] = #[b,a]` when b < a, from `sortCells_eq_fast` and `sortCellsFast`
  case 2, as `Sortints.post_small` does.

How to compile (no lake build needed): `~/track3-scratch/ss/lt/mk.sh <Module>` compiles one
T3Sortints module with `lean` against `~/track3-scratch/ss/olean`. That is a reflink copy of the
template's `build/lib/lean`, taken while the template was still rebuilding. Its Track4 modules
up to Sortints/KStep/T3Isautom/T3Refine are present. It writes the module's olean there, so
compile in import order (Prog, Model, Frame, Small). Recreate the copy from the finished
template before the final wrapper, or make a proper scratch project with `lead/mkscratch.sh`.

Kstep idioms that worked (see Small.lean):
- after `kstep 1` of a cmp: `rename_i v st0`, then `have hcf : st0.cf = decide … := by simp
  (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
  BitVec.setWidth_eq, <facts>, cf_sub32, BitVec.toNat_ofNat]` (+ `try (simp only
  [decide_eq_decide]; omega)`), then `clear_value st0 v`. After the jcc's kstep, use
  `simp only [hcf, hzf, …, ↓reduceIte]` (not `rw`: motive error).
- loads: `obtain ⟨F, h⟩ := ld_entry hm (i := …)`, then in `sym`: `kstep 1` / `case h_mem =>
  tactic => refine Track4.sep_at_eq h ?_; kaddr; rw [hrdi]; simp only [cellAddr, Nat.mul_add,
  BitVec.ofNat_add, BitVec.add_assoc]` (add `rfl` for disp 4) / `case h_len => exact
  Int.toBytes_length _ _`. The `require_access` that is left is consumed by the next `kstep`.
- ret: `kstep 0; kstep 1`, then `.done _ (.inl ⟨…⟩)` as in `small1_spec`.

## Remaining plan

1. Small2 (above).
2. `Big.lean`: the blocks in design §6. Each is a continuation lemma in T3Isautom's style
   (`Hid` continuations, `Eventually (step1 siProg.toExecutable) Q ⟨s, addrOf k⟩`), with loop
   invariants proved by induction on the loop measure:
   - `.Lsi_mm` (16..24), measure n − i: lo/hi = min/max of `X[start, start+i)`. The model needs
     `List.foldl min/max` lemmas: every v satisfies lo ≤ v ≤ hi.
   - window (25..31): base = lo − lo % 64 (`andq $-64` is `x &&& ~63`; prove
     `(x &&& -64#64).toNat = x.toNat - x.toNat % 64`), `jA` to 72 when `(hi-base)/64 > 63`.
   - `.Lsi_z` (32..36): `B j = 0` for j < c (64-bit stores into `CellsAt 8 (r-512)` via
     `CellsAt.store`; address `r + (-512) + 8c`).
   - `.Lsi_s` (38..50): `Rep base W B (xs.take i)` and `(xs.take i).Nodup`. The step is
     `set_step` + `and_shl_eq_zero` for the `test`; `jne` goes to 72 (Old). `shlq %cl`: the
     count is `cl & 63` = `(v - base) % 64`, as in T3Isautom/Bit.lean's `hcnt` (count 0 is a
     separate `if` in Kraken's semantics; split as `bsr_spec` does). `orq` to memory is a
     read-modify-write on the 8-byte cell.
   - `.Lsi_w` / `.Lsi_b` / `.Lsi_wn` (52..71): invariant `i = (offs B θ).length` and
     `∀ q, i ≤ q < k → x[start+q] = base + (offs B (64W))[q]!`. θ = 64d at `.Lsi_w`, and
     θ = 64(d−1)+c at `.Lsi_b` with `word` = B(d−1) masked below c (`word_clear` form). bsr:
     reuse `Track3.Isautom.bsr_toNat`, `getMsbD_clz`, `getMsbD_lt_clz` (PureBits.lean). The top
     bit is `63 − clz word`; convert with `BitVec.getMsbD_eq_getLsbD`. `offs_bit` peels one
     element, `offs_zero_word` an empty word. At d = 0: i = 0. Then `bitmap_sorted` +
     `offs_length` + `splice_extract` give `Done` with Z = `splice X start ((offs B (64W)).map (base+·))`.
   - `.Lsi_old` (72..73): `kstep 1`, pc = `addrOf 74 + -23209`, `Old`.
3. `Spec.lean` (needs the new L0 in a scratch project): `chunk072_eq`, the entry
   `addrOf 0 = 0x40d9c0` and `addrOf 74 + -23209 = 0x408000` (as T3Targetcell's
   `t3tc_entry`/`t3tc_old`, `letI := chunk072_layout; decide`), then **`t3s_sortints_spec :
   SortintsC (Int64.ofInt 0x40d9c0) p X start len R ra`** with `ProcSpec`. Done → post. Old →
   `lift` into `Track4.Sp.Fn.Sortints.sortints_spec` at `sortintsA` (pre: `entry_of_body` +
   EntryAligned/df from Fix; post: Ret relative to the fallback state equals Ret relative to
   P.t, since rsp and the saved registers agree, as in `TPost.agree`).

## Call-site edits the lead must make (not done; RefineSg files untouched)

- `Sp/Fn/RefineSg/Calls.lean` (generated, from the new L0): `c1144 : (A 1145 + 7648).toBitVec =
  0x40d9c0#64`, `c1151 : (A 1152 + 7620).toBitVec = 0x40d9c0#64` (were −15328 / −15356 and
  0x408000).
- A new address, e.g. `abbrev t3sSortintsA : Int := 0x40d9c0` in `SortStmt.lean`. `sortintsA`
  must stay 0x408000, because the old routine's proof and the fallback use it.
- `TrivF.lean` 66-67, 80, 183, 252, 257: `-15328` → `7648`, `sortintsA` → `t3sSortintsA`.
- `NtHitC.lean` 50-53, 64: `sortints_bv` → `(Int64.ofInt t3sSortintsA).toBitVec = 0x40d9c0#64`,
  `tS1151` with `7620`. `NtFront.lean` 66/72 and `NtHitB.lean` 75: `-15356` → `7620`.
- `Callees.lean` line 31: `SortintsC (Int64.ofInt t3sSortintsA) …`. `RefineSg.lean` line 34:
  `Track3.SpSortints.t3s_sortints_spec p X s l R ra`.

## Pitfalls seen

- `.p2align` in t3s.s moves F (see above).
- `cf_sub` cannot be stated for a general width w (omega does not handle `2^w`); use the
  32- and 64-bit copies.
- `simp … at *` does not reach let-bound values; prove facts about them with `zetaDelta`.
- No interim report was sent: the lead's agent name was not known (only main and L*/N* are
  listed), and the brief forbids messaging main.


## SS2 update (2026-12-14)

Commits on t3/ss: 9138fd62 (Small2), then Inv + Mm. All compile without sorry (`ss/lt/mk.sh`,
order Prog, Model, Frame, Small, Small2, Inv, Mm).
- `Small2.lean`: **`small2_spec (P) (hok : P.Ok) (hl : P.len = 2) (tgt)` : Eventually … (Done P ∨ Old P tgt)
  from `addrOf 0`.** Helpers: `rot3/rot3'/rot3_ex` (frame rotation), `store_eq'`, `val32`,
  `upd2_splice`, `extract2`, `sort2_le`, `sort2_gt`.
- `Inv.lean`: `Hid`, `x P q = X[start+q]!`, `xs P`, `Base P` (the bounds), block states `SOld`,
  `SM i lo hi`, `Win base W` (pure), `SZ base W c Bv`, `SS base W B i Bv`, `Wr`, `Final`,
  `SX base W B d i Bv xv`, `SB base W B d i c word Bv xv`; memory views `body_rot/unrot`, `ld_x`,
  `ld_w`, `st_x`, `st_w`.
- `Mm.lean`: **`big_entry`** (0..15, 3 ≤ len → `SM 1 x0 x0` at 16), **`mm_step`** (one round
  16..24, continuations to 16 / 25 with `min/max`). Helpers `r8_val`, `idx_addr`, `inc64`.

Remaining: window (25..31) + `old_spec` (72..73), zero loop, set loop, extraction loops,
the inductions, and the `Spec.lean` wrapper (plan unchanged, above).
Idioms found: after a load the next `kstep` names values as `v✝ status✝`: `rename_i v st`;
`add` gives `rename_i v st`; cmov values via `split` + `Nat.min_eq_*`. omega does not see through
the `x` abbrev: `simp only [x] at *` first. Avoid `bv_decide` (axiom ofReduceBool).
For `lo &&& -64`: plan was an ext proof of `x &&& -64#64 = (x >>> 6) <<< 6` (bits by `decide`
over `Fin 64`), then toNat.
