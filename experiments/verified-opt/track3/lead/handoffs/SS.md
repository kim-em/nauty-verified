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


## SS3 update (2026-12-14)

Commits on t3/ss (after 9ced5a6d): 579a6eb7 Win, e80d2961 Zs, 4804929e Ss, 9264afe4 ExtPure+Ew,
4e9b22fe/20583692/d061ec8d Eb, 6ea1af8c Ewn, f3a74f41 Loops, then this handoff (with Ss.lean
minus `setB`). All files compile without sorry with `ss/lt/mk.sh` (import order: Prog Model Frame
Small Small2 Inv Mm Win Zs Ss ExtPure Ew Eb Ewn Loops). No bv_decide anywhere: `andq $-64` is
`and_m64` (an ext proof plus `decide` over `Fin 64`).

Proved (all `[WellFormedLayout siProg]`, Eventually-continuation style, `Hid` continuations):
- `Win.lean`: `win_spec` (25..31): `SM P P.len lo hi` → `SOld` at 72, or
  `Win P base W` + `SZ P base W 0 Bv` at 32, with `base = lo - lo % 64` and
  `W = (hi - base) / 64 + 1`. `old_spec` (72..73): `SOld` → `Old P (addrOf 74 + -23209)`.
- `Zs.lean`: `z_step` (32..37): `SZ c` → `SZ (c+1) (upd Bv c 0)` at 32, or
  `SS base W (fun _ => 0#64) 0 Bv'` at 38. `w_addr`: the bitmap address `rsp + 8c - 512`.
- `Ss.lean`: structure `ST` (= SS + `rdx = w`, `r9 = 1 <<< r`); `s_load` (38..44): `SS` → `ST` at 45;
  `s_test` (45..46): `ST` → `SOld` at 72 (bit set), or `ST` at 47 + `getLsbD = false`.
  Also `xs_take_succ`, `xs_take_len`, `nodup_snoc`.
- `ExtPure.lean`: `top_bit`, `offs_len_mono`, `xs_toArray`, `off_val`, `outL`, `final_arr`
  (`arrInt (splice X start (outL base W B)) = xv` given Wr at i = 0), `final_extract` (= sortCells).
- `Ew.lean`: `w_load` (52..58): `SX d i` with `i = |offs B (64 d)|` → `SX` at 68 (empty word) or
  `SB … d i 64 (B (d-1))` at 59.
- `Eb.lean`: structure `SC` (state at 65/66, the r10 value as a parameter); `bit_facts`;
  `b_store` (59..64), `b_shl` (65), `b_next` (66..67: `SB … (i-1) b word'` at 59, or `SX` at 68
  with `i - 1 = |offs B (64 (d-1))|`).
- `Ewn.lean`: `wn_step` (68..71): `SX d i` with `i = |offs B (64(d-1))|` → `SX (d-1)` at 52, or
  `ret` and **`Done P`**, with `Z = splice X start (outL base W B)`.
- `Loops.lean`: `mm_loop`, `z_loop`, `b_loop` (strong induction on c), `w_loop` (induction on d;
  from `SX d i` at 52, given `Final` and `i = |offs B (64 d)|`, gives `Done`).

**Blocker: `s_or` (47..51, `orq %r9, -512(%rsp,%rdx,8)`)** WIP is in
`~/track3-scratch/ss/wip/So-wip.lean`, a complete proof script with `setB`/`setBv`. It elaborates
with no errors, but the kernel reports `(kernel) deep recursion detected` at the first `sym`. The
error is in kstep's own term for that read-modify-write: it is still there when both `h_mem`
proofs are `sorry`, and with `--tstack=262144`, `ulimit -s unlimited` or `maxRecDepth 2000000`.
Without generalizing the or value (`generalize hnv`), even a `sorry` right after the step hits
the elaborator's max recursion. The NcRelinkAct idiom (`kstep 1; kstep 0; kstep 0`) does not help.
The same address in a plain load (`s_test`, `testq`) and in a plain store (`z_step`) is fine, and a
base-only RMW (`orq %rax,(%rdx)`, T3Refine/NcRelinkAct) is fine. So the suspect is RMW + SIB + disp.
The lead allows an asm change (message of 2026-12-14). For example, `leaq -512(%rsp,%rdx,8), %rcx`
(rcx is dead after the shl), then `testq %r9,(%rcx); jne; orq %r9,(%rcx)`. That adds one
directive, so every `addrOf k` with k ≥ 45 moves by +1, and the jmp displacement changes (lea 8 +
3 + 3 bytes vs 8 + 8). Rebuild, decoder check, outcheck, randtest, counts vs 9adfdb0e, regenerate
Prog.lean/L0, then renumber Ss/So/Ew/Eb/Ewn/Win/Loops. These are mechanical edits, but every
file needs recompiling. Test first that a `(%rcx)` RMW goes through kstep (a 1-instruction probe).

Remaining after s_or:
1. `s_loop` (induction on len − i, chaining s_load, s_test, s_or; exits SOld / Final + `SX W len`).
2. Top `t3s_body : P.Ok → Eventually … (Done P ∨ Old P (addrOf 74 + -23209)) ⟨P.t, addrOf 0⟩`:
   cases len ≤ 1 (small1_spec), = 2 (small2_spec), ≥ 3: big_entry → mm_loop (i = 1 < len) →
   win_spec → old_spec | z_loop (c = 0, W − 0) → s_loop → old_spec | w_loop (d = W,
   i = len = |offs B (64W)| by `offs_length`). `Base P` comes from `P.Ok` (fields match).
3. Spec.lean (plan unchanged, see above).
Pitfalls: `omega` after `simp [toNat_sub, toNat_ofNat]` with `2^64 - 1 % 2^64` once gave kernel
deep recursion (use explicit `Nat.mod_eq_of_lt`/`Nat.add_mod_right` rewrites or bv_omega). After
`kstep` of a shift-by-imm, collapse `ofNat (ofNat x).toNat` with
`simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]` before rewriting the value. The python
`str.replace` I used for edits replaces every occurrence (it once duplicated a proof tail).


## SS4 update (2026-12-14): proof complete

**The SIB RMW blocker and the asm change.** I tested the RMW in a 2-instruction scratch program
(`~/track3-scratch/ss4/probe*.lean`). `orq %r9,(%rcx)` passes the kernel.
`orq %r9,-512(%rsp,%rdx,8)` reproduces the kernel's "deep recursion". Even a `sorry` placed right
after the read step hits the elaborator's max recursion, so a `generalize` after the step cannot
help. The set loop is now:
`leaq -512(%rsp,%rdx,8), %rcx; testq %r9,(%rcx); jne .Lsi_old; orq %r9,(%rcx)`.
- t3s_sortints is [0x40d9c0, 0x40daa7) (231 bytes), 75 directives. The fallback is at 74,
  `jmp` rel -23207 = `addrOf 75 + -23207`.
- New sparse ELF `350e707b834fd5317ad80a0fb6069954f04c8d4c9a373eda919dd8055f6aaa50`
  (`~/track3-scratch/ss4/b2/sparse`); dense is unchanged (`ef354d36…`).
- Decoder check: 0 disagreements (14198 instructions). outcheck 149/149. randtest_sp seed 1 400/400.
- Byte diff:
  - vs 9adfdb0e: only F, the 8 rel32 bytes and e_shoff;
  - vs c661b410: nothing outside F;
  - layout-sparse vs iteration 1 (ss/b0): only F and the two rel32 ranges.
- Counts vs 9adfdb0e, 3 rounds (`ss4/counts2.json`): cycles 1.088 total / 1.038 geomean;
  instructions 1.040 / 1.016.

**L0.** `~/track3-scratch/ss4/L0` (gen_dense --name Sparse, 74 chunks, 10 groups) is copied
into `P/Track4/Sparse/` on t3/ss. Only the generated files are replaced; `Transfer.lean` is unchanged.
RefineSg's call-site edits (see above; `c1144`/`c1151` with +7648/+7620) are still the lead's.
Nothing under RefineSg was built against the new L0.

**Indices.** Every `addrOf k` with k ≥ 45 is now k + 1:
- 45 `leaq`, 46/47 test/jne, 48..52 or/add/cmp/jb/mov;
- 53 `.Lsi_w`, 60 `.Lsi_b`, 69 `.Lsi_wn`, 72 `ret`, 73 `.Lsi_old`.

**Files (all without sorry).** Build with lake in the scratch project `~/track3-scratch/ss4p`:
`lake build Track4.Sp.Fn.T3Sortints.Spec`. Its Track4 srcDir points at wt-ss.
- `Ss.lean`: `SL` (at 45, the old `ST`); `ST extends SL` adds `rcx = cellAddr 8 (r-512) w`;
  `s_lea` (45 → 46). `s_test` now covers 46..47.
- `So.lean`: `s_or` (48..52), with `setB` and `setBv`.
- `Top.lean`: `base_of_ok`, `xs_in`, `xs_length`, `s_loop`, and **`t3s_body`**.
  The cases are len ≤ 1, = 2 and ≥ 3.
- `Spec.lean`:
  - `chunk072_eq` (decide), `t3s_entry`, `t3s_old`, `body_of_eq`, `t3s_image`, `old_pre`, `old_post`;
  - **`t3s_sortints_spec : SortintsC (Int64.ofInt 0x40d9c0) p X start len R ra`**. The fallback
    goes through `Track4.lift` + `ProcSpec.call` into `Track4.Sp.Fn.Sortints.sortints_spec`
    at `sortintsA`.
  - `#print axioms`: propext, Classical.choice, Quot.sound (also for `t3s_body`).

## SS5 update (2026-12-14): call sites switched, full sparse build green

- `8ea62e8b` merges opt/track3 (42bc370b); it had no conflicts, and the L0 stays 350e707b's. A fresh
  `build.sh` (`~/track3-scratch/ss5/b`) gives sparse 350e707b and dense ef354d36. `gen_dense --name Sparse` of it
  (`ss5/L0`) is identical to `P/Track4/Sparse` (apart from the hand-written `Transfer.lean`).
- `e2426834`: the call-site edits listed above. The generated `RefineSg/Prog.lean` (the two
  `call` rel32s, 7648/7620) also needed editing to match chunk060. `t3sSortintsA = 0x40d9c0` is
  in `SortStmt.lean`. `RefineSg.lean` uses `Track3.SpSortints.t3s_sortints_spec`.
  `Final/*`, `Statement.lean`, `SortintsC` and `RefineSgC` are unchanged (Final/Sparse's own
  `SortintsSpec` at `sortintsA` is still discharged by `Sortints.sortints_spec`, and its
  `hrefine` argument is `fun _ _ _ => sparse_refine_sg_spec`).
- `abe66fd6`: `receipt.json` (= build.json of 350e707b), `layout-sparse-iter2.txt` (build.sh's
  layout-sparse.txt plus the two rel32 edits, checked against the ELFs), TRUST.md sparse row 2,
  and `lead/sp-iter2-design.md` updated.
- `lake build Track4.Track3.Sparse` in ss4p: `~/track3-scratch/ss5/lake-sparse-1.log` ends with `EXIT 0`, with no sorry.
  `#print axioms Track3.sparse_elf_correct`: propext, Classical.choice, Quot.sound
  (`ss5/ax.log`). `lake build Track4.Final.Dense`: `ss5/lake-dense-1.log` ends with `EXIT 0`; it was a no-op (all Replayed).
- Left for the lead: `check_trust.sh --sparse` on opt/track3 after the merge.
