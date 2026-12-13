# KB: `t3_targetcell` rows loop segments (SegRhead, SegP, SegRstore, SegR)

Status: FINAL (2026-12-13). All four proved, statements exactly as in `Segs.lean` (no corrected
statements needed). No sorry, no native_decide; `#print axioms` of each:
`[propext, Classical.choice, Quot.sound]`.

- `segRhead_ok : SegRhead`        (SegRhead.lean)
- `segP_ok : SegP`                (SegP.lean)
- `segRstore_ok : SegRstore`      (SegRstore.lean)
- `segR_of (hW1 : SegW1) (hW2 : SegW2) (hW3 : SegW3) (hW4 : SegW4) : SegR`   (SegR.lean)

All under `variable [WellFormedLayout t3tcProg]`, namespace `Track3.Targetcell`.

Scratch `~/track3-scratch/kb` (srcDir = worktree P; nothing outside my files changed).
`cd ~/track3-scratch/kb && lake build Track4.Fn.T3Targetcell.SegR` builds everything (each module
seconds; the whole chain < 2 min). Axiom check: `lake env lean x/ax3.lean`.

## Files (all `P/Track4/Fn/T3Targetcell/`, Tier A, import only `Segs` and each other)

Import chain: `Segs <- SegRLib <- SegRheadA <- {SegRhead, SegPA <- SegP}`, `SegRLib <- SegRstore`,
`Segs <- SegRPure`, `SegR` imports SegRhead, SegP, SegRstore, SegRPure.

- `SegRLib.lean`: value helpers `rb_low32 rb_sx rb_sxN rb_ofInt8 rb_mul rb_add rb_succ rb_ushr6
  rb_bit rb_addr4` (copies of iteration-1 helpers: `T3Refine.State`/`MainLib`/`NcCountLib` are not
  importable at this tier), `At.kbCongr`, `MapR.kbCongr`.
- `SegRheadA.lean`: `rh_head` (kR -> kA0, or directive 107 with `MapWc P st v2`), `rh_w`
  (kW 139 -> kW1), `KbRP2`/`KbRP3` + `rh_p1`/`rh_p2`/`rh_p3` (pair setup, directives 109/113/118
  -> kP), `rb_lea8`, `rh_cmp` (107: `ptn[s+1] > level` -> kP | kW1).
- `SegRhead.lean`: `segRhead_ok`.
- `SegRstore.lean`: `segRstore_ok`.
- `SegPA.lean`: `kbPd P r a b` (the row's d as a Nat), `rb_addrS rb_addrG rb_dval rb_add32`,
  `kbp_body1` (kP -> 133, `rax = d`), `kbp_body2` (133 -> kP with v1+1 | kRstore).
- `SegP.lean`: `kb_pairRow_stop`, `kbPd_eq`, `kbPd_le`, `kbp_iter`, `kbp_loop` (induction on
  `pairRow`'s fuel; invariant: `0 ≤ bucket[v] ≤ v2` for `v1 ≤ v < v2`), `kb_rinv_wp2`
  (cached vertices `workperm[nnt+v] ∈ [0,n)` from `RInv.wpC` + `Fx.lab`), `segP_ok`.
- `SegRPure.lean` (pure): `KbRowB` (a row bumps each count by 0/1 once, its count is in
  `[c2, c2 + (v2 - v1)]`), `kb_pairRow_bounds`, `kb_winRow_bounds`, `kb_wRange_bounds`
  (`lo ≤ hi < m`, from `Fx.lab`, `n ≤ 64 m`, `ptn[n-1] ≤ level`), `kb_rinv_step`
  (`RInv P nnt v2 s -> RInv P nnt (v2+1) s'`).
- `SegR.lean`: `kb_rinv_st`, `kb_lab_lt`, `kbRowSt`/`kbPairR`/`kbWinR` (abbrevs for the model's
  row results), `r_pair` (P then R_store), `r_win` (W1, W2, W3, W4 then R_store; uses the W
  hypotheses with fuels `P.n`, `hi + 1 - lo`, `P.n`, `v2`), `segR_of` (induction on `rows`' fuel
  generalizing `s d v2`).

(`SegRet.lean` in the same directory matches `SegR*` but is NOT mine.)

## Notes for the composer / KC
- `r_win` applies KC's segments exactly as stated in `Segs.lean`: `SegW1 … P.n st v2 st w0 w0
  lo hi`, `SegW2 … (hi + 1 - lo) st v2 lo lo hi`, `SegW3 … P.n nnt st v2 st lo hi ws`,
  `SegW4 … v2 nnt lo hi v2 0 0 r.1 r.2` with `RInv P nnt v2 { s with ws := ws }` (RInv does not
  mention `ws`). If KC changes a W statement, only `r_win` needs adapting.
- RInv maintenance needs nothing from TM's PureFacts (they are about `Pure.RInv`, a different
  invariant); the bucket bound comes from `KbRowB` directly.

## Pitfalls found (Kraken, this routine)
- `shrq %cl`: kstep leaves `if count == 0 … else undefined af => if count < 64 then if count == 1
  …` with different status flags per branch. End the lemma there: prove `count = c % 64`
  (`Nat.and_two_pow_sub_one_eq_mod`), then `split` and close every branch with ONE continuation
  lemma taking register facts as a structure (`KbRP2`, `KbRP3`) and `At` via `At.kbCongr`.
- `shrq $6`: `rename_i cnt; have : cnt = 6 := rfl; clear_value cnt; subst`, then simp with
  `Nat.reduceBEq, Nat.reduceLT, ↓reduceIte, Kraken.Effects.All` and `intro af`.
- `addl %eax, mem` (read-modify-write): `kstep 1` (read, `h_mem`), then `kstep 0` (write,
  `h_mem` again), as track 3's `nc_bump`.
- `setne` + `movzbl` + `xorl`: the 32-bit value is closed by `rb_dval` (cases on the two Bools
  after `setWidth_replaceLow`).
- Multi-line `{ s with bucket := upd … \n (…) }` fails to parse ("expected '}'"): parenthesise
  the field value or use an abbrev.
- omega treats `↑v2` from a binder and from a cast it made itself as different atoms: derive
  Int bounds with `Int.ofNat_lt.mpr` first; `Int.toNat_lt h0` for `x.toNat < n`.
- `{ d with status := sf }` is not accepted where `MapWc P … d` is expected via `exact hc`;
  rebuild the structure field by field.
- `induction k generalizing v2 s d` orders the IH's arguments in context order (`s d v2`).
