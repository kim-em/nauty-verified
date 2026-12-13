# KC: t3_targetcell window segments SegW1..SegW5

## STATUS: DONE (2026-12-13). All five proved, statements exactly as in `Segs.lean` (unchanged)

| theorem | statement | file |
|---|---|---|
| `Track3.Targetcell.segW1_ok : SegW1` | kW1 -> kW2, `wRange` | `SegW1.lean` |
| `Track3.Targetcell.segW2_ok : SegW2` | kW2 -> kW3, `wClear` | `SegW2.lean` |
| `Track3.Targetcell.segW3_ok : SegW3` | kW3 -> kW4, `wFill` | `SegW3.lean` |
| `Track3.Targetcell.segW4_ok : SegW4` | kW4 -> kRstore, `winRow` (uses `segW5_ok`) | `SegW4.lean` |
| `Track3.Targetcell.segW5_ok : SegW5` | kW5 -> kW5x, `winWords` | `SegW5.lean` |

No corrected statements: none was needed. No sorry, no native_decide, no bv_decide.
`#print axioms` of each of the five: `[propext, Classical.choice, Quot.sound]`.

Build: scratch `~/track3-scratch/kc`,
`lake build Track4.Fn.T3Targetcell.SegW1 Track4.Fn.T3Targetcell.SegW2 Track4.Fn.T3Targetcell.SegW3 Track4.Fn.T3Targetcell.SegW4`
(SegW4 imports SegW5). Each module 2-7 s; the axiom check is `~/track3-scratch/kc/Check.lean`
(`lake env lean Check.lean`).

## Files (all `P/Track4/Fn/T3Targetcell/`, namespace `Track3.Targetcell`, Tier A)
Imports: `SegWLib <- Segs`; `SegW1, SegW2, SegW3, SegW5 <- SegWLib`; `SegW4 <- SegW5`.
Nothing else (only the interface chain State/Model/Prog/StateLib/PlumbDefs via Segs).
- `SegWLib.lean`: public helpers `At.kcCongr`, `MapWc.kcCongr`, `MapW4.kcCongr` (a step that
  leaves a structure's registers keeps it), `kcw_sx_nat` (movslq of an `int` in `[0, 2^31)`),
  `kcw_ushr6`, `kcw_ws_val`. Everything else in the SegW files is `private` except the five
  `segW*_ok`.
- `SegW1.lean`: `w1lo`/`w1hi` (the cmov results), `w1_body` (one do-while iteration, disjunctive
  post: back at kW1 with `MapW1 (j+1)` or at kW2 with `MapW2`), `wRange_succ` (rfl), `w1_loop`.
- `SegW2.lean`: `w2_exit`, `w2_step`, `wClear_stop`, `w2_loop`.
- `SegW3.lean`: `W3Post`, `w3_or` (index 168 `shrq $6,%rcx` .. end of iteration, incl. the exit
  to kW4: T_WPC, T_M loads, `xor ecx`), `w3_body` (movslq, movabs, `shr %cl` branches),
  `wFill_succ` (rfl), `w3_loop`.
- `SegW5.lean`: `w5_xor` (`t ^ (g & t) = t & ~g`, own copy, not importing PureFacts),
  `w5_body`, `winWords_succ/stop`, `w5_loop`.
- `SegW4.lean`: `w4_head` (kW4 -> kW5: `gp = g + 8 m r`, `w = lo`, `s1 = s2 = 0`),
  `wD` (the increment), `w4_tail` (kW5x -> kW4 | kRstore: setne/setne/and, 32-bit RMW add to
  `bucket[v1]`, `rdx += rax`), `winRow_succ/stop`, `w4_loop` (invariant: bucket generalised,
  `0 <= bk v <= v2` for `v1 <= v < v2`), `segW4_ok` (gets `r < n` per row from `RInv.wpS/wpC`
  and `Fx.lab`; the bucket bound from `RInv.bk`).

## Notes for KB (SegR composition)
- `SegW4` uses from `RInv` only `nnt2`, `wpS`, `wpC`, `bk`; `FrNnt` is unused in W4 (MapW4
  carries `r11`), used in W3 (T_WPC load).
- `SegW1` needs `j + 1 < n`, `lo ≤ hi < M` at entry (from `SegRhead`: `j = s`, `s + 1 < n` by
  `RInv.wpS`, `lo = hi = lab[s]/64 < M`). `SegW2` is entered with `w = lo'` (post of W1), `k =
  hi' + 1 - lo'`, so `wClear hi' (hi' + 1 - lo') lo' s.ws` exactly as in `rows`. `SegW3` with
  `j = st` (`st < n`), `k = P.n`. `SegW4` with `v1 = 0`, `c2 = 0`, `k = v2`.

## Pitfalls found (new)
- `simp only [hc, hpt, ...]` on the jcc goal also rewrites the post (`P.ptn j > level` in the
  post becomes `True`/drops a disjunct): use `have hd : decide (..) = true := decide_eq_true hpt`
  and `simp only [hc, hd, ↓reduceIte]`.
- `inc` sets flags: after `kstep` over `inc`, `rename_i v _` (value, then status).
- `lea` introduces no let: prove its register value in the final structure (`?_`, `tsimp`,
  `rw [hm.rsi, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]`).
- A register field given as `rfl` can fail on `have v := {toBitVec := ofNat (ofNat x).toNat}`;
  use `?_` and `simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv]; rfl`.
- `cmovcc` gives `if decide(..) = true then new else old` (after `hc`); `setcc` gives
  `old.replaceLow (ofNat 8 b.toNat)`; with `old` = `xor`-zeroed register this is
  `(0#64).replaceLow ..` or `(setWidth 64 0#32).replaceLow ..`: `cases b <;> rfl`.
- `imul r64, r64` gives `ofNat a * ofNat b` (after simp); `toNat_mul` + `Nat.mul_mod`.
- 32-bit RMW `addl %eax, (mem)` stores `(setWidth 32 rax + ofInt 32 old).toInt`: `w_bump`.
- In a composition, the continuation's goal is `Eventually _ _ st` (a variable state): state the
  next lemma as `have e := ...; rw [← hpc] at e` and use it in `eventually_trans`.
- omega and casts: `(r : Int) < 2^31`, `(v2 : Int) < 2^30` must be derived with `exact_mod_cast`
  first (omega treats the cast atoms separately here).
