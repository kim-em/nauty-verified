# KD: `SegA`, `SegRet`, `StartsOk` for `t3_targetcell`

Status: DONE (2026-12-13). No `sorry`, no `native_decide`. `#print axioms` for all three shows
only [propext, Classical.choice, Quot.sound]. All statements proved exactly as stated, with no
corrected versions. I checked that the three plug into `seg_fast_of`: a scratch `example`
applying `seg_fast_of startsOk_ok _ _ _ _ _ _ _ _ segA_ok segRet_ok` elaborates.

Scratch: `~/track3-scratch/kd` (`lake build Track4.Fn.T3Targetcell.{SegA,SegRet,StartsOk}`;
each builds in about a minute once the Segs oleans exist). Axiom check: `~/track3-scratch/kd/ax_all.lean`.

## Files (all new, in `P/Track4/Fn/T3Targetcell/`, namespace `Track3.Targetcell`)

| file | imports | public theorem |
|---|---|---|
| `SegA.lean` | `T3Targetcell.Segs` | `segA_ok : SegA` (`[WellFormedLayout t3tcProg]`) |
| `SegRet.lean` | `T3Targetcell.Segs` | `segRet_ok : SegRet` (`[WellFormedLayout t3tcProg]`) |
| `StartsOk.lean` | `T3Targetcell.Fast` (which imports only Segs: Tier-A clean) | `startsOk_ok : StartsOk` |

Every helper is `private`. Lemmas used from `T3Refine.StateLib`: `at_eq cond_g64 cond_ge64
toInt_ofNat64 idx_addrK ofNat64_add_one ofInt_ofBytes_toBytes toInt_sx32`. Nothing is imported
from other block agents' files (e.g. SegWLib), so this work does not depend on theirs.

## Proof structure
- SegA: `a_init` (kA0 to kA, `MapA P nnt 1 0 (bucket 0)`), `a_step` (i < nnt: one iteration;
  the cmovg condition is `decide (bucket i > best)` through `cond_g64`), `a_exit` (i ≥ nnt: jge to
  kAdone), `a_loop` (induction on the fuel, invariant `ABnd`: 1 ≤ i ≤ nnt, v1 < nnt,
  0 ≤ best < 2^31, 2 nnt ≤ n, every bucket in [0, 2^31)), `a_done` (kAdone to kRet:
  `movq T_WP; movl (rcx,rax,4)`). Pure: `argmax_lt` (the result is < nnt, so the load is in
  bounds and `RInv.wpS` gives `workperm[v1] ≥ 0`), `argmax_stop`.
- SegRet: the T3Refine `seg_finish` epilogue pattern (`fr_load` for the six saved slots,
  `ret_load`); `Done.mem` is `⟨s, fr, ha.mem⟩`.
- StartsOk: proved directly on `Model.starts`/`cellEnd` (not through the Hex-level `nnt_le`, which
  needs `PHyp`/arrays that `StartsOk`'s `Fx`-only hypothesis does not give). `cellEnd_facts`:
  the result j' satisfies j ≤ j', ptn[j'] ≤ level, and ptn > level on [j, j'). `starts_inv`:
  2·nnt ≤ i ≤ n and the starts' facts are preserved. A start i has cell end j with i < j < n,
  because ptn[i] > level and `Fx.ptnLast`, so the next position j + 1 ≥ i + 2.

## Pitfalls
- RInv's `s.bucket v ≤ v2` (the Nat-to-Int cast) did not combine with omega's other `↑nnt` atom:
  omega treated them as different atoms. Fix: `Int.lt_of_le_of_lt h (by exact_mod_cast (show nnt < 2^31 by omega))`.
- `sx_ofInt32` (private: `(ofInt 32 y).signExtend 64 = ofInt 64 y` for y in [-2^31, 2^31)) needs
  `(y := …)` given explicitly inside `simp only [...]`, or it leaves an unassigned metavariable.
- `Eventually` chaining: `rw [← hpc] at <the next lemma>` (not in the goal), as in SegW2.
