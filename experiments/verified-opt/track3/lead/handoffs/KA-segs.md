# KA: t3_targetcell segments H, Hno, F, Pro, Sscan, S, Sdone, I — DONE

All eight are proved. Seven match `Segs.lean` exactly. **`SegSdone` is false as stated.** It is
proved under a new name, `SegSdone'`, with one extra hypothesis (see "Corrected statement" below).
There is no sorry or native_decide. `#print axioms` on every theorem below gives
[propext, Classical.choice, Quot.sound]. Nothing under P was edited apart from the new files.

## Build
Scratch project: `~/track3-scratch/ka`. Build the files with
`lake build Track4.Fn.T3Targetcell.{SegH,SegF,SegSPro,SegS,SegSdone,SegI}`
(about 21 s wall time; the slowest file is 20 s). The axiom check is `~/track3-scratch/ka/t/Ax.lean`.

## Files (P/Track4/Fn/T3Targetcell/, Tier A)
All files are in namespace Track3.Targetcell and import only `Segs` (and through it State, Model
and T3Refine.StateLib/PlumbDefs).

| file | imports | proves |
|---|---|---|
| SegHLib.lean | Segs | shared helpers (see below) |
| SegH.lean | SegHLib | `segH_ok : SegH`, `segHno_ok : SegHno` |
| SegF.lean | SegHLib | `segF_ok : SegF` |
| SegSPro.lean | SegHLib | `segPro_ok : SegPro` (named SegS* because of the allowed file prefixes) |
| SegSscan.lean | SegHLib | `segSscan_ok : SegSscan` |
| SegS.lean | SegSscan | `segS_ok : SegS`, `def SegS'`, `segS'_ok : SegS'`, `KA.cellEnd_bound` |
| SegSdone.lean | SegHLib | `def SegSdone'`, `segSdone'_ok : SegSdone'`, `KA.FrFix.setF_nnt/_wpc` |
| SegI.lean | SegHLib | `segI_ok : SegI`, `MapI.ka_rax` |

The composer needs to import SegH, SegF, SegSPro, SegS, SegSdone and SegI.

### Public helpers
- In SegHLib, namespace Track3.Targetcell:
  - `AtE.ka_congr`, `MapE.ka_congr`, `At.ka_congr`: the relation carries over to a state that
    agrees on the relevant fields (pass `rfl`s).
  - `MapS.ka_rax`: `MapS` with a new `rax`.
- In SegHLib, namespace Track3.Targetcell.KA:
  - `vH_load`, `hint_val`, `toInt_ofInt64_small`, `gen_body`, `fr_store_eq`, `sep_second`,
    `sep_third`, `ngB_load`, `ngW_load`, `ngS_load`, `ptr_val`.

## Corrected statement
- **`SegSdone` is false.** It has no bound on `nnt`. The code tests the 64-bit
  `rbp = ofNat 64 nnt`, so for `nnt = 2^64` the test sees zero, the code takes the `nnt = 0` exit,
  and the post's `nnt = 0` is false. All the hypotheses (`Fx`, `At`, `MapS`) are satisfiable
  with such an `nnt`. The code also stores `rbp` into `T_NNT`, and `FrNnt.cnt` needs
  `nnt < 2^63`.
- **`SegSdone'`** is `SegSdone` plus the hypothesis `nnt ≤ P.n`. The post is unchanged.
- **Where `nnt' ≤ P.n` comes from:** `SegS'` is `SegS` with `∃ i', MapS P i' nnt' st.data ∧
  nnt' ≤ P.n` in the post. `segS_ok` is derived from `segS'_ok`.
- **For the composition,** use `segS'_ok` followed by `segSdone'_ok`. The pure side
  (`Pure.nnt_le`) also gives `2 nnt ≤ n`.

## Notes on the statements as proved
- **SegH:** the `Done` result is `P.hint.toNat`, and `eax` is the low half of `movslq hint`.
- **SegF:** the post holds for any fuel `k` with `n - i ≤ k`. The proof is by induction on
  `first`'s fuel.
- **SegS:** this is the outer loop by induction on `starts`'s fuel. The inner loop is
  `segSscan_ok`. `cellEnd`'s result is `< n` (from `ptnLast`, in `KA.cellEnd_bound`), and the
  invariant is `nnt ≤ i ≤ n`.
- **SegI:** the proof is by induction on `init`'s fuel. The invariant is the hypothesis on
  `workperm[0..nnt)`, which is untouched because the loop writes only at `nnt + i`.

## Pitfalls (beyond BRIEF/K0/K2)
1. **Recursion depth.** Every file needs `set_option maxRecDepth 100000`. Without it, the first
   `kstep` on a `jcc` hits "maximum recursion depth".
2. **Flags of `test`/`cmp` on a let-bound value.** Use `refine gen_status _ _ fun st hst => ?_`,
   then prove `st.flag = decide …` with `rw [← hst]; simp only [a]; tsimp; …`, then
   `clear_value a`. Proving `have h : a.msb = …` directly on the let variable makes the next
   `kstep` time out.
3. **Statuses `kstep` leaves as `have` (32-bit `cmp reg, reg`).** Do not
   `rw [cond_le32]` after `simp only`. Instead, instantiate `cond_le32 (ofNat 32 x) (ofNat 32 y)`,
   `rw [← this]`, then `simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero,
   ofNat_toNat_bv, BitVec.ofNat_toNat, hE.rcx, hE.r8, toInt_ofNat32 …]`.
4. **Choosing the `jcc` branch.** Use `simp only [hcnd, decide_eq_true h, ↓reduceIte]`, not
   `simp only [h, …]`. With `h` in the simp set, simp also rewrites the post's propositions
   (they become `True`), and later `exact`s mismatch.
5. **`omega` after `sym`.** It fails on facts involving `(P.n : Int)` (NatCast). Derive bounds and
   implications such as `i < nnt → …` before the first `sym`, as K2 pitfall 1 says.
6. **`simp only [TP.par_ptn, …] at hc` on a model `if`** gives a Decidable-instance mismatch for
   later `rw [if_pos]`. Instead use `rw [cellEnd] at hc; rw [if_pos (show P.par.ptn j > P.par.level from h)] at hc`.
