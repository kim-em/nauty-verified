# K7: fast path of t3_refine — DONE (modulo SegNt)

All files new, `P/Track4/Fn/T3Refine/`, namespace `Track3.Refine`, built in `~/track3-scratch/k6`
(`lake build Track4.Fn.T3Refine.Contract` succeeds, no sorry). `#print axioms` of `en_mem`,
`ex_mem`, `fast_spec`, `dense_t3_refine_spec_of` = [propext, Classical.choice, Quot.sound].

| file | tier | content |
|---|---|---|
| `Entry.lean` | B (Segs + Plumb) | cell value lemmas (`cell_mod`, `cell4_sx`, `cells4_sx`, `cell8_ofInt`, `cells8_ofInt`, `cell8_nat`, `I32_sx`); frame <-> `Owned 184` (`frame_of_owned`, `owned_of_frame`); `reserve_split` (Reserve d = caller part ⋆ nextelement slot ⋆ frame, 192 ≤ d); `owned_lt`; `dyn_split`/`dyn_join` (DynBlock <-> first cells ⋆ tail); `NgRest`, `ng_split` (naugraphR.At = NgRest ⋆ the 3 pointer cells); `EnDF`, `Tails`, `eOther`, **`eP`** (record literal TP), **`eS`** (entry St: count/bucket/workperm bytes read as signed 32-bit), `stackArgs_eq`, **`en_mem`** |
| `Exit.lean` | B | `junk_intro`, `sep_cast`, **`ex_mem`** (BodyF + Holds -> SysV.Ret's memory of RefPost) |
| `Fast.lean` | C (ContractLoop + Exit) | `upd_I32`, `build_I32` (K6's missing lemma), `t3_kpush : dA3 kPush = 0x4098f8`, **`fast_spec`** |
| `Contract.lean` | C (+ Init, Split2, Finish, TrivCell) | **`dense_t3_refine_spec_of`** |

## Top theorem
```lean
theorem dense_t3_refine_spec_of (hNt : ∀ [WellFormedLayout t3Prog], SegNt) (d : Nat)
    (hd : 280 ≤ d) {n : Nat} (ctx : Ctx n) (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hold : RefineContract (Int64.ofInt oldRefineA) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra
```
`fast_spec (hStart hSplit hTriv hNt hFin) (d) (hd : 192 ≤ d) … : FastContract … (Int64.ofInt 0x4098f8)`.
SegStart/SegSplit2/SegTriv/SegFinish closed by `seg_start`/`seg_split2`/`seg_triv`/`seg_finish`.

## Remaining
Only `SegNt` (K4/K5). When `seg_nt : SegNt` lands, add to Contract.lean (import its file):
```lean
theorem dense_t3_refine_spec (d : Nat) (hd : 280 ≤ d) {n : Nat} (ctx : Ctx n) … (ra : Int64)
    (hold : RefineContract (Int64.ofInt oldRefineA) d …) :
    RefineContract (Int64.ofInt 0x4098c0) d … :=
  dense_t3_refine_spec_of (fun {_} => seg_nt) d hd ctx g gw M pl pp level pnc pcnt pact pcode
    lab ptn active numcells dnSz dn R ra hold
```

## Pitfalls
- `ecancel` failed on a goal containing `Track4.Junk` (atoms identical by pp): close with
  `refine sep_cast ?_ hJ; ac_rfl` after `simp only [sep_assoc]` (goal) / `sep_emp` (hyp).
- `t3_loop` with `let P := eP …`: pass `(t := t) (P := P)` explicitly, else whnf timeout
  unifying `Ctx ?P.n` with `Ctx n`.
- Under `let P`, `rw` on `P.vM` fails: `show vM.setWidth 32 = …` first.
