# K6: main loop head, guard, contract composition — handoff (context limit reached)

All files under `P/Track4/Fn/T3Refine/`, namespace `Track3.Refine`, built in `~/track3-scratch/k6`
(`lake build Track4.Fn.T3Refine.<X>`), no sorry; axioms of every theorem below =
[propext, Classical.choice, Quot.sound] (`#print axioms` checked for seg_head, seg_ret1, seg_ret2,
guard_spec, dense_guard, t3_contract_of_fast, t3_callret, t3_loop). `lake build
Track4.Fn.T3Refine.ContractLoop` succeeds (it imports all of the files below).

## PROVED
| file | tier | content |
|---|---|---|
| `MainLib.lean` | A | `low4`/`low4_len`/`low4_val` (4-byte load of an 8-byte cell), `ushr6_ofNat`, `bit_eq`, `setWidth_ofInt64`, `lea8'`, `isElt_zf` |
| `MainHead.lean` | A | **`seg_head : SegHead`** (+ `HeadPost`, `mh_call1`, `mh_test`, `mh_hint`) |
| `MainRet.lean` | A | **`seg_ret1 : SegRet1`**, **`seg_ret2 : SegRet2`** (+ `mr_found`, `mr_call2`, `mr_jns`, `mr_js`, `msb32_eq`, `sx32_toInt`) |
| `Guard.lean` | A | **`guard_spec [WellFormedLayout t3Prog] t vn vM wp bk ws hm hM hwp hbk hws : Eventually (step1 t3Prog.toExecutable) (GuardPost t vn vM wp bk ws) ⟨t, addrOf 0⟩`**, `GuardPost` = `Agree t st.data ∧ (st.pc = addrOf 533 + -8940 ∨ (st.pc = addrOf 9 ∧ sx(vn) ≤ wp ∧ sx(vn)+2 ≤ bk ∧ sx(vM) ≤ ws))` (same hypotheses as K0's toy: 8-byte `Eq` cells at rsp+32, rsp+24 and the size statics; the 4-byte movslq loads are handled inside by `low4`) |
| `ContractGuard.lean` | C | `chunk054_eq : chunk054 = t3Prog` (decide, fast), `t3_entry`, `t3_old` (addrOf 533 - 8940 = 0x407d10, `decide +kernel`), `t3_fast` (addrOf 9 = 0x4098f8), **`dense_guard`** (K0's, real guard), **`t3_contract_of_fast (hold : RefineContract (ofInt oldRefineA) …) (hfast : FastContract … (Int64.ofInt 0x4098f8)) : RefineContract (Int64.ofInt 0x4098c0) …`** (via `contract_of_guard`, both branches) |
| `ContractNext.lean` | C | `dA3 k := denseProg.toExecutable.addrOf (9480 + k)`, **`xfer3`** (layout-generic run of t3Prog -> dense program; posts take the address map `A`), `t3_call1/2` (call targets = `denseNextelement`), `t3_next` (chunk027_spec at step1), **`t3_callret`** (`CallSt` -> back at `ret` with `At`, `MapT`, `NextSpec s.active M pos v`), `bodyC_split`, `pk3_hint/first/second` (NextSpec -> model `pick`, via P2's `Pure.nextFrom_eq`) |
| `ContractLoop.lean` | C | posts with addresses (`HeadPostA`, `Ret1PostA`, `Ret2PostA`, `Split2PostA`, `PassPostA`, `LEnd`), `glob_of_inv`, `scr_delS`, `glob_delS`, `loop_stop`, `loop_none`, `t3_picked`, **`t3_loop`** |

`t3_loop` (section hypotheses `hSplit : ∀ [WellFormedLayout t3Prog], SegSplit2`, `hTriv : … SegTriv`,
`hNt : … SegNt`, `hx : Fx P`, `hrows : ∀ v < P.n, SetRep (fun w => P.gw (P.M*v+w)) P.M ctx.g[v]!`,
`ctx : Ctx P.n`):
```lean
theorem t3_loop {s' : St} : ∀ (k : Nat) (s : St) (d : MachineData),
    Inv P.n P.par P.level k s → AtT t P s d → Scr P s → loop P.par k s = some s' →
    Eventually (step1 denseProg.toExecutable) (LEnd t P s') ⟨d, dA3 kMain⟩
-- LEnd t P s' st := st.pc = dA3 kFinish ∧ ∃ fr, At t P s' fr st.data ∧ Loc s' fr ∧ Scr P s' ∧
--   0 ≤ s'.numcells ∧ s'.numcells < 2147483648
```

## REMAINING (not started in Lean): the fast path `FastContract … 0x4098f8`
Plan (all pieces exist except the memory conversions):
1. Tier B `Entry.lean`: from `RefPre … t` (+ `GuardMem n M t.dmem`, + `guard_cells`/`guardOk_of_mem`
   giving `GuardOk`): build `P : TP` **as a record literal with `n := n`, `M := M`, `level`, `r := t.rsp`,
   `ra`, `g`, `gw`, …, `pW pS pB` from `NaugraphAt`'s `b`, `vM vN` from `StackInt`, `Other`** (so that
   `P.n` is `n` definitionally: `t3_loop` needs `ctx : Ctx P.n`), `s : St` (lab/ptn/active from
   `RefineMem`, count/bucket/workperm values read as signed 32-bit so `I32` holds — `Scr` of `initS`
   needs I32 of the original count/bucket/workperm), `fr`, with `Fx P`, `t.dmem =⋆ Body P s fr`,
   `Holds M s (initSt …)`, the rows' `SetRep` (from `GraphAt`), and an exit closure:
   `∀ s' fr' m, m =⋆ BodyF P s' fr' code → (Holds-fields of s' = r) → m =⋆ Owned 8 r ⋆ (Reserve d r ⋆
   (StackArgs … ⋆ (RefineMem … r … ⋆ cell 4 pcode code ⋆ Heap ⋆ Junk ⋆ R)))`.
   `P.Other` = `Owned (d-192) (r-d)` ⋆ the rest of `naugraphR` (all but the 3 pointer cells read by the
   prologue; note `Body` item 14 `NgPtrs` holds them) ⋆ the DynBlock tails beyond n / n+2 / M ⋆ Heap ⋆ R.
   Model: track 4 `Fn/Refine/PrologueMem.pr_entry`/`pr_close` (copy, don't import).
2. Tier C fast path (`Contract.lean`): `intro os t ⟨hpre, hgm⟩`; entry conversion; `run_refine` +
   `run_eq` give `loop P.par (4n+8) (initS P s) = some s'`; `inv_init` gives the `Inv`;
   `SegStart` via `xfer3 … kPush` from `t` (`Agree.refl t`; registers from `RefPre`); `Scr P (initS P s)`
   needs a small lemma that `build` writes only `n` and cell starts `< n` (I32); `t3_loop`; `SegFinish`
   via `xfer3 … kFinish`; `Done` + exit closure -> `RefPost` (BodyF ignores `longcode`, so `BodyF P
   {s' with longcode := lc} = BodyF P s'` by rfl); `lift` to the process level as in track 4's
   `Fn/Refine/Main.mn_contract`.
3. `dense_t3_refine_spec d hd … hold := t3_contract_of_fast hold (fast …)` with hypotheses
   `SegStart SegSplit2 SegTriv SegNt SegFinish` (each `∀ [WellFormedLayout t3Prog], _`).
   Stack: fast path 192 ≤ d follows from 280 ≤ d.

## Pitfalls found
- A `jcc` whose flag is a literal `BitVec.msb w` in a structure-literal status times out in
  `kstep` (whnf), even with `w` opaque: end the lemma before the jcc; state the jcc as its own
  lemma on an opaque `q` with `hsf : q.status.sf = decide (…)` (`mr_jns`).
- `exact lemma _ ⟨ha.rsp, …⟩` may assign the state metavariable from `ha`'s type (the old state):
  use `refine lemma _ ?_ …` and close the `At` goals afterwards.
- t3Prog's `.Lold` is label 531, the `jmp` is 532, its target `addrOf 533 + -8940` (not 532);
  writing 532 makes the final `rfl` time out.
- Address facts at directive 533 need `decide +kernel` (plain `decide` times out).
- In xfer3 calls use `(by decide)` for `kX ≤ 533` (omega sees `kX` as an atom).
