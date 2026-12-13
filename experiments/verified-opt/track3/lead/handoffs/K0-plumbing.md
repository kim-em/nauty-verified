# K0: plumbing for a routine in F (design, toys proved, rule-2 edits, state-relation template)

Status: DONE (2026-12-13). All files below build with no `sorry`; `#print axioms` of every
theorem listed is `[propext, Classical.choice, Quot.sound]`.

## 0. Files

Worktree (`P/Track4/Fn/T3Refine/`, namespace `Track3.Refine`), built in `~/track3-scratch/k0`:

| file | imports | content |
|---|---|---|
| `PlumbDefs.lean` | Kraken only | `bucketSzA/workpermSzA/worksetSzA`, **`GuardMem n M m`** (the three 8-byte size loads ≥ `n`, `n+2`, `M`), `Agree t s` (all but rax/r10/r11/flags/vector regs), `Agree.refl`, `jb_cond` (cf after `cmp`) |
| `Plumb.lean` | `Track4.Lib.Refine` | `oldRefineA := 0x407d10`, **`GuardOk n M b`** (field form, `Decidable`), `RefPre`/`RefPost` (`refineContract_eq : RefineContract e … = ProcSpec denseImage e ra RefPre RefPost`, rfl), **`FastContract fast`**, `RefPre.agree`, `RefPost.agree`, **`contract_of_guard`**, `guardOk_of_mem`, and reusable entry lemmas `guard_cells`, `load8`, `dyn_cap`, `sx_toNat`, `toBytes8_ofInt`, `toInt_emod_toNat`, `pr_foc'` |
| `PlumbRet.lean` | `Track4.Dense.Code08`, `Fn.KStep` | toy 1: `free_ret_spec [WellFormedLayout chunk054]` for the committed `t3_free: ret` |
| `PlumbRetDense.lean` | `Dense.All`, `Contract` | toy 1 wrapper: `entry_free`, `dense_free_ret_spec : ProcSpec denseImage (Int64.ofInt 0x4098c0) …` |

**Do not commit `PlumbRet*.lean` past iteration 0**: they are about the committed chunk054
(`ret`); once L0 is regenerated for A1's ELF, chunk054 is `t3_refine` and they break. Delete
them then (or don't commit them). `PlumbDefs`/`Plumb` are layout-independent and stay.

Scratch only (toy 2: the decided entry guard on a scratch ELF), in `~/track3-scratch/k0g`
(a Lake project whose `srcDir` is a symlink mirror of the worktree's proof tree with
`Track4/Dense` replaced by the scratch L0; copies in `~/track3-scratch/k0/scratch-elf-toy/`):
- asm `~/track3-scratch/k0/tree/experiments/verified-opt/track3/asm/t3.s` (guard, `jmp refine`
  as toy fast path, `t3_free: ret`, filler), ELF `~/track3-scratch/k0/build-1/dense`
  (`7c878c42…`), L0 `~/track3-scratch/k0/dense-1/`.
- `PlumbGuardProg.lean` (imports `Kraken.X64.Syntax` only): `t3ToyProg`, the literal program.
- `PlumbGuard.lean` (imports PlumbGuardProg, `Fn.KStep`, PlumbDefs; **no part of the image**):
  `GuardPost`, `seg_old`, `seg_m`, `seg_b`, `seg_fast`, **`guard_spec [WellFormedLayout t3ToyProg]`**.
- `PlumbGuardDense.lean` (imports `Dense.All`, Plumb): `chunk054_eq : chunk054 = t3ToyProg`
  (decide), `t3_entry/t3_old/t3_fast/t3_fastjmp` (addresses, decide on `chunk054_layout`),
  **`dense_guard`**, `toy_fast`, **`toy_refine_contract`**.

## 1. Chunking (gen_dense.py) and what F becomes

- Chunks are cut at every `nm` text symbol (T/t/W/w) unless a **jcc** crosses the cut
  (unconditional jmps don't block cuts). So a global symbol after `t3_refine` makes the filler
  its own chunk. With my toy (`t3_refine` + `.globl t3_free` before the filler):
  `56 chunks in 9 groups`: chunk054 = `[0x4098c0, 0x409900) t3_refine`, chunk055 = filler
  `t3_free`, both in `Code08.lean`. Chunks 0..53 textually identical.
- **A1's build-1 has no symbol after `t3_refine`**, so F is ONE chunk of 1608 directives
  (t3_refine + 1244 nop directives). Recommend A1 adds before the `.nops`:
  `.globl t3_free / .type t3_free,@function / t3_free:` (a `ret` is not needed) so that
  chunk054 is `t3_refine` alone (and its literal program is ~360 directives, not 1608).
- Decoder rules that constrain the asm (Decode.lean "Branches"): `jcc` must target an
  instruction **inside the chunk** (it decodes to a label); an out-of-chunk `jmp`/`call`
  decodes to `.rel (.int64 d)`, whose target in a layout-generic proof is
  `addrOf (k+1) + d` (the end of the instruction plus `d`); the wrapper turns it into
  `0x407d10` by `decide` on `chunk054_layout`. A1's `.Lold: jmp 0x407d10` reached by `ja .Lold`
  fits. Absolute `disp32` (SIB, no base/index) loads of the statics are layout-independent
  (address `BitVec.ofInt 64 disp`, normalised by `kaddr`); never RIP-relative in new code.
- Every `CodeNN.lean` header contains the ELF's sha, so a new L0 changes every Code file's
  text; Lake rebuilds all of `Dense/*` (measured on the toy: Code files 10-19 s each in
  parallel, the rest of `Dense/*` 1-4 s each) and everything downstream.

## 2. Import tiers (measured)

After an L0 change, measured in k0g: `Dense.*` + `Fn.Nextelement` (7.6 s) + `Lib.Nauty` (6.7)
+ `Fn.Memset` (7.5) + `Lib.NautyState` (8.2) + `Lib.Memset` (9.4) + `Lib.IO`, `NautyStateSpec`,
`Lib.Refine` (~2 s each): about 2-3 minutes wall to `Track4.Lib.Refine`. The 64-minute part
is downstream (`Fn/Refine/*` alone has 128-193 s files; Search/Othernode RIP files 20-27 min).

- **Tier A (block/loop proofs):** import only `Kraken.*`, `Track4.Fn.KStep` (brings
  `Lib.Heap`, `Lib.Cells`), `Track4.Lib.NautyStateRegion` (Region, sepList, `sep_ex`; Dense-free),
  `PlumbDefs`, P1's `Model.lean`/pure layer, and a **literal program file** `T3Prog.lean`
  (`def t3Prog : Program := [...]`, importing only `Kraken.X64.Syntax`; generate it from
  `chunk054_expected` by dropping the sizes: `python3 -I ~/track3-scratch/k0/tools/chunk2prog.py
  Code08.lean chunk054 t3Prog Track3.Refine`). This is track
  4's `NextelementProg`/`chunk027_eq` pattern. Tier A files never rebuild when L0 is regenerated,
  only when `t3Prog` changes. They must not use `words`/`arrInt` (`Lib/Nauty`), `StackInt`
  (`Lib/Memset`), `naugraphR`/`NaugraphAt`/`GraphAt` (`Lib/NautyState`): all import the program.
  Use local equivalents that are `rfl`-equal (`fun i => (ws i).toInt` for `words ws`, explicit
  cells at the static addresses for naugraph.c's statics).
- **Tier B (entry/exit memory conversions, `RefPre` -> Body, Body -> `RefPost`):** may import
  `Track4.Lib.Refine` and `Plumb` (2-3 min after an L0 change). Model: `guard_cells` in
  `Plumb.lean`, track 4's `Fn/Refine/PrologueMem.pr_entry` and `State.CloseOk`.
- **Tier C (wrapper, process-level composition):** `chunk054_eq` by `decide`, the address
  facts by `letI := chunk054_layout; decide`, `chunk054_eventually'`, the two `nextelement`
  calls (`Fn/DenseNextelement.dense_nextelement_spec`, a `ProcSpec` on `denseImage`, so the
  `call` can only be composed at process level: `lift` + `ProcSpec.call`), and
  `contract_of_guard`. Imports `Dense.All`, `Fn.DenseNextelement`, Plumb. Never `Fn/Refine*`
  except in the one file that instantiates `hold` (= `DenseDispatch.lean` itself, see §4).

## 3. The layout-generic statement form and the wrapper (proved on the toy)

Block lemma (Tier A), for the literal program and any layout:
```lean
theorem guard_spec [WellFormedLayout t3ToyProg] (t : MachineData) (vn vM wp bk ws : BitVec 64)
    {F1 F2 F3 F4 F5 : Mem 64 → Prop}
    (hm : t.dmem =⋆ Eq ((Int.toBytes 8 vn.toInt).At (t.regs.rsp.toBitVec + 32#64)) ⋆ F1)
    (hM : t.dmem =⋆ Eq ((Int.toBytes 8 vM.toInt).At (t.regs.rsp.toBitVec + 24#64)) ⋆ F2)
    (hwp : t.dmem =⋆ Eq ((Int.toBytes 8 wp.toInt).At workpermSzA) ⋆ F3)
    (hbk : t.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F4)
    (hws : t.dmem =⋆ Eq ((Int.toBytes 8 ws.toInt).At worksetSzA) ⋆ F5) :
    Eventually (step1 t3ToyProg.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨t, t3ToyProg.toExecutable.addrOf 0⟩
-- GuardPost t … st := Agree t st.data ∧ (st.pc = addrOf 14 + -7148 ∨
--   (st.pc = addrOf 11 ∧ sx(vn) ≤ wp ∧ sx(vn)+2 ≤ bk ∧ sx(vM) ≤ ws))      (toNat, unsigned)
```
(Read-only blocks take one focused `=⋆ Eq … ⋆ F` per load, with independent frames.)

Wrapper (Tier C), `PlumbGuardDense.lean`:
```lean
theorem chunk054_eq : chunk054 = t3ToyProg := by decide
theorem t3_old : (letI := chunk054_layout; chunk054.toExecutable.addrOf 14 + -7148) =
    Int64.ofInt oldRefineA := by letI := chunk054_layout; decide
-- transfer: have key : ∀ q, q = t3ToyProg → ∀ [WellFormedLayout q], <stmt about q> :=
--   by intro q hq; subst hq; intro _; exact guard_spec …
-- then chunk054_eventually' (@key chunk054 chunk054_eq chunk054_layout), rw [denseImage_exe]
theorem dense_guard … (t) (hpre : RefPre d ctx … ra t) :
    Eventually (step1 denseImage.exe) (fun st => Agree t st.data ∧
      (st.pc = Int64.ofInt oldRefineA ∨ (st.pc = Int64.ofInt 0x4098f2 ∧ GuardMem n M st.data.dmem)))
      ⟨t, Int64.ofInt 0x4098c0⟩
theorem toy_refine_contract …
    (hold : RefineContract (Int64.ofInt oldRefineA) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x4098c0) d ctx … ra
```
The case split (both branches covered), in `Plumb.lean`:
```lean
theorem contract_of_guard (entry fast : Int64)
    (hguard : ∀ t, RefPre … t → Eventually (step1 denseImage.exe)
        (fun st => Agree t st.data ∧
          (st.pc = Int64.ofInt oldRefineA ∨ (st.pc = fast ∧ GuardMem n M st.data.dmem))) ⟨t, entry⟩)
    (hold : RefineContract (Int64.ofInt oldRefineA) d …)
    (hfast : FastContract d … fast) :            -- RefPre ∧ GuardMem ⇒ RefPost, at `fast`
    RefineContract entry d …
def GuardOk (n M : Nat) (b : NaugraphF → Int) : Prop :=
  (n : Int) ≤ b .workpermSz ∧ (n : Int) + 2 ≤ b .bucketSz ∧ (M : Int) ≤ b .worksetSz
theorem guardOk_of_mem (h : m =⋆ naugraphR.At b ⋆ F) (bounds…) (hg : GuardMem n M m) : GuardOk n M b
```
For the real routine, `fast` = the address of the first prologue `push` (A1's guard is 9
instructions: `movslq; cmpq; ja` ×3 with `leaq`), and `hfast` is the whole fast-path proof:
from `RefPre` + `GuardMem`, `guard_cells`/`guardOk_of_mem` give the `NaugraphAt` fields with
`GuardOk`, i.e. the three blocks are big enough, so `workperm/workset/bucket` are `Owned`
cells of the needed sizes (`DynBlock`) and are never reallocated: post `NaugraphAt dnSz dn`
with the same `b`.

## 4. Rule-2 edits (exact)

1. `asm/naugraph.s` (A1 did it): `.quad refine` -> `.quad t3_refine` (refine1 slot untouched).
2. `Lib/NautyState.lean` line 59: `abbrev refineA : Int := 0x407d10` -> `abbrev refineA : Int := 0x4098c0`.
   Follows with no edit: `dispVals` (`Lib/NautyTop.lean:126`), `DispAt`, `dispBytes`,
   `disp_bytes` (decide), `Fn/Harness/Entry.piece_split` (`decide +kernel` against the new
   `.data` bytes, which hold `0x4098c0` iff the ELF's slot is `t3_refine` at `0x4098c0`),
   `SLoc.refineFn`, `dispB` (`Fn/Nauty/Seg1.lean:163`), `bssOf` (`.dRefine => S.refineFn`),
   `Fn/Nauty/FrontD.lean:106` (symbolic simp), `Fn/Search/*/Docall,Refcall` (symbolic
   `S.refineFn`). The only value-dependent `decide`s on dispatch slots are about `refine1A`
   (`Seg1.lean:710`, `≠ 0`). No other proof mentions `0x407d10` outside `Fn/Refine/*`,
   `Dense/*` and comments (grepped literals `0x407d10`, `4226320`, `refineA`, `refineFn`).
3. `Fn/DenseDispatch.lean`:
   ```lean
   import Track4.Fn.T3Refine.Contract        -- the real routine's file with dense_t3_refine_spec
   theorem entry_refine : Track4.Fn.RefineP.denseRefine = Int64.ofInt Track3.Refine.oldRefineA := by
     rw [Track4.Fn.RefineP.denseRefine, ← chunk048_addrOf' 0 (by decide)]
     letI := chunk048_layout; decide                     -- unchanged proof, new RHS
   -- refine field of denseDispatchFull:
   (fun ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra =>
     Track3.Refine.dense_t3_refine_spec _ (by decide) ctx g gw M pl pp level pnc pcnt pact pcode
       lab ptn active numcells dnSz dn R ra
       (by rw [← entry_refine]
           exact Track4.Fn.RefineP.dense_refine_spec _ (by decide) ctx g gw M pl pp level pnc
             pcnt pact pcode lab ptn active numcells dnSz dn R ra))
   ```
   where `dense_t3_refine_spec (d) (hd : 280 ≤ d) … (hold : RefineContract (Int64.ofInt oldRefineA) d …)
   : RefineContract (Int64.ofInt refineA) d …` is `contract_of_guard` applied (as
   `toy_refine_contract`). Its entry must be stated as `Int64.ofInt refineA` (or a `t3_entry`
   rewrite: `(letI := chunk054_layout; chunk054.toExecutable.addrOf 0) = Int64.ofInt 0x4098c0`).
   Stack: the guard path needs the old refine's `280 ≤ d`; the fast path uses 192 bytes.
4. **Old refine stays in the import graph**: the guard's fallback needs `dense_refine_spec`,
   so `Fn/Refine*` remains imported by `DenseDispatch`; its bytes are unchanged (rule 1), so it
   replays. The rebuild does not get shorter. The ARCHITECTURE.md sentence "The old routine's
   proof drops out of the import graph" is false for `refine` while the guard falls back.

## 5. State-relation template for `t3_refine` (proposal, not proved)

Modelled on track 4's `Fn/Refine/{Base,State}.lean` (`RP`, `BV`, `items`, `Body`, `At`, `Seg*`)
and track 2's `CellsStep.At`/`Post`, with P1's `St`/`Par` as the value record:

```lean
-- Tier A, T3Refine/State.lean: imports T3Prog, Fn.KStep, Lib.NautyStateRegion, Model, PlumbDefs
structure TP where                       -- fixed for one call
  n M level : Nat; r : BitVec 64; ra : Int64          -- r = entry rsp
  g : BitVec 64; gw : Nat → BitVec 64
  pl pp pnc pcnt pact pcode pW pS pB : BitVec 64      -- pW/pS/pB from naugraph's pointer cells
  capW capS capB : Nat                                 -- sizes; n ≤ capW, M ≤ capS, n+2 ≤ capB
  Other : Mem 64 → Prop                                -- the contract's R, Heap, the rest
inductive SF | pnc | lc | hint | maxpos | m | stride | ws | bucket | wp | g | ptn | lev | n
  | cell1 | next | maxcell | mode | rbx | rbp | r12 | r13 | r14 | r15   -- A1 §2 offsets
def frameR (r : BitVec 64) : Region SF               -- at r - 184 + off (Region is Dense-free)
def items (P : TP) (s : St) (fr : SF → Int) : List (Mem 64 → Prop) :=
  [Owned 8 (P.r - 192#64),                   -- nextelement's return slot (+ its 0-byte frame)
   (frameR P.r).At fr, RetCell P.ra P.r,
   Owned 4 P.pcode,
   CellsAt 4 P.pl s.lab P.n, CellsAt 4 P.pp s.ptn P.n, cell 4 P.pnc s.numcells,
   CellsAt 4 P.pcnt s.count P.n, CellsAt 8 P.pact (wd s.active) P.M,
   CellsAt 8 P.pS (wd s.ws) P.M, CellsAt 4 P.pW s.workperm P.n, CellsAt 4 P.pB s.bucket (P.n + 2),
   CellsAt 8 P.g (wd P.gw) (P.M * P.n),
   NgCells P,                                -- the 6 naugraph pointer/size cells, read-only
   ArgCells P,                               -- active, code, m, n above the return address
   P.Other]
def Body P s fr := sepList (items P s fr)    -- focus/rest lemmas as track 4's body_focus/rest_*
structure At (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = P.r - 184#64;  df : d.df = false
  mem : d.dmem =⋆ Body P s fr;               saved : (frame slots rbx..r15 hold t's)
  fixed : fr .ptn = ptr P.pp ∧ … (the slots that never change after the prologue)
structure MapT … (r12 = lab, r13 = ptn, r14 = count, r15d = level, rbp = n)    -- A1 Map T
structure MapN … (r12 = lab, r14 = count, mode regs per `Spl`)                 -- A1 Map N
-- One segment per loop head L (A1 §1 marks exactly one head per loop):
def SegL : Prop := ∀ [WellFormedLayout t3Prog] t P s fr d (args of P1's function),
  At t P s fr d → MapX … d → <loop variables in registers> →
  Eventually (step1 t3Prog.toExecutable)
    (fun st => st.pc = t3Prog.toExecutable.addrOf kExit ∧
       ∃ fr', At t P (resultOf (P1fn …)) fr' st.data ∧ MapX … st.data ∧ …)
    ⟨d, t3Prog.toExecutable.addrOf kL⟩
-- proved by induction on P1's fuel argument with P1's equation lemmas (`trivCells.eq_2`, …).
-- `none` results of P1's model (e.g. `members` with a count > n+1) are discharged as
-- unreachable from the `Holds`/pre facts, never assumed.
```
Calls (`.Lmain`'s two `nextelement` calls) end Tier-A segments at the `call` instruction's
address; Tier C composes the main loop (`loop P k s`, fuel `4n+8`) at process level with
`dense_nextelement_spec` (track 4's `SegPick`/`PickCall` are the template). Exit: Tier B
lemma "`Body` with `s'`, `Holds M s' r` -> `RefPost`" (track 4's `CloseOk`), using P1's
`run_refine`.

Reused from track 4 (all Dense-free unless noted): `Fn/KStep` (`kaddr`, `jbe_cond`, SSE
`kstep` attributes, `ofNat_toNat_*`), `Lib/Heap` (`sep_at_eq`, `Prefix`, `Owned`, `Heap`),
`Lib/Cells` (`CellsAt`, `cellAddr`, `CellsAt.load/store`, `CellsAt.of_owned`),
`Lib/NautyStateRegion` (`Region`, `.load/.store/.focus`, `sepList`, `sep_ex`), NautyVerified
`Spec.Setwords/CountWin/NtcPlace/RefineFuel/Bestcell` (pure); Tier B: `Fn/Refine/PrologueMem`'s
`pr_entry` technique (copy, do not import: it pulls `Fn/Refine/State`), `Lib/Refine` defs,
`Fn/DenseNextelement`. Track 4's `Fn/Refine/{Pure,TrivialPure,NontrivModel}` are not reusable
as imports (they sit on top of the old refine's proof chain).

## 6. Pitfalls found

- **Hypotheses with `BitVec` arithmetic in the context make `kstep` time out** (whnf, at the
  declaration) even on a plain load: `(h1 : (signExtend 64 (vn.setWidth 32)).toNat ≤ wp.toNat)`
  as an argument did it. Wrap such facts in a `def` (`HeadOk`) and unpack at the end.
- `kstep N` over `cmp mem` + `jcc` fails ("could not step the remaining steps"): `kstep 1`
  (+ `case h_mem`/`h_len`) then `kstep 0`, `rename_i v st`, prove `st.cf = decide (…)` with
  `simp (config := {zetaDelta := true}) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
  ofNat_toNat_bv, BitVec.ofNat_toNat, jb_cond]`, `clear_value`, then step the jcc; split with
  `by_cases` + `simp only [hcf, h, decide_true, ↓reduceIte]` (`rw [hcf]` fails: motive).
- A **literal** `def` program steps over zero-size labels for free; the generated
  `noncomputable def chunkNNN` counts a label as a `kstep` step (`kstep 2` vs `kstep 1`).
- Out-of-chunk `jmp`/`call` targets are `addrOf (k+1) + d` (`p.upper + d`); the label
  directive before a jump target has size 0, so `addrOf 12 = addrOf 13` there.
- `⋆` is `infixl`: `A ⋆ B ⋆ C = (A ⋆ B) ⋆ C`; destructure `NaugraphAt`'s body accordingly.
- `Junk` is ambiguous under `open Track4.NautyState` (`Track4.Junk` vs `NautyState.Junk`).
- A scratch L0 needs its own Lake project: a symlink mirror of `P` with `Track4/Dense`
  replaced, `srcDir` pointing at the mirror; the copied `.lake` stays valid (0 rebuilds for
  unchanged modules), only the changed Dense chain rebuilds.
