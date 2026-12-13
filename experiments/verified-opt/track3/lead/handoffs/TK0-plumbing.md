# TK0: plumbing for `t3_targetcell` (rule-2 edits, guard composition, state relation, Seg statements)

Status: FINAL for TK0 (2026-12-13; stopped at the context budget). No `sorry`; every theorem
checked with `#print axioms`: only propext, Classical.choice, Quot.sound (some only two of them).
Done: (A), (B), the (C) statements, `seg_guard : SegG`, `seg_fast_of` (SegFast from the Segs),
and the Tier-C guard wrapper `t3tc_contract_of_fast`. Not done: the Tier-B entry/exit lemmas,
`hfast` from SegFast, `dense_t3_targetcell_spec`, the switch (§7 has exact statements).

Worktree `~/track3-scratch/wt-tk0`, branch `t3/tk0` (on the lead's `05d157e8`). Commits:
`9d2dcb8e` (A), `5cb0460e` (B, C; the lead merged it as 0ed54ede), `c492e615` (FastRegs,
seg_guard, DenseDispatch docstring), `8f07e90c` (Fast.lean), `49bd74c6` (ContractGuard.lean). Scratch Lake project `~/track3-scratch/tk0` (lakefile srcDirs
point at wt-tk0). `P` = `experiments/verified-opt/track4/proof`.

Binding constraint received from the lead mid-task: no file under `P/Track4/Statement*` or
`P/Track4/Final/` changes. The diff keeps to that: neither directory is touched.

## 0. Files

| file | imports | content |
|---|---|---|
| `Lib/Target.lean` (rule 2) | unchanged | `targetcellContractAt entry …`; `abbrev targetcellContract … := targetcellContractAt denseTargetcell …` |
| `Lib/Dispatch.lean` (rule 2) | unchanged | the bundle field and `denseDispatch`'s `htarget` at `targetcellContractAt (Int64.ofInt targetcellA)`; `entry_targetcell : denseTargetcell = Int64.ofInt 0x4091b0` (a literal, so it stays true after the switch) |
| `Fn/Maketargetcell.lean` (rule 2) | unchanged | `maketargetcell_of_targetcell`'s `htc` at `targetcellContractAt (Int64.ofInt targetcellA)`; `targetcellA_entry` replaced by `Mtc.oldTargetcell_entry : Int64.ofInt 0x4091b0 = denseTargetcell` |
| `Fn/Targetcell.lean` (rule 2) | unchanged | **`dense_targetcellA_spec`** (the ONE instantiation), `dense_maketargetcell_spec` built from it |
| `Fn/DenseDispatch.lean` (rule 2) | unchanged | the bundle's targetcell field from `dense_targetcellA_spec` |
| `Fn/T3Targetcell/Plumb.lean` (Tier B) | `T3Refine.Plumb`, `Lib.Target` | `oldTargetcellA`, `TPre`, `TPost`, `targetcellContractAt_eq` (rfl), `FastContract`, `TPre.agree`, `TPost.agree`, **`contract_of_guard`**, `tguard_cells`, `tpre_guardOk` |
| `Fn/T3Targetcell/Prog.lean` (Tier A) | `Kraken.X64.Syntax` | `t3tcProg`: chunk056 of the L0 of `c6b654f9…` as a literal program (240 directives) |
| `Fn/T3Targetcell/State.lean` (Tier A) | Prog, Model, `T3Refine.StateLib`, `T3Refine.PlumbDefs` | program points `k*`, `tA`, `tOld`, `TP`, `TP.par`, `Fx`, `SF`/`frameR`, `ArgCells`, `NgPtrs`, `items`, `Body`, focus/load/store lemmas, `FrFix`, `FrNnt`, `AtE`, `At`, `Done`, register maps `MapE MapS MapI MapR MapP MapWc MapW1..MapW5 MapA` |
| `Fn/T3Targetcell/Segs.lean` (Tier A) | State | `RInv`, `GuardPost`, 21 `def Seg* : Prop` (FROZEN by the lead, as are Prog and State) |
| `Fn/T3Targetcell/PlumbGuard.lean` (Tier A) | Segs, `T3Refine.Guard` | **`seg_guard : SegG`** (`[WellFormedLayout t3tcProg]`), proved |
| `Fn/T3Targetcell/Fast.lean` (Tier A) | Segs | `StartsOk` (pure statement, for TM), `init_spec` (proved), **`seg_fast_of`** (proved) |
| `Fn/T3Targetcell/ContractGuard.lean` (Tier C) | PlumbGuard, Plumb, `Dense.All` (NEW L0) | `chunk056_eq` (decide), `t3tc_entry/old/fast`, `sx_ofNat`, **`dense_tguard`**, **`t3tc_contract_of_fast`**, proved |

`Fn/T3Targetcell/Model.lean` is TM's (copied unchanged from the main worktree, md5
`8902b510…`; untracked in wt-tk0, NOT committed by me). State.lean imports it.

## 1. (A) Rule-2 edits: what the final switch is

Now (iteration-1 ELF, `targetcellA = 0x4091b0`): `dense_targetcellA_spec` is the old spec
moved to `Int64.ofInt targetcellA` by `Mtc.oldTargetcell_entry`. **The switch** (once
`Track3.Targetcell.dense_t3_targetcell_spec` exists and L0 is regenerated for `c6b654f9`):
1. `Lib/NautyState.lean:62`: `abbrev targetcellA : Int := 0x4091b0` -> `0x40a000`;
2. `Fn/Targetcell.lean`: add `import Track4.Fn.T3Targetcell.Contract` (or whatever file holds
   `dense_t3_targetcell_spec`) and replace the body of `dense_targetcellA_spec` by
   ```lean
     Track3.Targetcell.dense_t3_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M
       dnSz dn R ra
       (by rw [show Int64.ofInt Track3.Targetcell.oldTargetcellA = denseTargetcell from
             Fn.Mtc.oldTargetcell_entry]
           exact dense_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)
   ```
   with `dense_t3_targetcell_spec … (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) …)
   : targetcellContractAt (Int64.ofInt targetcellA) …` (that is `contract_of_guard` plus the
   wrapper; stack: the contract's fixed 200 covers both paths).
3. `asm/naugraph.s` slot `.quad t3_targetcell` (TA did it on t3/ta).
Nothing else changes: ChooseCall, the bundle, DenseDispatch, Search and Final use
`dense_targetcellA_spec`/`dense_maketargetcell_spec`/`targetcellA` symbolically.
**Import-cycle rule:** the file with `dense_t3_targetcell_spec` must NOT import
`Fn/Targetcell.lean` or `Fn/Maketargetcell.lean` (Fn/Targetcell imports it). It may import
`Lib.Target`, `Lib.Dispatch` (`entry_targetcell` is there), `Dense.All`, `T3Targetcell.*`.

The bundle's `targetcell` field is used by no proof (grep `\.targetcell` over `P/Track4`):
the search reaches targetcell only through `dense_maketargetcell_spec` (ChooseCall).
`Lib/NautyTop.dispVals`, `Seg1.dispB`, `Choose1/ChooseH/ChooseU` mention `targetcellA` only
symbolically; `Fn/Harness/Entry.piece_split` is a `decide` on the `.data` bytes, so it follows
from the new ELF's slot holding `0x40a000` (as for refine).

### The exact diff (`git diff 05d157e8 9d2dcb8e`, plus the DenseDispatch docstring rewrap of `c492e615`)

```diff
--- Fn/DenseDispatch.lean
-`dense_targetcell_spec`. The only parameter left is the user hook's contract `UA`.
+`dense_targetcellA_spec` (`Fn/Targetcell.lean`, the routine at the slot `targetcellA`). The only
+parameter left is the user hook's contract `UA`.
@@ denseDispatchFull
-      Track4.Targetcell.dense_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M
+      Track4.Targetcell.dense_targetcellA_spec rows g gw lab ptn labv ptnv level tcLevel hint M
         dnSz dn R ra)
--- Fn/Maketargetcell.lean
-/-- `targetcellA` is `targetcell`'s entry. -/
-theorem targetcellA_entry : Int64.ofBitVec (BitVec.ofInt 64 targetcellA) = denseTargetcell := by
+/-- `0x4091b0` is gcc's `targetcell`'s entry (the slot's value `targetcellA` may differ). -/
+theorem oldTargetcell_entry : Int64.ofInt 0x4091b0 = denseTargetcell := by
   (proof unchanged)
@@ maketargetcell_of_targetcell
-      targetcellContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)
+      targetcellContractAt (Int64.ofInt targetcellA) rows g gw lab ptn labv ptnv level tcLevel
+        hint M dnSz dn R ra)
@@
-    exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2⟩ => ⟨h1.trans targetcellA_entry, h2⟩)
+    exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2⟩ => ⟨h1, h2⟩)
--- Fn/Targetcell.lean (after dense_targetcell_spec)
+/-- The routine at the `targetcell` dispatch slot (`targetcellA`) meets the contract there.
+Rule 2: this is the one instantiation line; the search (`dense_maketargetcell_spec`) and the
+bundle (`DenseDispatch`) reach `targetcell` only through it. -/
+theorem dense_targetcellA_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
+    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
+    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
+    targetcellContractAt (Int64.ofInt targetcellA) rows g gw lab ptn labv ptnv level tcLevel hint
+      M dnSz dn R ra := by
+  rw [show Int64.ofInt targetcellA = denseTargetcell from Fn.Mtc.oldTargetcell_entry]
+  exact dense_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
@@ dense_maketargetcell_spec
-    dense_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)
+    dense_targetcellA_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)
--- Lib/Dispatch.lean
-* `targetcell`: `NautyState.targetcellContract` (its entry is `denseTargetcell`);
+* `targetcell`: `NautyState.targetcellContractAt` at `targetcellA` (gcc's `targetcell`,
+  `denseTargetcell`, is at `0x4091b0`, `entry_targetcell`);
-`targetcellContract` is at `denseTargetcell`, `entry_targetcell`), for every argument. `refine`
+`targetcellContractAt` at `targetcellA`), for every argument. `refine`
@@ DispatchBundle.targetcell and denseDispatch's htarget (both):
-    targetcellContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
+    targetcellContractAt (Int64.ofInt targetcellA) rows g gw lab ptn labv ptnv level tcLevel hint
+      M dnSz dn R ra
-theorem entry_targetcell : denseTargetcell = Int64.ofInt targetcellA := by
+theorem entry_targetcell : denseTargetcell = Int64.ofInt 0x4091b0 := by
--- Lib/Target.lean
-def targetcellContract {n : Nat} (rows …) … (ra : Int64) : Prop :=
-  ProcSpec denseImage denseTargetcell ra
+def targetcellContractAt (entry : Int64) {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
+    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
+    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
+  ProcSpec denseImage entry ra
     (pre and post unchanged)
+/-- `targetcellContractAt` at gcc's `targetcell` (`denseTargetcell`). -/
+abbrev targetcellContract {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
+    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
+    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
+  targetcellContractAt denseTargetcell rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
```
(Exact patch: `git -C ~/track3-scratch/wt-tk0 diff 05d157e8 9d2dcb8e`; the DenseDispatch
docstring rewrap is in `c492e615`.)

### Built (scratch `~/track3-scratch/tk0`), all OK
`Track4.Lib.Target` (6.6 s), `Fn.Maketargetcell` (63 s), `Fn.TargetcellCore` (351 s, unchanged
source, rebuilt as a dependent of Lib.Target), `Fn.Targetcell` (201 s), `Lib.Dispatch` (2.5 s),
`Fn.DenseDispatch` (3.6 s), `Fn.Search.Firstpath.ChooseCall` (4.9 s) and its whole import chain.
Wall time 18 min for `lake build Fn.Targetcell Fn.DenseDispatch Fn.Search.Firstpath.ChooseCall`,
but inflated: the `tmpl` .lake was stale relative to 05d157e8 (Lib.NautyState, Fn.Calloc 239 s,
all of Fn/Refine*, Refine1* rebuilt before any of my edits mattered). Cost of the edits alone:
everything importing `Lib.Target` (TargetcellCore 6 min, Targetcell 3.5 min, Maketargetcell 1 min,
all of Search and Final); the switch triggers that rebuild anyway (L0 change).

## 2. (B) Guard composition (`Fn/T3Targetcell/Plumb.lean`, namespace `Track3.Targetcell`), proved

Reuses `Track3.Refine.{GuardMem, GuardOk, Agree, guardOk_of_mem, pr_foc', dyn_cap}` by import
(`T3Refine.Plumb` imports only `PlumbDefs` and `Lib.Refine`, so this is cheap).
```lean
abbrev oldTargetcellA : Int := 0x4091b0
def TPre (rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra) (t : MachineData) : Prop  -- the contract's pre
def TPost (…) (os : OS) (t : MachineData) (os' : OS) (s : MachineData) : Prop                       -- its post
theorem targetcellContractAt_eq (entry : Int64) : targetcellContractAt entry … =
    ProcSpec denseImage entry ra (fun _ t => TPre … t) (TPost …) := rfl
def FastContract (…) (fast : Int64) : Prop :=
  ProcSpec denseImage fast ra (fun _ t => TPre … t ∧ GuardMem n M t.dmem ∧ FastRegs n M t) (TPost …)
theorem contract_of_guard (entry fast : Int64)
    (hguard : ∀ t, TPre … t → Eventually (step1 denseImage.exe)
      (fun st => Agree t st.data ∧ (st.pc = Int64.ofInt oldTargetcellA ∨
        (st.pc = fast ∧ GuardMem n M st.data.dmem ∧ FastRegs n M st.data))) ⟨t, entry⟩)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) …)
    (hfast : FastContract … fast) :
    targetcellContractAt entry …
theorem tguard_cells … (h : m =⋆ RetCell ra r ⋆ (Reserve 200 r ⋆ TArgs r …)) :
    ∃ vn vM nb, vn.setWidth 32 = BitVec.ofInt 32 n ∧ vM.setWidth 32 = BitVec.ofInt 32 M ∧
      nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧ (three 0 ≤ size < 2^64) ∧
      (∃ F, m =⋆ Eq ((Int.toBytes 8 vn.toInt).At (r + 24#64)) ⋆ F) ∧
      (∃ F, m =⋆ Eq ((Int.toBytes 8 vM.toInt).At (r + 16#64)) ⋆ F) ∧ (∃ F, m =⋆ naugraphR.At nb ⋆ F)
theorem tpre_guardOk (hp : TPre … t) (hg : GuardMem n M t.dmem) :
    ∃ nb, nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧ GuardOk n M nb ∧ ∃ F, t.dmem =⋆ naugraphR.At nb ⋆ F
```
`FastRegs n M d := d.regs.rax.toBitVec = BitVec.ofNat 64 n ∧ d.regs.r10.toBitVec = BitVec.ofNat 64 M`:
unlike t3_refine, the fast path READS the guard's `rax` (n) and `r10` (m) (H's F path uses
`rax` as n, the prologue stores `r10` to `T_M`), so the guard's fast exit carries them.
(`FastRegs` is in commit `c492e615`; the lead's merge 0ed54ede predates it.)

## 3. (C) State relation and Seg statements (Tier A), statements only

L0: `python3 -I P/../gen/gen_dense.py ~/track3-scratch/ta/build-1/dense ~/track3-scratch/tk0-l0/Dense`
(same sha `c6b654f9…` as the frozen frame): 58 chunks; chunk054 byte-identical to the committed one
(Code00..07 textually identical but for the sha line); chunk055 `t3_pad0`; **chunk056 =
t3_targetcell `[0x40a000, 0x40a2fd)` in `Code08.lean`**; chunk057 `t3_free`. Literal program:
`python3 -I T3/tools/chunk2prog.py Code08.lean chunk056 t3tcProg Track3.Targetcell` ->
`Prog.lean`. Directive listing: `~/track3-scratch/tk0-l0/prog/idx.txt`.

Program points (directive indices, labels included): `kG 0`, `kFast 9`, `kHyes 18`, `kHno 21`,
`kF 25`, `kSentry 38`, `kS 62`, `kSscan 69`, `kSnext 74`, `kSdone 77`, `kIinit 82`, `kI 87`,
`kIdone 96`, `kR 98`, `kP 123`, `kW 139`, `kW1 144`, `kW1x 154`, `kW2 156`, `kW2done 162`,
`kW3 164`, `kW3x 173`, `kW4 177`, `kW5 185`, `kW5x 195`, `kRstore 207`, `kA0 211`, `kA 216`,
`kAdone 225`, `kRet 228`, `kOld 237` (label; `jmp` at 238), `kEnd 239`; the old entry is
`tOld := tA kEnd + -4429` (0x40a2fd - 0x114d = 0x4091b0).

`TP` (fixed per call): `n M level tcLevel : Nat`, `hint : Int`, `r` (entry rsp), `ra`, `g`, `gw`,
`pl pp`, `lab ptn : Nat → Int` (read-only contents), `pW pS pB` (naugraph's blocks),
`vH vM vN` (stack words at r+8/16/24), `Other`. `TP.par : Par` (TM's model input).
`Fx P`: TBounds, the stack words, `lab`/`ptn` ranges, `ptnLast`, alignment, `< 2^47` bounds.
Frame `SF` = `g m lev lab ptn wp nnt ws wpc r15 r14 r13 r12 rbp rbx` at `r - 120 + 8i`.
`Body P s fr = sepList [frame, RetCell, ArgCells, lab, ptn, workperm (n), bucket (n+2),
workset (M), graph (M n), NgPtrs, Other]` (indices 0..10; `rest_*` lemmas for 0,5,6,7).
`AtE` (before the prologue: rsp = r, SavedRegs t), `At` (body: rsp = r - 120, `FrFix`), `FrNnt`
(`T_NNT`, `T_WPC` after `.Ltc_Iinit`), `Done t P res st` (pc = ra, rsp = r+8, SavedRegs,
`eax = res`, `∃ s fr, Body`).

Segment statements (all `def … : Prop` in `Segs.lean`, under `[WellFormedLayout t3tcProg]`; exact
text there, commit `5cb0460e`):

| name | from -> to | model |
|---|---|---|
| `SegG` | kG -> `tOld` or kFast (`GuardPost`: Agree; rax/r10 = sx n/m; the three unsigned compares) | — |
| `SegFast` (interface) | kFast -> ret, `Done t P res` | `run P.par s = some (res, s')` |
| `SegH` | kFast -> ret (`hintOk`) or kHno | `hintOk` |
| `SegHno` | kHno -> kF (r9 = 0, `tcLevel < level`) or kSentry | — |
| `SegF` | kF head -> ret | `first P.par k i` (`k ≥ n - i`) |
| `SegPro` | kSentry -> kS, `MapS P 0 0` | — |
| `SegS` | kS head -> kSdone | `starts P.par k i nnt s.workperm = some (nnt', wp')` |
| `SegSscan` | kSscan head -> kSnext | `cellEnd P.par k j = some j'` |
| `SegSdone` | kSdone -> kRet (nnt = 0, rax = n) or kI (FrNnt, `MapI P 0 nnt`) | — |
| `SegI` | kI head -> kR (`MapR P 1`) | `init P.par nnt k i s` |
| `SegR` | kR head -> kA0 | `rows P.par nnt k v2 s = some s'`, `RInv` |
| `SegRhead` | kR -> kA0 / kP (`MapP … v2 0 0`) / kW1 (`MapW1 … s v2 s w0 w0`) | — |
| `SegP` | kP head -> kRstore (`rdx` = c2') | `pairRow …` |
| `SegW1` | kW1 head -> kW2 | `wRange … = some (lo', hi')` |
| `SegW2` | kW2 head -> kW3 | `wClear hi k w s.ws` |
| `SegW3` | kW3 head -> kW4 (`MapW4 … v2 0 0`) | `wFill … = some ws'` |
| `SegW4` | kW4 head -> kRstore | `winRow …` |
| `SegW5` | kW5 head -> kW5x | `winWords …` |
| `SegRstore` | kRstore -> kR (`bucket[v2] = c2`, v2+1) | — |
| `SegA` | kA0 -> kRet (`eax = workperm[argmax …]`) | `argmax s.bucket nnt nnt 1 0 (s.bucket 0)` |
| `SegRet` | kRet -> ret | — |

`RInv P nnt v2 s` (rows invariant, Segs.lean): `1 ≤ nnt`, `2 nnt ≤ n`, `1 ≤ v2 ≤ nnt`, every
start `0 ≤ wp v`, `wp v + 1 < n`, `ptn[wp v] > level`; `wp (nnt+v) = lab[wp v]`;
`0 ≤ bucket v ≤ v2` (inductive: a row adds ≤ 1 to earlier counts and stores c2 ≤ v2).
**Needs from TM (pure side):** after `starts`, `2 nnt ≤ n` and the starts' facts above
(each nonsingleton cell has ≥ 2 positions); I takes `2 nnt ≤ n` and `wp v ∈ [0, n)` as hypotheses.

## 4. What is proved
- (A): all five edits; every downstream module built (§1).
- (B): `contract_of_guard`, `TPre.agree`, `TPost.agree`, `tguard_cells`, `tpre_guardOk`.
- (C): definitions, focus/load/store lemmas (`lab_load ptn_load wp_load bucket_load ws_load g_load
  fr_load fr_load' ret_load args_get ng_get wp_store bucket_store ws_store fr_store fr_store'`).

## 5. Pitfalls
- Field names that equal a structure parameter (`FrNnt.nnt` with parameter `nnt`) fail to
  elaborate ("Application type mismatch"); hence `FrNnt.cnt`.
- H and F run BEFORE the prologue and return directly: their Seg statements use `AtE`
  (rsp = r, `SavedRegs t d`), not `At`. H/F write only rax, r9, r10, r11, flags.
- `bit c` in the model is `(1#64 <<< 63) >>> (c % 64)`; the asm's mask is `movabsq $MIN; shrq %cl`
  (count `cl & 63`), so `MapP.rsi = bit a` needs `a % 64 = (a mod 2^64) & 63`: immediate.
- Bottom-tested loops (P, W4, W5): heads are reached only with `v1 < v2` / `w ≤ hi`; the Seg
  statements take that as a hypothesis.
- A scratch-L0 mirror must keep the hand-written `Dense/{Basic,Layout,Transfer}.lean` (gen_dense.py does not emit them) and must drop stale generated files of the old L0 (`Code10/11`).
- The tmpl .lake is older than 05d157e8: the first build in a new scratch rebuilds Lib.NautyState
  and everything downstream (Fn.Calloc alone 4 min).

## 6. Proved after the interim (commits c492e615, 8f07e90c, 49bd74c6)

```lean
-- PlumbGuard.lean (Tier A; its proof is T3Refine/Guard.lean's with n at +24, m at +16)
theorem seg_guard [WellFormedLayout t3tcProg] : SegG
-- Fast.lean (Tier A)
def StartsOk : Prop := ∀ (P : TP) (wp wp' : Nat → Int) (nnt : Nat), Fx P →
    starts P.par P.n 0 0 wp = some (nnt, wp') →
    2 * nnt ≤ P.n ∧ ∀ v < nnt, 0 ≤ wp' v ∧ wp' v + 1 < P.n ∧ P.ptn (wp' v).toNat > P.level
theorem init_spec (Q : Par) (nnt : Nat) : ∀ (k i : Nat) (s : St), nnt - i ≤ k → (ws unchanged) ∧
    (∀ v < nnt, wp v unchanged) ∧ (∀ v, i ≤ v → v < nnt → wp (nnt+v) = Q.lab (s.workperm v).toNat) ∧
    (∀ v < i, wp (nnt+v) unchanged) ∧ (∀ v, i ≤ v → v < nnt → bucket v = 0) ∧ (∀ v < i, bucket v unchanged)
theorem seg_fast_of [WellFormedLayout t3tcProg] (hst : StartsOk) (hH : SegH) (hHno : SegHno)
    (hF : SegF) (hPro : SegPro) (hS : SegS) (hSdone : SegSdone) (hI : SegI) (hR : SegR)
    (hA : SegA) (hRet : SegRet) : SegFast
-- ContractGuard.lean (Tier C; imports Dense.All of the c6b654f9 L0)
theorem chunk056_eq : chunk056 = t3tcProg := by decide
theorem t3tc_entry : (letI := chunk056_layout; chunk056.toExecutable.addrOf 0) = Int64.ofInt 0x40a000
theorem t3tc_old : (letI := chunk056_layout; chunk056.toExecutable.addrOf 239 + -4429) = Int64.ofInt oldTargetcellA
theorem t3tc_fast : (letI := chunk056_layout; chunk056.toExecutable.addrOf 9) = Int64.ofInt 0x40a038
theorem dense_tguard (t) (hpre : TPre … t) : Eventually (step1 denseImage.exe)
    (fun st => Agree t st.data ∧ (st.pc = Int64.ofInt oldTargetcellA ∨
      (st.pc = Int64.ofInt 0x40a038 ∧ GuardMem n M st.data.dmem ∧ FastRegs n M st.data)))
    ⟨t, Int64.ofInt 0x40a000⟩
theorem t3tc_contract_of_fast
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows … ra)
    (hfast : FastContract rows … ra (Int64.ofInt 0x40a038)) :
    targetcellContractAt (Int64.ofInt 0x40a000) rows … ra
```
`seg_fast_of` therefore leaves the block agents exactly SegH, SegHno, SegF, SegPro, SegS,
SegSdone, SegI, SegR, SegA, SegRet (SegSscan, SegRhead, SegP, SegW1..5, SegRstore are only
inside SegS/SegR), plus TM's `StartsOk`. **SegSscan is not used by seg_fast_of** (it is SegS's
business).

Scratch L0 project for Tier C: `~/track3-scratch/tk0g` (its .lake a reflink copy of tk0's),
srcDir `~/track3-scratch/tk0-mirror`: symlinks to wt-tk0's `P/Track4/*`, and `Track4/Dense/` a
real directory holding symlinks to wt-tk0's hand-written Dense files (`Basic`, `Layout`,
`Transfer`) overlaid by the 20 generated files of `~/track3-scratch/tk0-l0/Dense`. The old
`Code10.lean`/`Code11.lean` links were removed: the new L0 has 10 code groups. Measured:
`lake build Fn.T3Targetcell.ContractGuard` after the L0 change took 282 s wall (all of Dense,
Lib.NautyState, Calloc, …, Lib.Target, Lib.Refine).

## 7. What is left (exact plan)

1. **Tier-B entry** (new file, imports Plumb + State):
   `theorem tc_entry (hp : TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t)
   (hg : GuardMem n M t.dmem) (hfr : FastRegs n M t) : ∃ (P : TP) (s : St) (fr : SF → Int),
   Fx P ∧ AtE t P s fr t ∧ MapE P t ∧ P.n = n ∧ P.M = M ∧ P.level = level ∧ P.tcLevel = tcLevel ∧
   P.hint = hint ∧ P.r = t.regs.rsp.toBitVec ∧ P.ra = ra ∧ P.gw = gw ∧
   (∀ i < n, P.lab i = labv[i]!) ∧ (∀ i < n, P.ptn i = ptnv[i]!) ∧ (∀ v < n, SetRep (fun w => gw (M*v+w)) M rows[v]!) ∧ ExitOk …`.
   Ingredients: `tpre_guardOk` (GuardOk: the blocks are big enough), `T3Refine/Entry.lean`'s
   `dyn_split`, `reserve_split` (`192 ≤ d` there; here 120 of 200: the frame `Owned 120 (r-120)`
   -> `frameR` as in `frame_of_owned`, the remaining 80 bytes go to `Other`), `NgRest`/`ng_split`
   (the three pointer cells -> `NgPtrs`; the size cells and `dnwork` stay in `Other`), PartAt ->
   two `CellsAt 4`, GraphAt -> `CellsAt 8 g (wd gw)`, ArgInt ×3 -> `ArgCells`. `Fx`'s `< 2^47`
   bounds from `DynBlock.bound`, `GraphAt`/`PartAt` (check that the latter give them; else add to
   the entry the facts track 4's targetcell proof used).
2. **Tier-B exit**: `Done t P res st` with `Other` as built by the entry and
   `res = targetcell ⟨rows⟩ labv ptnv level tcLevel hint` -> `TPost … os t os st.data`
   (`dyn_join` back to `DynBlock`s with the same `b`, `Owned 8 r` from `RetCell`, `Reserve 200`).
3. **Tier C `hfast`**: `FastContract … (Int64.ofInt 0x40a038)` from `SegFast` transported by the
   `key`/`chunk056_eventually'` pattern (as in `dense_tguard`; rewrite `t3tc_fast`), the entry,
   TM's `run_targetcell` (it gives `run P.par s = some (targetcell …, s')`), the exit.
4. **`dense_t3_targetcell_spec`** in `Fn/T3Targetcell/Contract.lean` (imports ContractGuard and the
   hfast file; NOT Fn/Targetcell or Fn/Maketargetcell):
   `(hold : targetcellContractAt (Int64.ofInt oldTargetcellA) …) : targetcellContractAt
   (Int64.ofInt targetcellA) …` := `t3tc_contract_of_fast … hold hfast` (after the switch
   `targetcellA = 0x40a000`, so the entries agree by `rfl`/`show`).
5. **The switch**: §1 (two lines plus the import), then regenerate `P/Track4/Dense` from
   `c6b654f9` and rebuild Final (the lead).
