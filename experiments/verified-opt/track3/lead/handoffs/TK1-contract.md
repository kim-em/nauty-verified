# TK1: composition of `t3_targetcell`'s proof (entry, exit, hfast, dense_t3_targetcell_spec)

Status: FINAL. Items 1-4 of TK0 §7 PROVED, and closed with every Seg plugged in (on 7a23b23e):
`dense_t3_targetcell_spec'` has one hypothesis left, `hfx : ∀ P, FxW P → Fx P`, which is
provable (and is passed in the switch) once the three unprovable fields `bG bL bP` are deleted
from the frozen `Fx` (§2). No sorry, no native_decide; `#print axioms` of
`dense_t3_targetcell_spec'`, `dense_t3_targetcell_spec`, `tc_fast`, `tc_mem`, `tc_exit`, `tc_fx`,
and (in the switched private copy) `Track4.Targetcell.dense_targetcellA_spec`,
`dense_maketargetcell_spec`: [propext, Classical.choice, Quot.sound].
Item 5: the switch is an exact 68-line diff (§5), built in a private worktree: OK.
Also per the lead's message: `seg_fast_of'` (SegS'/SegSdone' for SegS/SegSdone) in the new file
`ContractFast.lean`.

Built in `~/track3-scratch/tk1` (srcDir = W's P):
`lake build Track4.Fn.T3Targetcell.Contract` OK. Times: Entry ~3 s, Exit 2.3 s, FastC 1.5 s,
Contract 1.4 s (first build of the deps ContractGuard/Fast/T3Refine.{Entry,Exit} in a fresh
mkscratch: a few minutes). Axioms check file: `~/track3-scratch/tk1/ax.lean`
(`lake env lean ax.lean`).

## 1. Files (new, `P/Track4/Fn/T3Targetcell/`, namespace `Track3.Targetcell`; not committed)
| file | tier | imports | content |
|---|---|---|---|
| `Entry.lean` | B | Plumb, State, T3Refine.Entry | 120-byte frame (`tfrTiles`, `tfr_cells_owned`, `tfr_owned_cells`, `tframe_of_owned`, `towned_of_frame`), `treserve_split`, `tcells8_ofInt`, `tOther`, `tP`, `tS`, **`tc_mem`**, `FxW`, `SegFastW`, `ofInt_toNat_of`, **`tc_fx`** |
| `Exit.lean` | B | Entry, T3Refine.Exit | **`tc_exit`** |
| `FastC.lean` | C | ContractGuard, Exit, PureMain | **`tc_fast`** |
| `ContractFast.lean` | A | Fast, SegS, SegSdone | **`seg_fast_of'`** (Fast.seg_fast_of's proof with `SegS'`, `SegSdone'`) |
| `Contract.lean` | C | FastC, ContractFast, all Seg files, StartsOk | `SegsOk`, **`segsOk`** (closed), `segFastW_of`, `dense_t3_targetcell_spec_of`, `dense_t3_targetcell_spec`, **`dense_t3_targetcell_spec'`** |

No file imports Fn/Targetcell or Fn/Maketargetcell. Reused from T3Refine by import:
`dyn_split`, `dyn_join`, `NgRest`, `ng_split`, `Tails`, `EnDF`, `cell8_nat`, `cells8_ofInt`,
`sep_cast`, `pr_foc'`, `dyn_cap`, `guardOk_of_mem`.

## 2. The one gap found: `Fx`'s `bG`, `bL`, `bP` are not provable from the contract
The frozen `Fx` (State.lean:150-152) asks `P.g.toNat + 8 * (P.M * P.n) ≤ 2^47`,
`P.pl.toNat + 4 * P.n ≤ 2^47`, `P.pp.toNat + 4 * P.n ≤ 2^47`. `targetcellContractAt`'s
precondition gives no bound on `g`, `lab`, `ptn` (`GraphAt`, `PartAt` are bare `CellsAt`, which may
wrap; `Heap`'s `≤ 2^47` is about the heap only). No Seg proof reads them: a grep of every
`Seg*.lean` (as of this session) shows only `hfx.{Mlt, lab, levlt, nM, nlt, ptn, ptnLast}`
(`bW bB bS` are provable from `DynBlock` and are proved in `tc_fx`).
So the composition is over
```lean
structure FxW (P : TP) : Prop  -- Fx without bG, bL, bP (same field names and order otherwise)
def SegFastW [WellFormedLayout t3tcProg] : Prop :=   -- SegFast with FxW for Fx
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (res : Nat) (s' : St),
    FxW P → AtE t P s fr d → MapE P d → run P.par s = some (res, s') →
    Eventually (step1 t3tcProg.toExecutable) (Done t P res) ⟨d, tA kFast⟩
```
and the top theorem takes `hfx : ∀ P, FxW P → Fx P`. **Fix (lead, frozen file):** delete the
three fields from `Fx` (diff in §5); then `hfx` is
`fun _ h => ⟨h.n0, h.nlt, h.nM, h.M0, h.Mlt, h.levlt, h.tclt, h.hintlt, h.hintge, h.vH, h.vM,
h.vN, h.lab, h.ptn, h.ptnLast, h.al, h.bW, h.bB, h.bS⟩`. Tell the block agents not to use
`bG/bL/bP` (none does now). (Alternative if a Seg proof ever needs them: impossible from the
contract; it would have to avoid pointer compares on g/lab/ptn.)

## 3. Statements
```lean
-- Entry.lean
def tOther (n M : Nat) (r : BitVec 64) (nb : NaugraphF → Int) (R : Mem 64 → Prop) :=
  Owned 80 (r - 200#64) ⋆ (NgRest nb ⋆ (Tails n M nb ⋆ (Heap ⋆ R)))
def tP (n M level tcLevel : Nat) (hint : Int) (r : BitVec 64) (ra : Int64) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp : BitVec 64) (labv ptnv : Array Nat) (nb : NaugraphF → Int)
    (vH vM vN : BitVec 64) (R : Mem 64 → Prop) : TP   -- lab := arrInt labv, ptn := arrInt ptnv,
    -- pW/pS/pB := BitVec.ofInt 64 (nb .workperm/.workset/.bucket), Other := tOther n M r nb R
def tS (wp bk ws : Nat → Int) : St := { workperm := wp, bucket := bk, ws := fun i => BitVec.ofInt 64 (ws i) }
theorem treserve_split (r) : Reserve 200 r = Owned 80 (r - 200#64) ⋆ Owned 120 (r - 120#64)
theorem tc_mem {n} (rows) (g gw pl pp labv ptnv level tcLevel hint M dnSz dn R ra) (r : BitVec 64)
    (m : Mem 64) (hn0 : 0 < n) (hn : n < 2 ^ 30) (hM0 : 0 < M)
    (h : m =⋆ RetCell ra r ⋆ (Reserve 200 r ⋆ TArgs r rows g gw pl pp labv ptnv level hint M dnSz dn R))
    (hg : GuardMem n M m) :
    (∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!) ∧ PartOk n level labv ptnv ∧
      ∃ nb vH vM vN wp bk ws fr, nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧ GuardOk n M nb ∧ EnDF nb ∧
        vH.setWidth 32 = BitVec.ofInt 32 hint ∧ vM.setWidth 32 = BitVec.ofInt 32 (M : Int) ∧
        vN.setWidth 32 = BitVec.ofInt 32 (n : Int) ∧
        m =⋆ Body (tP n M level tcLevel hint r ra g gw pl pp labv ptnv nb vH vM vN R) (tS wp bk ws) fr
theorem tc_fx … (hb : TBounds n M level tcLevel hint) (hpart : PartOk n level labv ptnv)
    (hok : GuardOk n M nb) (hdf : EnDF nb) (hal : r.toNat % 16 = 8) (hvH) (hvM) (hvN) :
    FxW (tP n M level tcLevel hint r ra g gw pl pp labv ptnv nb vH vM vN R)
-- Exit.lean
theorem tc_exit … (hd1 hd2) (hok : GuardOk n M nb) (hdf : EnDF nb) (hvH hvM hvN) (hrows) (hpart)
    (s : St) (fr : SF → Int) (m : Mem 64)
    (h : m =⋆ Body (tP n M level tcLevel hint r ra g gw pl pp labv ptnv nb vH vM vN R) s fr) :
    m =⋆ Owned 8 r ⋆ (Reserve 200 r ⋆ TArgs r rows g gw pl pp labv ptnv level hint M dnSz dn R)
-- FastC.lean
theorem tc_fast (hF : ∀ [WellFormedLayout t3tcProg], SegFastW) {n} (rows g gw lab ptn labv ptnv
    level tcLevel hint M dnSz dn R ra) :
    FastContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra (Int64.ofInt 0x40a038)
-- Contract.lean
structure SegsOk : Prop where
  hst : StartsOk
  hH : ∀ [WellFormedLayout t3tcProg], SegH   -- then hHno hF hPro, hS : SegS', hSdone : SegSdone', hI hR hA hRet
theorem segsOk : SegsOk := ⟨startsOk_ok, segH_ok, segHno_ok, segF_ok, segPro_ok, segS'_ok,
  segSdone'_ok, segI_ok, segR_of segW1_ok segW2_ok segW3_ok segW4_ok, segA_ok, segRet_ok⟩
-- ContractFast.lean
theorem seg_fast_of' [WellFormedLayout t3tcProg] (hst : StartsOk) (hH : SegH) (hHno : SegHno)
    (hF : SegF) (hPro : SegPro) (hS : SegS') (hSdone : SegSdone') (hI : SegI) (hR : SegR)
    (hA : SegA) (hRet : SegRet) : SegFast
theorem segFastW_of (hfx : ∀ P, FxW P → Fx P) (hS : SegsOk) [WellFormedLayout t3tcProg] : SegFastW
theorem dense_t3_targetcell_spec_of (hF : ∀ [WellFormedLayout t3tcProg], SegFastW) {n} (rows …
    ra) (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows … ra) :
    targetcellContractAt (Int64.ofInt 0x40a000) rows … ra
theorem dense_t3_targetcell_spec (hfx : ∀ P, FxW P → Fx P) (hS : SegsOk) {n} (rows … ra)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows … ra) :
    targetcellContractAt (Int64.ofInt 0x40a000) rows … ra
theorem dense_t3_targetcell_spec' (hfx : ∀ P, FxW P → Fx P) {n} (rows … ra) (hold : …) :
    targetcellContractAt (Int64.ofInt 0x40a000) rows … ra   -- := dense_t3_targetcell_spec hfx segsOk …
```
(`0x40a000` is `targetcellA` after the switch, by `rfl`: the switch passes it unchanged.)
`SegsOk`'s field order is `seg_fast_of`'s argument order.

## 4. Proof notes
- `tc_mem` follows `T3Refine.en_mem`: focus NaugraphAt -> `guardOk_of_mem`, `EnDF` from
  `DynBlock.bound`, three `dyn_split`s (n, n+2, M), `ng_split`, GraphAt, PartAt, the frame
  (`tframe_of_owned` on the 120 bytes of `treserve_split`), the three `ArgInt`s; then
  `simp only [Body, items, sepList, tP, tOther, tS, Tails, NgPtrs, ArgCells, sep_emp, cell8_nat,
  tcells8_ofInt]`, `rw [show wd gw = words gw from rfl]`, `ecancel`.
- `tc_fast`: `AtE t P s fr t` with `SavedRegs` by `rfl`s, `MapE` from TPre + FastRegs,
  `run_targetcell … hpart hP rfl rfl rfl rfl rfl hrows (fun _ _ => rfl) (fun _ _ => rfl)`,
  then `key`/`chunk056_eventually'` (as `dense_tguard`) after `rw [denseImage_exe, ← t3tc_fast]`,
  and `lift` as in T3Refine's `fast_spec`.

## 5. The switch (exact diff, checked; NOT applied to shared files)
Three shared files: `State.lean` (frozen; drop `bG bL bP`), `Lib/NautyState.lean` (`targetcellA`),
`Fn/Targetcell.lean` (import + body of `dense_targetcellA_spec`). Nothing in Statement*/Final/,
DenseDispatch, Maketargetcell or Lib/Dispatch changes. Plus: commit my 5 files
(`Entry Exit FastC ContractFast Contract`.lean; P/lakefile needs no new glob) and the asm slot
(`.quad t3_targetcell`, TA), and regenerate nothing (L0 c6b654f9 is already committed).
Patch file: `~/track3-scratch/tk1/switch.diff` (against 7a23b23e; `git apply` from W's root).

Check: private worktree `~/track3-scratch/wt-tk1` (branch `t3/tk1`, reset to 7a23b23e, my files
copied, diff applied), Lake project `~/track3-scratch/tk1w` (srcDirs -> wt-tk1, .lake reflinked
from tk1): `lake build Track4.Fn.T3Targetcell.Contract Track4.Fn.Targetcell
Track4.Fn.DenseDispatch` -> OK (log `~/track3-scratch/tk1w/w2.log`). All Seg files rebuild fine
without `bG bL bP`. Times: first run (incl. everything under Lib.NautyState: Refine*, Maketargetcell
47 s, TargetcellCore 269 s, Targetcell 191 s) 876 s wall; second (State change only: Segs ~1-22 s
each, Targetcell 193 s) 223 s wall. Not built: Search, Final (the lead).
Downstream note (TK0 §1): `Fn/Harness/Entry.piece_split` is a `decide` on `.data` and must see the
slot `0x40a000` in the committed L0; Search/Final use `targetcellA` symbolically.

```diff
diff --git a/experiments/verified-opt/track4/proof/Track4/Fn/T3Targetcell/State.lean b/experiments/verified-opt/track4/proof/Track4/Fn/T3Targetcell/State.lean
index 0cbe4c58..cc5d8480 100644
--- a/experiments/verified-opt/track4/proof/Track4/Fn/T3Targetcell/State.lean
+++ b/experiments/verified-opt/track4/proof/Track4/Fn/T3Targetcell/State.lean
@@ -125,8 +125,8 @@ def TP.par (P : TP) : Par :=
 @[simp] theorem TP.par_ptn (P : TP) : P.par.ptn = P.ptn := rfl
 
 /-- The run's fixed facts: `TBounds`, the stack words of `hint`, `m`, `n`, `PartOk`'s facts on
-the contents (as `Int`s), the alignment and the address-space bounds the code's 64-bit address
-arithmetic needs (the blocks and arrays end below `2^47`, as `DynBlock` and the graph give). -/
+the contents (as `Int`s), the alignment and the address-space bounds of naugraph.c's three
+blocks (they end below `2^47`, as `DynBlock` gives). -/
 structure Fx (P : TP) : Prop where
   n0 : 0 < P.n
   nlt : P.n < 1073741824
@@ -147,9 +147,6 @@ structure Fx (P : TP) : Prop where
   bW : P.pW.toNat + 4 * P.n ≤ 2 ^ 47
   bB : P.pB.toNat + 4 * (P.n + 2) ≤ 2 ^ 47
   bS : P.pS.toNat + 8 * P.M ≤ 2 ^ 47
-  bG : P.g.toNat + 8 * (P.M * P.n) ≤ 2 ^ 47
-  bL : P.pl.toNat + 4 * P.n ≤ 2 ^ 47
-  bP : P.pp.toNat + 4 * P.n ≤ 2 ^ 47
 
 /-! ## The frame -/
 
diff --git a/experiments/verified-opt/track4/proof/Track4/Fn/Targetcell.lean b/experiments/verified-opt/track4/proof/Track4/Fn/Targetcell.lean
index 0265f582..12b69b65 100644
--- a/experiments/verified-opt/track4/proof/Track4/Fn/Targetcell.lean
+++ b/experiments/verified-opt/track4/proof/Track4/Fn/Targetcell.lean
@@ -3,6 +3,7 @@ import Track4.Fn.TargetcellCore
 import Track4.Fn.Maketargetcell
 import Track4.Lib.RomInv
 import Track4.Fn.Isautom
+import Track4.Fn.T3Targetcell.Contract
 import Kraken.Tactics
 import Kraken.X64.OmniSemantics
 import Kraken.X64.SysV
@@ -2684,9 +2685,14 @@ theorem dense_targetcellA_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
     (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
     (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
     targetcellContractAt (Int64.ofInt targetcellA) rows g gw lab ptn labv ptnv level tcLevel hint
-      M dnSz dn R ra := by
-  rw [show Int64.ofInt targetcellA = denseTargetcell from Fn.Mtc.oldTargetcell_entry]
-  exact dense_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
+      M dnSz dn R ra :=
+  Track3.Targetcell.dense_t3_targetcell_spec'
+    (fun _ h => ⟨h.n0, h.nlt, h.nM, h.M0, h.Mlt, h.levlt, h.tclt, h.hintlt, h.hintge, h.vH, h.vM,
+      h.vN, h.lab, h.ptn, h.ptnLast, h.al, h.bW, h.bB, h.bS⟩)
+    rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
+    (by rw [show Int64.ofInt Track3.Targetcell.oldTargetcellA = denseTargetcell from
+          Fn.Mtc.oldTargetcell_entry]
+        exact dense_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)
 
 /-- `maketargetcell` (chunk 33, `0x406020`) meets `maketargetcellContract`, calling
 `targetcell` through its function-pointer argument. -/
diff --git a/experiments/verified-opt/track4/proof/Track4/Lib/NautyState.lean b/experiments/verified-opt/track4/proof/Track4/Lib/NautyState.lean
index 825c9763..d24f42fd 100644
--- a/experiments/verified-opt/track4/proof/Track4/Lib/NautyState.lean
+++ b/experiments/verified-opt/track4/proof/Track4/Lib/NautyState.lean
@@ -59,7 +59,7 @@ abbrev updatecanA : Int := 0x407be0
 abbrev refineA : Int := 0x4098c0  -- track 3: t3_refine (the old refine at 0x407d10 is its fallback)
 abbrev refine1A : Int := 0x4087e0
 abbrev cheapautomA : Int := 0x4090d0
-abbrev targetcellA : Int := 0x4091b0
+abbrev targetcellA : Int := 0x40a000
 abbrev naugraphFreedynA : Int := 0x407980
 abbrev naugraphCheckA : Int := 0x409150
 abbrev emitGeneratorA : Int := 0x401fe0
```

## 6. Pitfalls
- `Track3.Refine.wd` and `Track3.Targetcell.wd` are different constants (rfl-equal):
  `T3Refine.cells8_ofInt` does not fire on Targetcell's `wd`; use `tcells8_ofInt`.
  `simp only [wd, words]` made no progress there; `rw [show wd gw = words gw from rfl]` works.
- `ecancel` on the final TArgs goal (left-nested `Owned 80 ⋆ Owned 120` from `treserve_split`)
  panics (`Expr.appFn!`): `simp only [sep_assoc]`, `simp only [sep_emp] at h`,
  `refine sep_cast ?_ h; ac_rfl`.
- `omega` does not look inside structures: `have := hdf.w0` before using `EnDF` bounds.
