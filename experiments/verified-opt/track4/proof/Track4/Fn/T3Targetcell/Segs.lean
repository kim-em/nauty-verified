import Track4.Fn.T3Targetcell.State

/-!
# `t3_targetcell`'s segment statements (Tier A)

One `Prop` per segment between the program points of `State.lean` (directive indices `k*` of
`t3tcProg`), for any layout (`[WellFormedLayout t3tcProg]`), against TM's model (`Model.lean`).
Statements only: each is proved in its own file by the block agents. The composition:

```
kG --SegG--> tOld (guard fails: Tier C, the old targetcell)  |  kFast (rax n, r10 m, GuardMem)
kFast --SegFast--> ret                          (= the segments below; model: `run P.par s`)
  kFast --SegH--> ret (hint)        | kHno
  kHno --SegHno--> kF (r9 = 0)      | kSentry
  kF --SegF--> ret                  (model: first)
  kSentry --SegPro--> kS
  kS --SegS--> kSdone               (model: starts; inner head kSscan --SegSscan--> kSnext)
  kSdone --SegSdone--> kRet (nnt = 0, eax = n) | kI
  kI --SegI--> kR (v2 = 1)          (model: init)
  kR --SegR--> kA0                  (model: rows), from one iteration:
     kR --SegRhead--> kA0 (v2 ≥ nnt) | kP (two-position cell) | kW1 (window)
     kP --SegP--> kRstore           (model: pairRow)
     kW1 --SegW1--> kW2             (model: wRange)
     kW2 --SegW2--> kW3             (model: wClear)
     kW3 --SegW3--> kW4             (model: wFill)
     kW4 --SegW4--> kRstore         (model: winRow; inner kW5 --SegW5--> kW5x, model: winWords)
     kRstore --SegRstore--> kR      (bucket[v2] = c2, v2 + 1)
  kA0 --SegA--> kRet                (model: argmax; eax = workperm[v1])
  kRet --SegRet--> ret
```

Conventions. A model function that returns `none` when its fuel runs out (`starts`, `cellEnd`,
`wRange`, `wFill`, `rows`'s inner ones) needs no fuel hypothesis: the segment takes its `some`
result. The others (`first`, `init`, `pairRow`, `wClear`, `winWords`, `winRow`, `rows`,
`argmax`) return their accumulator, so the segment takes a fuel bound `trip count ≤ k`. Facts
about the model state the code needs and that are global to a loop are hypotheses (`Fx`,
`RInv`); the composer gets them from the pure side (TM) or from the previous segment. The
interface for Tier B/C is `SegG` and `SegFast`; everything else is a suggestion for the block
agents, who may strengthen a hypothesis or weaken a post under a new name (say so in the
handoff), as long as `SegFast` still follows.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (Agree workpermSzA bucketSzA worksetSzA)

/-! ## The rows loop's invariant -/

/-- At `.Ltc_R` with row `v2` next (`1 ≤ v2 ≤ nnt`): the starts `workperm[0 .. nnt-1]` are the
starts of nonsingleton cells (so `s + 1 < n` and `ptn[s] > level`), their first vertices are
cached in `workperm[nnt ..]`, `2 nnt ≤ n`, and every count is in `[0, v2]` (each row adds at
most one to the counts of the earlier cells and stores its own count `≤ v2`). -/
structure RInv (P : TP) (nnt v2 : Nat) (s : St) : Prop where
  nnt1 : 1 ≤ nnt
  nnt2 : 2 * nnt ≤ P.n
  v21 : 1 ≤ v2
  v2n : v2 ≤ nnt
  wpS : ∀ v < nnt, 0 ≤ s.workperm v ∧ s.workperm v + 1 < P.n ∧
    P.ptn (s.workperm v).toNat > P.level
  wpC : ∀ v < nnt, s.workperm (nnt + v) = P.lab (s.workperm v).toNat
  bk : ∀ v < nnt, 0 ≤ s.bucket v ∧ s.bucket v ≤ v2

section Segs
variable [WellFormedLayout t3tcProg]

/-! ## The guard and the fast path (the interface for Tier B/C) -/

/-- Where the guard leaves `t3_targetcell` (as `T3Refine.GuardPost`, plus the registers the fast
path reads: `rax` = n, `r10` = m, sign-extended). -/
def GuardPost (t : MachineData) (vn vM wp bk ws : BitVec 64) (st : MachineState) : Prop :=
  Agree t st.data ∧
    (st.pc = tOld ∨
     (st.pc = tA kFast ∧
      st.data.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32) ∧
      st.data.regs.r10.toBitVec = BitVec.signExtend 64 (vM.setWidth 32) ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ wp.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32) + 2#64).toNat ≤ bk.toNat ∧
      (BitVec.signExtend 64 (vM.setWidth 32)).toNat ≤ ws.toNat))

/-- **The guard** (`kG` to `tOld` or `kFast`), from the stack words of `n` (`rsp + 24`) and `m`
(`rsp + 16`) and the three size statics, each a focused cell with its own frame. -/
def SegG : Prop :=
  ∀ (t : MachineData) (vn vM wp bk ws : BitVec 64) (F1 F2 F3 F4 F5 : Mem 64 → Prop),
    (t.dmem =⋆ Eq ((Int.toBytes 8 vn.toInt).At (t.regs.rsp.toBitVec + 24#64)) ⋆ F1) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 vM.toInt).At (t.regs.rsp.toBitVec + 16#64)) ⋆ F2) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 wp.toInt).At workpermSzA) ⋆ F3) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F4) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 ws.toInt).At worksetSzA) ⋆ F5) →
    Eventually (step1 t3tcProg.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨t, tA kG⟩

/-- **The fast path** (`kFast` to the `ret`): from the state after the guard (`AtE`, `MapE`),
the routine returns the model's result. `hrun` is the pure side's `run_targetcell` (TM). -/
def SegFast : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (res : Nat) (s' : St),
    Fx P → AtE t P s fr d → MapE P d → run P.par s = some (res, s') →
    Eventually (step1 t3tcProg.toExecutable) (Done t P res) ⟨d, tA kFast⟩

/-! ## H and F (before the prologue) -/

/-- **H** (`kFast` to `ret` or `.Ltc_H_no`): `return hint` if `hintOk`. -/
def SegH : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (hintOk P.par ∧ Done t P P.hint.toNat st) ∨
        (¬ hintOk P.par ∧ st.pc = tA kHno ∧ AtE t P s fr st.data ∧ MapE P st.data))
      ⟨d, tA kFast⟩

/-- **`.Ltc_H_no`**: `level > tc_level` to F's head (`r9 = 0`), else to the prologue. -/
def SegHno : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (P.tcLevel < P.level ∧ st.pc = tA kF ∧ AtE t P s fr st.data ∧ MapE P st.data ∧
          st.data.regs.r9.toBitVec = 0#64) ∨
        (P.level ≤ P.tcLevel ∧ st.pc = tA kSentry ∧ AtE t P s fr st.data ∧ MapE P st.data))
      ⟨d, tA kHno⟩

/-- **F** (head `.Ltc_F`, `r9` = i): the first nonsingleton position from `i`, or `0`. -/
def SegF : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k i : Nat),
    Fx P → AtE t P s fr d → MapE P d → d.regs.r9.toBitVec = BitVec.ofNat 64 i →
    i ≤ P.n → P.n - i ≤ k →
    Eventually (step1 t3tcProg.toExecutable)
      (Done t P (if first P.par k i = P.n then 0 else first P.par k i))
      ⟨d, tA kF⟩

/-! ## The body -/

/-- **The prologue** (`.Ltc_Sentry` to `.Ltc_S`): six pushes, `subq $72`, the frame's constant
slots (`FrFix`), Map S with `i = nnt = 0`. -/
def SegPro : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kS ∧ ∃ fr', At t P s fr' st.data ∧ MapS P 0 0 st.data)
      ⟨d, tA kSentry⟩

/-- **S** (head `.Ltc_S`, `rax` i, `rbp` nnt): the starts of the nonsingleton cells from `i`
into `workperm[nnt ..]`. -/
def SegS : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k i nnt nnt' : Nat)
    (wp' : Nat → Int),
    Fx P → At t P s fr d → MapS P i nnt d → i ≤ P.n → nnt ≤ i →
    starts P.par k i nnt s.workperm = some (nnt', wp') →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kSdone ∧ At t P { s with workperm := wp' } fr st.data ∧
        ∃ i', MapS P i' nnt' st.data)
      ⟨d, tA kS⟩

/-- **S's inner loop** (head `.Ltc_Sscan`, `rax` j): `while (ptn[j] > level) ++j`, to
`.Ltc_S_next` with `rax` the cell's end. -/
def SegSscan : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k j j' nnt : Nat),
    Fx P → At t P s fr d → MapS P j nnt d → j < P.n → cellEnd P.par k j = some j' →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kSnext ∧ At t P s fr st.data ∧ MapS P j' nnt st.data)
      ⟨d, tA kSscan⟩

/-- **`.Ltc_S_done`**: `nnt = 0` to the epilogue with `rax = n`; else `T_NNT`, `T_WPC` and Map I
with `i = 0`. -/
def SegSdone : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (nnt = 0 ∧ st.pc = tA kRet ∧ At t P s fr st.data ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 P.n) ∨
        (nnt ≠ 0 ∧ st.pc = tA kI ∧ ∃ fr', At t P s fr' st.data ∧ FrNnt P fr' nnt ∧
          MapI P 0 nnt st.data))
      ⟨d, tA kSdone⟩

/-- **I** (head `.Ltc_I`, `rax` i): `bucket[i] = 0; workperm[nnt + i] = lab[workperm[i]]`, then
`v2 = 1` at `.Ltc_R`. -/
def SegI : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k i nnt : Nat),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapI P i nnt d → i ≤ nnt → 2 * nnt ≤ P.n →
    (∀ v < nnt, 0 ≤ s.workperm v ∧ s.workperm v < P.n) → nnt - i ≤ k →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kR ∧ At t P (init P.par nnt k i s) fr st.data ∧ MapR P 1 st.data)
      ⟨d, tA kI⟩

/-- **R** (head `.Ltc_R`, `rbx` v2): the rows `v2 .. nnt-1`, to `.Ltc_A0`. -/
def SegR : Prop :=
  ∀ (t : MachineData) (P : TP) (s s' : St) (fr : SF → Int) (d : MachineData) (k v2 nnt : Nat),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapR P v2 d → RInv P nnt v2 s → nnt - v2 ≤ k →
    rows P.par nnt k v2 s = some s' →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kA0 ∧ At t P s' fr st.data ∧ RInv P nnt nnt s' ∧
        MapR P nnt st.data)
      ⟨d, tA kR⟩

/-- **A** (`.Ltc_A0` to the epilogue): the first greatest count, `eax = workperm[v1]`. -/
def SegA : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (nnt : Nat),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapR P nnt d → RInv P nnt nnt s →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kRet ∧ At t P s fr st.data ∧
        st.data.regs.rax.toBitVec.setWidth 32 =
          BitVec.ofNat 32 (s.workperm (argmax s.bucket nnt nnt 1 0 (s.bucket 0))).toNat)
      ⟨d, tA kA0⟩

/-- **The epilogue** (`.Ltc_ret` to the `ret`): `eax` is the result. -/
def SegRet : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (res : Nat),
    At t P s fr d → d.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 res →
    Eventually (step1 t3tcProg.toExecutable) (Done t P res) ⟨d, tA kRet⟩

/-! ## Inside R (suggestions for the rows agent) -/

/-- **`.Ltc_R`, one step**: `v2 ≥ nnt` to `.Ltc_A0`; else the cell `s = workperm[v2]` with
`ptn[s+1] ≤ level` (two positions `{lab[s], lab[s+1]}`) to `.Ltc_P` with `v1 = c2 = 0`, or to
`.Ltc_W1` with `j = s`, `wlo = whi = lab[s] >> 6`. -/
def SegRhead : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v2 nnt : Nat),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapR P v2 d → RInv P nnt v2 s →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (nnt ≤ v2 ∧ st.pc = tA kA0 ∧ At t P s fr st.data ∧ MapR P v2 st.data) ∨
        (v2 < nnt ∧ P.ptn ((s.workperm v2).toNat + 1) ≤ P.level ∧ st.pc = tA kP ∧
          At t P s fr st.data ∧
          MapP P nnt (P.lab (s.workperm v2).toNat).toNat (P.lab ((s.workperm v2).toNat + 1)).toNat
            v2 0 0 st.data) ∨
        (v2 < nnt ∧ P.level < P.ptn ((s.workperm v2).toNat + 1) ∧ st.pc = tA kW1 ∧
          At t P s fr st.data ∧
          MapW1 P (s.workperm v2).toNat v2 (s.workperm v2).toNat
            ((P.lab (s.workperm v2).toNat).toNat / 64) ((P.lab (s.workperm v2).toNat).toNat / 64)
            st.data))
      ⟨d, tA kR⟩

/-- **P** (head `.Ltc_P`, bottom-tested, `rcx` v1, `rdx` c2): the two-position row, to
`.Ltc_R_store` with `rdx` = the row's count. -/
def SegP : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt a b v2 v1 : Nat) (c2 : Int) (bk' : Nat → Int) (c2' : Int),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapP P nnt a b v2 v1 c2 d → RInv P nnt v2 s →
    v1 < v2 → v2 < nnt → a < P.n → b < P.n → 0 ≤ c2 → c2 ≤ v1 → v2 - v1 ≤ k →
    pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2 = (bk', c2') →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kRstore ∧ At t P { s with bucket := bk' } fr st.data ∧
        MapR P v2 st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2')
      ⟨d, tA kP⟩

/-- **W1** (head `.Ltc_W1`, do-while, `rsi` j = the position before `++j`): the word range of
the cell, to `.Ltc_W2` with `w = wlo`, `r10` workset. -/
def SegW1 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k st v2 j lo hi lo' hi' : Nat),
    Fx P → At t P s fr d → MapW1 P st v2 j lo hi d → j + 1 < P.n → lo ≤ hi → hi < P.M →
    wRange P.par k j lo hi = some (lo', hi') →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW2 ∧ At t P s fr st'.data ∧ MapW2 P st v2 lo' lo' hi' st'.data)
      ⟨d, tA kW1⟩

/-- **W2** (head `.Ltc_W2`, `r9` w): `workset[w .. whi] = 0`, to `.Ltc_W3` with `j = s`. -/
def SegW2 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k st v2 w lo hi : Nat),
    Fx P → At t P s fr d → MapW2 P st v2 w lo hi d → lo ≤ w → w ≤ hi + 1 → hi < P.M →
    hi + 1 - w ≤ k →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW3 ∧ At t P { s with ws := wClear hi k w s.ws } fr st'.data ∧
        MapW3 P st v2 st lo hi st'.data)
      ⟨d, tA kW2⟩

/-- **W3** (head `.Ltc_W3`, do-while, `rsi` j): `ADDELEMENT(workset, lab[j])` over the cell, to
`.Ltc_W4` with `v1 = c2 = 0`. -/
def SegW3 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt st v2 j lo hi : Nat) (ws' : Nat → BitVec 64),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapW3 P st v2 j lo hi d → j < P.n →
    wFill P.par k j s.ws = some ws' →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW4 ∧ At t P { s with ws := ws' } fr st'.data ∧
        MapW4 P nnt lo hi v2 0 0 st'.data)
      ⟨d, tA kW3⟩

/-- **W4** (head `.Ltc_W4`, bottom-tested, `rcx` v1, `rdx` c2): the window row, to
`.Ltc_R_store` with `rdx` = the row's count. -/
def SegW4 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt lo hi v2 v1 : Nat) (c2 : Int) (bk' : Nat → Int) (c2' : Int),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapW4 P nnt lo hi v2 v1 c2 d → RInv P nnt v2 s →
    v1 < v2 → v2 < nnt → lo ≤ hi → hi < P.M → 0 ≤ c2 → c2 ≤ v1 → v2 - v1 ≤ k →
    winRow P.par s.workperm s.ws nnt lo hi v2 k v1 s.bucket c2 = (bk', c2') →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kRstore ∧ At t P { s with bucket := bk' } fr st.data ∧
        MapR P v2 st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2')
      ⟨d, tA kW4⟩

/-- **W5** (head `.Ltc_W5`, bottom-tested, `rsi` w, `r9` s1, `r10` s2) for row `r`: the window's
words, to W4's tail. -/
def SegW5 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt lo hi v2 v1 : Nat) (c2 : Int) (r w : Nat) (s1 s2 : BitVec 64),
    Fx P → At t P s fr d → MapW5 P nnt lo hi v2 v1 c2 r w s1 s2 d → r < P.n →
    w ≤ hi → hi < P.M → hi + 1 - w ≤ k →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kW5x ∧ At t P s fr st.data ∧
        ∃ w', MapW5 P nnt lo hi v2 v1 c2 r w' (winWords P.par s.ws r hi k w s1 s2).1
          (winWords P.par s.ws r hi k w s1 s2).2 st.data)
      ⟨d, tA kW5⟩

/-- **`.Ltc_R_store`**: `bucket[v2] = c2`, `v2 + 1`, back to `.Ltc_R`. -/
def SegRstore : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (nnt v2 : Nat)
    (c2 : Int),
    Fx P → At t P s fr d → MapR P v2 d → d.regs.rdx.toBitVec = BitVec.ofInt 64 c2 →
    v2 < nnt → 2 * nnt ≤ P.n → 0 ≤ c2 → c2 ≤ v2 →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kR ∧ At t P { s with bucket := upd s.bucket v2 c2 } fr st.data ∧
        MapR P (v2 + 1) st.data)
      ⟨d, tA kRstore⟩

end Segs

end Track3.Targetcell
