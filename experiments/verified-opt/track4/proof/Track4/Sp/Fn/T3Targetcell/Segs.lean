import Track4.Sp.Fn.T3Targetcell.State

/-!
# `t3s_targetcell`'s segment statements (for the Kraken agents)

One `Prop` per segment between the program points of `State.lean` (directive indices `k*` of
`t3sProg`), for any layout (`[WellFormedLayout t3sProg]`), against SM's model (`Model.lean`).
Statements only: each is proved in its own file by the block agents. The composition:

```
kG --SegG--> tOld (guard fails: the old targetcell_sg, `hold`)  |  kH (rax n, GuardMemS)
kH --SegFast--> ret                        (model: run)
  kH --SegH--> ret (hint)                  | kHno
  kHno --SegHno--> kF (r9 = 0)             | kB
  kF --SegF--> ret                         (model: first)
  kB --SegPro--> kS                        (six pushes, register set-up, i = nnt = 0)
  kS --SegBody--> ret                      (model: run's B branch)
    kS --SegS--> kScanned                  (model: scan), from one iteration:
      kS --SegShead--> kCell (ptn[i] > level) | kS (singleton, i + 1 < n) | kScanned
      kCell --SegCell0--> kFill            (START[nnt] = i, FIRST[nnt] = lab[i], rbx = i)
      kFill --SegFill--> kFillx            (model: fill)
      kFillx --SegFillx--> kS | kScanned   (SIZE[nnt] = j - i, nnt + 1)
    kScanned --SegScanned--> kRet (nnt = 0, rax = n) | kZ (x = 0)
    kZ --SegZ--> kC                        (model: zero; i = 0, maxcnt = -1, best = 0)
    kC --SegC--> kBest                     (model: cellLoop), from one iteration:
      kC --SegCell--> kC | kBest           (model: cellStep; = the segments below)
        kC --SegChead--> kBest (maxcnt ≥ nnt) | kCnext (d[k] ≤ maxcnt) | kK0 (d[k] = 0) | kN0
        kN0 --SegN0--> kK0 (all singletons) | kFirst      (model: n0Loop)
        kFirst --SegFirst--> kN | kFlush   (STACK[0] = c, hc = run = 1, cur = c)
        kN --SegN--> kFlush                (model: nLoop)
        kFlush --SegFlush--> kK0           (HITS[cur] = i32 (HITS[cur] + run))
        kK0 --SegK0--> kCmp (hc = 0) | kK  (cnt = 0, h = 0, r11 SIZE)
        kK --SegK--> kCmp                  (model: kLoop)
        kCmp --SegCmp--> kCnext            (the best update)
        kCnext --SegCnext--> kC | kBest    (i + 1)
    kBest --SegBest--> kRet                (rax = START[best])
    kRet --SegRet--> ret
```

Conventions (as dense iteration 2). `fill` and `scan` return `none` when their fuel runs out, so
a segment takes their `some` result and needs no fuel hypothesis. `first` takes a fuel bound.
`zero`, `n0Loop`, `nLoop`, `kLoop`, `cellLoop` recurse on the count left (the asm's counter).
Facts the code needs that are global to a loop are hypotheses (`Fx`, `CInv`, `KInv`, `CellOk`):
`CInv` is `PureFacts.scan_facts`' conclusion (with `HITS = 0` on the cells), `CellOk` is
`PureFacts.hitPhase_facts`' conclusion. The interface for the composition is `SegG` and
`SegFast`; everything else is a suggestion for the block agents, who may strengthen a hypothesis
or weaken a post under a new name (say so in the handoff), as long as `SegFast` still follows.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (Agree)

/-- The block statics the guard compares `n` with (`work1_sz` .. `work4_sz`). -/
abbrev work1SzA : BitVec 64 := 0x4343f0#64
abbrev work2SzA : BitVec 64 := 0x4343e0#64
abbrev work3SzA : BitVec 64 := 0x4343d0#64
abbrev work4SzA : BitVec 64 := 0x4343c0#64

/-! ## Loop invariants (design §6) -/

/-- At `.Lsc_C` (the cell loop's level): the scan's facts (`PureFacts.scan_facts`) and
`HITS[0 .. nnt) = 0`. FIRST holds vertices, START positions, SIZE sizes, NNTCELL `n` or a cell
index; `2 nnt ≤ n`. -/
structure CInv (P : TP) (nnt : Nat) (s : St) : Prop where
  nnt1 : 1 ≤ nnt
  nnt2 : 2 * nnt ≤ P.n
  first : ∀ c < nnt, 0 ≤ s.w4 c ∧ s.w4 c < P.n
  start : ∀ c < nnt, 0 ≤ s.w1 c ∧ s.w1 c < P.n
  size : ∀ c < nnt, 0 ≤ s.w1 (P.n / 2 + c) ∧ s.w1 (P.n / 2 + c) ≤ P.n
  cell : ∀ v < P.n, s.w2 v = P.n ∨ (0 ≤ s.w2 v ∧ s.w2 v < nnt)
  hits : ∀ c < nnt, s.w3 c = 0

/-- The hits of the cells are `int`s (every store into them is an `i32`, a `0` or a cell
index). -/
def HitsI (nnt : Nat) (w3 : Nat → Int) : Prop :=
  ∀ c < nnt, -2147483648 ≤ w3 c ∧ w3 c < 2147483648

/-- At `.Lsc_K`: the stack's `hc ≤ nnt` entries are cells, the hits are `int`s. -/
structure KInv (P : TP) (nnt hc : Nat) (w3 : Nat → Int) : Prop where
  hcle : hc ≤ nnt
  stack : ∀ x < hc, 0 ≤ w3 (P.n / 2 + x) ∧ w3 (P.n / 2 + x) < nnt
  hits : HitsI nnt w3

/-- What one counted cell needs (`PureFacts.hitPhase_facts`, from `CInv`): the hit pass of the
cell whose first vertex is `u` pushes at most `nnt` cells, each in `[0, nnt)`. -/
def CellOk (P : TP) (nnt : Nat) (s : St) (u : Nat) : Prop :=
  (hitPhase P.par s.w2 s.w3 (P.dv u).toNat (P.vv u)).2 ≤ nnt ∧
    ∀ i < (hitPhase P.par s.w2 s.w3 (P.dv u).toNat (P.vv u)).2,
      0 ≤ (hitPhase P.par s.w2 s.w3 (P.dv u).toNat (P.vv u)).1 (P.n / 2 + i) ∧
      (hitPhase P.par s.w2 s.w3 (P.dv u).toNat (P.vv u)).1 (P.n / 2 + i) < nnt

section Segs
variable [WellFormedLayout t3sProg]

/-! ## The guard and the fast path (the interface for the composition) -/

/-- Where the guard leaves `t3s_targetcell`: `Agree`ing with the entry (only `rax` and the
flags change), at the old `targetcell_sg` or at H with `rax` the sign-extended `n` and the four
sizes at least `n` (unsigned). -/
def GuardPost (t : MachineData) (vn z1 z2 z3 z4 : BitVec 64) (st : MachineState) : Prop :=
  Agree t st.data ∧
    (st.pc = tOld ∨
     (st.pc = tA kH ∧
      st.data.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32) ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z1.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z2.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z3.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z4.toNat))

/-- **The guard** (`kG` to `tOld` or `kH`), from the stack word of `n` (`rsp + 24`) and the four
size statics, each a focused cell with its own frame. -/
def SegG : Prop :=
  ∀ (t : MachineData) (vn z1 z2 z3 z4 : BitVec 64) (F0 F1 F2 F3 F4 : Mem 64 → Prop),
    (t.dmem =⋆ Eq ((Int.toBytes 8 vn.toInt).At (t.regs.rsp.toBitVec + 24#64)) ⋆ F0) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 z1.toInt).At work1SzA) ⋆ F1) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 z2.toInt).At work2SzA) ⋆ F2) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 z3.toInt).At work3SzA) ⋆ F3) →
    (t.dmem =⋆ Eq ((Int.toBytes 8 z4.toInt).At work4SzA) ⋆ F4) →
    Eventually (step1 t3sProg.toExecutable) (GuardPost t vn z1 z2 z3 z4) ⟨t, tA kG⟩

/-- **The fast path** (`kH` to the `ret`): from the state after the guard (`AtE`, `MapE`), the
routine returns the model's result with its final blocks. -/
def SegFast : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Int) (s' : St),
    Fx P → AtE t P s fr d → MapE P d → run P.par s = some (res, s') →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s') ⟨d, tA kH⟩

/-! ## H and F (before the pushes) -/

/-- **H** (`kH` to `ret` or `.Lsc_H_no`): `return hint` if `hintOk`. -/
def SegH : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => (hintOk P.par ∧ Done t P P.hint s st) ∨
        (¬ hintOk P.par ∧ st.pc = tA kHno ∧ AtE t P s fr st.data ∧ MapE P st.data))
      ⟨d, tA kH⟩

/-- **`.Lsc_H_no`**: `level > tc_level` to F's head (`r9 = 0`), else to `.Lsc_B`. -/
def SegHno : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => (P.tcLevel < P.level ∧ st.pc = tA kF ∧ AtE t P s fr st.data ∧ MapE P st.data ∧
          st.data.regs.r9.toBitVec = 0#64) ∨
        (P.level ≤ P.tcLevel ∧ st.pc = tA kB ∧ AtE t P s fr st.data ∧ MapE P st.data))
      ⟨d, tA kHno⟩

/-- **F** (head `.Lsc_F`, `r9` = i): the first nonsingleton position from `i`, or `0`. -/
def SegF : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (k i : Nat),
    Fx P → AtE t P s fr d → MapE P d → d.regs.r9.toBitVec = BitVec.ofNat 64 i →
    i ≤ P.n → P.n - i ≤ k →
    Eventually (step1 t3sProg.toExecutable)
      (Done t P (if first P.par k i = P.n then 0 else (first P.par k i : Int)) s)
      ⟨d, tA kF⟩

/-! ## B: the prologue and the scan -/

/-- **The prologue** (`.Lsc_B` to `.Lsc_S`): six pushes (`FrFix`), Map S with `i = nnt = 0`. -/
def SegPro : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kS ∧ ∃ fr', At t P s fr' st.data ∧ MapS P 0 0 st.data)
      ⟨d, tA kB⟩

/-- **S** (head `.Lsc_S`, `rax` i < n, `r12` nnt): the scan from `i`, to `.Lsc_scanned`. -/
def SegS : Prop :=
  ∀ (t : MachineData) (P : TP) (s s' : St) (fr : Nat → Int) (d : MachineData) (k i nnt nnt' : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → i < P.n → 2 * nnt ≤ i →
    scan P.par k i nnt s = some (nnt', s') →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kScanned ∧ At t P s' fr st.data ∧ ∃ i', MapS P i' nnt' st.data)
      ⟨d, tA kS⟩

/-- **`.Lsc_S`, one test**: `ptn[i] > level` to `.Lsc_cell`; else `NNTCELL[lab[i]] = n` and
`i + 1` to `.Lsc_S` or, at `n`, to `.Lsc_scanned`. -/
def SegShead : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → i < P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => ((P.level : Int) < P.ptn i ∧ st.pc = tA kCell ∧ At t P s fr st.data ∧
          MapS P i nnt st.data) ∨
        (P.ptn i ≤ P.level ∧
          At t P { s with w2 := upd s.w2 (P.lab i).toNat (P.n : Int) } fr st.data ∧
          MapS P (i + 1) nnt st.data ∧
          ((i + 1 < P.n ∧ st.pc = tA kS) ∨ (P.n ≤ i + 1 ∧ st.pc = tA kScanned))))
      ⟨d, tA kS⟩

/-- **`.Lsc_cell`**: `START[nnt] = i`, `FIRST[nnt] = lab[i]`, `rbx = i`, to `.Lsc_fill` with
`j = i`. -/
def SegCell0 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → i < P.n → 2 * nnt ≤ i → (P.level : Int) < P.ptn i →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kFill ∧
        At t P { s with w1 := upd s.w1 nnt (i : Int), w4 := upd s.w4 nnt (P.lab i) } fr
          st.data ∧
        MapS P i nnt st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 i)
      ⟨d, tA kCell⟩

/-- **The fill loop** (head `.Lsc_fill`, do-while, `rax` j, `rbx` i), to after its `jg` with
`rax` one past the cell's end. -/
def SegFill : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (k i j j' nnt : Nat) (w2' : Nat → Int),
    Fx P → At t P s fr d → MapS P j nnt d → d.regs.rbx.toBitVec = BitVec.ofNat 64 i →
    i ≤ j → j < P.n → 2 * nnt ≤ i →
    fill P.par nnt k j s.w2 = some (j', w2') →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kFillx ∧ At t P { s with w2 := w2' } fr st.data ∧
        MapS P j' nnt st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 i)
      ⟨d, tA kFill⟩

/-- **After the fill** (`kFillx`): `SIZE[nnt] = j - i`, `nnt + 1`, to `.Lsc_S` if `j < n`, else
to `.Lsc_scanned`. -/
def SegFillx : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (i j nnt : Nat),
    Fx P → At t P s fr d → MapS P j nnt d → d.regs.rbx.toBitVec = BitVec.ofNat 64 i →
    i + 2 ≤ j → j ≤ P.n → 2 * nnt ≤ i →
    Eventually (step1 t3sProg.toExecutable)
      (fun st =>
        At t P { s with w1 := upd s.w1 (P.n / 2 + nnt) ((j - i : Nat) : Int) } fr st.data ∧
        MapS P j (nnt + 1) st.data ∧
        ((j < P.n ∧ st.pc = tA kS) ∨ (P.n ≤ j ∧ st.pc = tA kScanned)))
      ⟨d, tA kFillx⟩

/-- **`.Lsc_scanned`**: `nnt = 0` to `.Lsc_ret` with `rax = n`; else HITS in `r9`, to `.Lsc_Z`
with `x = 0`. -/
def SegScanned : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((nnt = 0 ∧ st.pc = tA kRet ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 P.n) ∨
         (nnt ≠ 0 ∧ st.pc = tA kZ ∧ MapZ P 0 nnt st.data)))
      ⟨d, tA kScanned⟩

/-- **Z** (head `.Lsc_Z`, do-while, `rax` x): `HITS[x .. nnt) = 0` (`zero (nnt - x) x`), then
STACK, `i = 0`, `maxcnt = -1`, `best = 0` at `.Lsc_C`. -/
def SegZ : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (x nnt : Nat),
    Fx P → At t P s fr d → MapZ P x nnt d → x < nnt → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kC ∧ At t P { s with w3 := zero (nnt - x) x s.w3 } fr st.data ∧
        MapC P nnt 0 (-1) 0 st.data)
      ⟨d, tA kZ⟩

/-! ## C: the cell loop -/

/-- **C** (head `.Lsc_C`, `r13` i, `r14` maxcnt, `r15` best): the cells from `i`
(`cellLoop P nnt (nnt - i) i (best, maxcnt)`), to `.Lsc_best`. `hpres` is the pure side's: each
count keeps `CInv` and is in bounds. -/
def SegC : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → CInv P nnt s →
    (∀ i' bm s', CInv P nnt s' → i' < nnt →
      CellOk P nnt s' (s'.w4 i').toNat ∧ CInv P nnt (cellStep P.par i' bm s').2) →
    i < nnt → -1 ≤ mx → mx ≤ P.n → best < nnt →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kBest ∧
        At t P (cellLoop P.par nnt (nnt - i) i (best, mx) s).2 fr st.data ∧
        ∃ i', MapC P nnt i' (cellLoop P.par nnt (nnt - i) i (best, mx) s).1.2
          (cellLoop P.par nnt (nnt - i) i (best, mx) s).1.1 st.data)
      ⟨d, tA kC⟩

/-- **One cell** (`.Lsc_C` back to `.Lsc_C`, or to `.Lsc_best`): `cellLoop`'s body, the stop
test and `cellStep`. -/
def SegCell : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → CInv P nnt s →
    CellOk P nnt s (s.w4 i).toNat → i < nnt → -1 ≤ mx → mx ≤ P.n → best < nnt →
    Eventually (step1 t3sProg.toExecutable)
      (fun st =>
        ((nnt : Int) ≤ mx ∧ st.pc = tA kBest ∧ At t P s fr st.data ∧
          MapC P nnt i mx best st.data) ∨
        (mx < (nnt : Int) ∧ At t P (cellStep P.par i (best, mx) s).2 fr st.data ∧
          MapC P nnt (i + 1) (cellStep P.par i (best, mx) s).1.2
            (cellStep P.par i (best, mx) s).1.1 st.data ∧
          ((i + 1 < nnt ∧ st.pc = tA kC) ∨ (nnt ≤ i + 1 ∧ st.pc = tA kBest))))
      ⟨d, tA kC⟩

/-- **`.Lsc_C`'s head** (`k = FIRST[i]`, `di = d[k]`): `maxcnt ≥ nnt` to `.Lsc_best`;
`di ≤ maxcnt` to `.Lsc_Cnext`; `di = 0` to `.Lsc_K0` with `hc = 0`; else to `.Lsc_N0` with
`ep = v[k]`, `t = di`. -/
def SegChead : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → CInv P nnt s →
    i < nnt → -1 ≤ mx → mx ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        (((nnt : Int) ≤ mx ∧ st.pc = tA kBest ∧ MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ P.dv (s.w4 i).toNat ≤ mx ∧ st.pc = tA kCnext ∧
           MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ mx < P.dv (s.w4 i).toNat ∧ P.dv (s.w4 i).toNat ≤ 0 ∧
           st.pc = tA kK0 ∧ MapC P nnt i mx best st.data ∧ st.data.regs.rbx.toBitVec = 0#64) ∨
         (mx < (nnt : Int) ∧ mx < P.dv (s.w4 i).toNat ∧ 0 < P.dv (s.w4 i).toNat ∧
           st.pc = tA kN0 ∧
           MapN0 P nnt i mx best (P.vv (s.w4 i).toNat) (P.dv (s.w4 i).toNat).toNat st.data)))
      ⟨d, tA kC⟩

/-- **N0** (head `.Lsc_N0`, `rsi` e + 4 ep, `rdx` t > 0): to `.Lsc_K0` with `hc = 0` if every
neighbour left is a singleton; else, with `n0Loop = some (c, t', ep')`, to `.Lsc_first` with
`rax` c, `rsi` e + 4 ep', `rdx` t' + 1 (not yet decremented). -/
def SegN0 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep tl : Nat),
    Fx P → At t P s fr d → MapN0 P nnt i mx best ep tl d → CInv P nnt s →
    0 < tl → ep + tl ≤ P.nde →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((n0Loop P.par s.w2 tl ep = none ∧ st.pc = tA kK0 ∧ MapC P nnt i mx best st.data ∧
            st.data.regs.rbx.toBitVec = 0#64) ∨
         (∃ c t' ep', n0Loop P.par s.w2 tl ep = some (c, t', ep') ∧ st.pc = tA kFirst ∧
            MapN0 P nnt i mx best ep' (t' + 1) st.data ∧
            st.data.regs.rax.toBitVec = BitVec.ofInt 64 c)))
      ⟨d, tA kN0⟩

/-- **`.Lsc_first`**: `STACK[0] = c`, `hc = 1`, `cur = c`, `run = 1`, `t - 1`; to `.Lsc_N` if
`t - 1 > 0`, else to `.Lsc_flush`. -/
def SegFirst : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep tl : Nat) (c : Int),
    Fx P → At t P s fr d → MapN0 P nnt i mx best ep (tl + 1) d →
    d.regs.rax.toBitVec = BitVec.ofInt 64 c → 0 ≤ c → c < nnt → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P { s with w3 := upd s.w3 (P.n / 2) c } fr st.data ∧
        MapN P nnt i mx best ep tl 1 c 1 st.data ∧
        ((0 < tl ∧ st.pc = tA kN) ∨ (tl = 0 ∧ st.pc = tA kFlush)))
      ⟨d, tA kFirst⟩

/-- **N** (head `.Lsc_N`, `rsi` e + 4 ep, `rdx` t > 0, `rbx` hc, `rbp` cur, `r11d` run): the
run count over the `t` neighbours left (`nLoop`), to `.Lsc_flush`. The block `work3` is `w3`.
`hhc`: the pass's final `hc ≤ nnt` (from `CellOk`; `hc` only grows), so every push is in
STACK. -/
def SegN : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep tl hc : Nat) (cur : Int) (run : Nat) (w3 : Nat → Int),
    Fx P → At t P { s with w3 := w3 } fr d → MapN P nnt i mx best ep tl hc cur run d →
    CInv P nnt s → HitsI nnt w3 → 0 ≤ cur → cur < nnt → 1 ≤ run → run + tl < 2147483648 →
    0 < tl → ep + tl ≤ P.nde → 2 * nnt ≤ P.n →
    (nLoop P.par s.w2 tl ep w3 hc cur run).2.1 ≤ nnt →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kFlush ∧
        At t P { s with w3 := (nLoop P.par s.w2 tl ep w3 hc cur run).1 } fr st.data ∧
        HitsI nnt (nLoop P.par s.w2 tl ep w3 hc cur run).1 ∧
        MapN P nnt i mx best (ep + tl) 0 (nLoop P.par s.w2 tl ep w3 hc cur run).2.1
          (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.1
          (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.2 st.data ∧
        0 ≤ (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.1 ∧
        (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.1 < nnt)
      ⟨d, tA kN⟩

/-- **`.Lsc_flush`**: `HITS[cur] = i32 (HITS[cur] + run)`, to `.Lsc_K0` (`rbx` hc). -/
def SegFlush : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep tl hc : Nat) (cur : Int) (run : Nat) (w3 : Nat → Int),
    Fx P → At t P { s with w3 := w3 } fr d → MapN P nnt i mx best ep tl hc cur run d →
    0 ≤ cur → cur < nnt → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kK0 ∧
        At t P { s with w3 := upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))) } fr st.data ∧
        MapC P nnt i mx best st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 hc)
      ⟨d, tA kFlush⟩

/-- **`.Lsc_K0`**: `cnt = 0`; `hc = 0` to `.Lsc_cmp`; else SIZE in `r11`, `h = 0`, to `.Lsc_K`. -/
def SegK0 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best hc : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → d.regs.rbx.toBitVec = BitVec.ofNat 64 hc →
    hc ≤ nnt → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((hc = 0 ∧ st.pc = tA kCmp ∧ MapC P nnt i mx best st.data ∧
            st.data.regs.rbp.toBitVec = 0#64) ∨
         (hc ≠ 0 ∧ st.pc = tA kK ∧ MapK P nnt i mx best 0 hc 0 st.data)))
      ⟨d, tA kK0⟩

/-- **K** (head `.Lsc_K`, `rsi` h < hc, `rbp` cnt): `kLoop P w1 (hc - h) h (w3, cnt)`, to
`.Lsc_cmp` with `rbp` the count. -/
def SegK : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best h hc cnt : Nat),
    Fx P → At t P s fr d → MapK P nnt i mx best h hc cnt d → 2 * nnt ≤ P.n →
    (∀ c < nnt, 0 ≤ s.w1 (P.n / 2 + c) ∧ s.w1 (P.n / 2 + c) ≤ P.n) →
    KInv P nnt hc s.w3 → h < hc → cnt ≤ h →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kCmp ∧
        At t P { s with w3 := (kLoop P.par s.w1 (hc - h) h (s.w3, cnt)).1 } fr st.data ∧
        MapC P nnt i mx best st.data ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (kLoop P.par s.w1 (hc - h) h (s.w3, cnt)).2)
      ⟨d, tA kK⟩

/-- **`.Lsc_cmp`** (`rbp` cnt): `cnt > maxcnt` makes `(best, maxcnt) = (i, cnt)`; to
`.Lsc_Cnext`. -/
def SegCmp : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best cnt : Nat),
    At t P s fr d → MapC P nnt i mx best d → d.regs.rbp.toBitVec = BitVec.ofNat 64 cnt →
    -1 ≤ mx → mx ≤ P.n → cnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kCnext ∧ At t P s fr st.data ∧
        ((mx < (cnt : Int) ∧ MapC P nnt i (cnt : Int) i st.data) ∨
         ((cnt : Int) ≤ mx ∧ MapC P nnt i mx best st.data)))
      ⟨d, tA kCmp⟩

/-- **`.Lsc_Cnext`**: `i + 1`, to `.Lsc_C` if `i + 1 < nnt`, else to `.Lsc_best`. -/
def SegCnext : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat),
    At t P s fr d → MapC P nnt i mx best d → i < nnt → 2 * nnt ≤ P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧ MapC P nnt (i + 1) mx best st.data ∧
        ((i + 1 < nnt ∧ st.pc = tA kC) ∨ (nnt ≤ i + 1 ∧ st.pc = tA kBest)))
      ⟨d, tA kCnext⟩

/-! ## The exit -/

/-- **`.Lsc_best`**: `rax = START[best]` (sign-extended), to `.Lsc_ret`. -/
def SegBest : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → best < nnt → 2 * nnt ≤ P.n →
    0 ≤ s.w1 best → s.w1 best < P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kRet ∧ At t P s fr st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofInt 64 (s.w1 best))
      ⟨d, tA kBest⟩

/-- **The epilogue** (`.Lsc_ret` to the `ret`): six pops; `eax` is the result. -/
def SegRet : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Int),
    At t P s fr d → d.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 res →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s) ⟨d, tA kRet⟩

/-- **B after the prologue** (`.Lsc_S` with `i = nnt = 0` to the `ret`): `run`'s B branch
(`¬ hintOk`, `level ≤ tc_level`). The composition of SegS, SegScanned, SegZ, SegC, SegBest and
SegRet (with `PureFacts`' `CInv` after the scan and `CellOk`). -/
def SegBody : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Int) (s' : St),
    Fx P → At t P s fr d → MapS P 0 0 d → ¬ hintOk P.par → P.level ≤ P.tcLevel →
    run P.par s = some (res, s') →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s') ⟨d, tA kS⟩

end Segs

end Track3.SpTargetcell
