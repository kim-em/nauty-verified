import Track4.Sp.Fn.T3Targetcell.State

/-!
# `t3s_targetcell`'s segment statements (for the Kraken agents)

One `Prop` per segment between the program points of `State.lean` (directive indices `k*` of
`t3sProg`), for any layout (`[WellFormedLayout t3sProg]`), against the reference C of
`State.lean` (`cFirst` .. `cRun`). Statements only: each is proved in its own file by the block
agents. The composition:

```
kG --SegG--> tOld (guard fails: the old targetcell_sg, `hold`)  |  kH (rax n, GuardMemS)
kH --SegFast--> ret                        (model: cRun)
  kH --SegH--> ret (hint)                  | kHno
  kHno --SegHno--> kF (r9 = 0)             | kB
  kF --SegF--> ret                         (model: cFirst)
  kB --SegPro--> kS                        (six pushes, register set-up, i = nnt = 0)
  kS --SegBody--> ret                      (model: cBody)
    kS --SegS--> kScanned                  (model: cScan), from one iteration:
      kS --SegShead--> kCell (ptn[i] > level) | kS (singleton, i + 1 < n) | kScanned
      kCell --SegCell0--> kFill            (START[nnt] = i, FIRST[nnt] = lab[i], rbx = i)
      kFill --SegFill--> kFillx            (model: cFill)
      kFillx --SegFillx--> kS | kScanned   (SIZE[nnt] = j - i, nnt + 1)
    kScanned --SegScanned--> kRet (nnt = 0, rax = n) | kZ (x = 0)
    kZ --SegZ--> kC                        (model: cZero; i = 0, maxcnt = -1, best = 0)
    kC --SegC--> kBest                     (model: cLoop), from one iteration:
      kC --SegCell--> kC | kBest           (one cell; = the segments below)
        kC --SegChead--> kBest (maxcnt ≥ nnt) | kCnext (d[k] ≤ maxcnt) | kK0 (d[k] = 0) | kN0
        kN0 --SegN0--> kK0 (all singletons) | kFirst      (model: cN0)
        kFirst --SegFirst--> kN | kFlush   (STACK[0] = c, hc = run = 1, cur = c)
        kN --SegN--> kFlush                (model: cN)
        kFlush --SegFlush--> kK0           (HITS[cur] += run)
        kK0 --SegK0--> kCmp (hc = 0) | kK  (cnt = 0, h = 0, r11 SIZE)
        kK --SegK--> kCmp                  (model: cK)
        kCmp --SegCmp--> kCnext            (the best update)
        kCnext --SegCnext--> kC | kBest    (i + 1)
    kBest --SegBest--> kRet                (rax = START[best])
    kRet --SegRet--> ret
```

Conventions (as dense iteration 2). A model function that returns `none` when its fuel runs out
(`cFill`, `cScan`) needs no fuel hypothesis: the segment takes its `some` result. `cFirst`,
`cZero`, `cLoop` return their accumulator, so the segment takes a fuel bound. `cN0`, `cN`, `cK`
recurse on the count left (the asm's down-counter), so they need none. Facts about the model
state the code needs and that are global to a loop are hypotheses (`Fx`, `SInv`, `CInv`,
`KInv`, `NTraj`); the composer gets them from the pure side or from the previous segment. The
interface for the composition is `SegG` and `SegFast`; everything else is a suggestion for the
block agents, who may strengthen a hypothesis or weaken a post under a new name (say so in the
handoff), as long as `SegFast` still follows.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt upd)
open Track3.Refine (Agree)

/-! ## Loop invariants (design §6) -/

/-- The block statics the guard compares `n` with (`work1_sz` .. `work4_sz`). -/
abbrev work1SzA : BitVec 64 := 0x4343f0#64
abbrev work2SzA : BitVec 64 := 0x4343e0#64
abbrev work3SzA : BitVec 64 := 0x4343d0#64
abbrev work4SzA : BitVec 64 := 0x4343c0#64

/-- At `.Lsc_C` (and through the cell body, at the cell loop's level): the scan's facts and
`HITS[0 .. nnt) = 0`. FIRST holds vertices, START positions, SIZE sizes, NNTCELL `n` or a cell
index; `2 nnt ≤ n` (each nonsingleton cell has two positions). -/
structure CInv (P : TP) (nnt : Nat) (s : St) : Prop where
  nnt1 : 1 ≤ nnt
  nnt2 : 2 * nnt ≤ P.n
  first : ∀ c < nnt, 0 ≤ s.w4 c ∧ s.w4 c < P.n
  start : ∀ c < nnt, 0 ≤ s.w1 c ∧ s.w1 c < P.n
  size : ∀ c < nnt, 0 ≤ s.w1 (P.h + c) ∧ s.w1 (P.h + c) ≤ P.n
  cell : ∀ v < P.n, s.w2 v = P.n ∨ (0 ≤ s.w2 v ∧ s.w2 v < nnt)
  hits : ∀ c < nnt, s.w3 c = 0

/-- What one body of N needs of its state (`NS`) to stay in bounds: `cur` is a cell, the 32-bit
`incl`/`addl` do not wrap, the hits are `int`s, and a push keeps `hc ≤ nnt` (so STACK stays in
`work3[n/2 ..)`). The last is the stack's distinctness, a pure fact (`NTraj`). -/
def NStepOk (P : TP) (w2 : Nat → Int) (nnt p : Nat) (q : NS) : Prop :=
  0 ≤ q.cur ∧ q.cur < nnt ∧ q.run + 1 < 2147483648 ∧ q.w3 q.cur.toNat + q.run < 2147483648 ∧
    (∀ c < nnt, 0 ≤ q.w3 c ∧ q.w3 c < 2147483648) ∧ (cNStep P w2 p q).hc ≤ nnt

/-- `NStepOk` along N's run from edge index `p` with `t` neighbours left. -/
def NTraj (P : TP) (w2 : Nat → Int) (nnt : Nat) : Nat → Nat → NS → Prop
  | _, 0, q => 0 ≤ q.cur ∧ q.cur < nnt ∧ q.w3 q.cur.toNat + q.run < 2147483648
  | p, t + 1, q => NStepOk P w2 nnt p q ∧ NTraj P w2 nnt (p + 1) t (cNStep P w2 p q)

/-- At `.Lsc_K`: the stack's `hc ≤ nnt` entries are cells, the hits are `int`s. -/
structure KInv (P : TP) (nnt hc : Nat) (w3 : Nat → Int) : Prop where
  hcle : hc ≤ nnt
  stack : ∀ x < hc, 0 ≤ w3 (P.h + x) ∧ w3 (P.h + x) < nnt
  hits : ∀ c < nnt, 0 ≤ w3 c ∧ w3 c < 2147483648

/-- What one cell needs (the pure side proves it from `CInv`): the N run and the K pass stay in
bounds. Stated on `cCount`'s intermediate values. -/
def CellOk (P : TP) (nnt : Nat) (s : St) (kv : Int) : Prop :=
  ∀ p t c, cN0 P s.w2 (P.vv kv.toNat).toNat (P.dv kv.toNat).toNat = some (p, t, c) →
    0 ≤ c ∧ c < nnt ∧ NTraj P s.w2 nnt p (t - 1) ⟨1, c, 1, upd s.w3 P.h c⟩ ∧
    let q := cN P s.w2 p (t - 1) ⟨1, c, 1, upd s.w3 P.h c⟩
    KInv P nnt q.hc (upd q.w3 q.cur.toNat (q.w3 q.cur.toNat + q.run))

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
routine returns the reference C's result with its final blocks. -/
def SegFast : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Nat) (s' : St),
    Fx P → AtE t P s fr d → MapE P d → cRun P s = some (res, s') →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s') ⟨d, tA kH⟩

/-! ## H and F (before the pushes) -/

/-- **H** (`kH` to `ret` or `.Lsc_H_no`): `return hint` if `hintOk`. -/
def SegH : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => (hintOk P ∧ Done t P P.hint.toNat s st) ∨
        (¬ hintOk P ∧ st.pc = tA kHno ∧ AtE t P s fr st.data ∧ MapE P st.data))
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
      (Done t P (if cFirst P k i = P.n then 0 else cFirst P k i) s)
      ⟨d, tA kF⟩

/-! ## B: the prologue and the scan -/

/-- **The prologue** (`.Lsc_B` to `.Lsc_S`): six pushes (`FrFix`), Map S with `i = nnt = 0`. -/
def SegPro : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData),
    Fx P → AtE t P s fr d → MapE P d →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kS ∧ ∃ fr', At t P s fr' st.data ∧ MapS P 0 0 st.data)
      ⟨d, tA kB⟩

/-- **S** (head `.Lsc_S`, `rax` i, `r12` nnt): the scan from `i`, to `.Lsc_scanned`. -/
def SegS : Prop :=
  ∀ (t : MachineData) (P : TP) (s s' : St) (fr : Nat → Int) (d : MachineData) (k i nnt nnt' : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → i < P.n → 2 * nnt ≤ i →
    cScan P k i nnt s = some (nnt', s') →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kScanned ∧ At t P s' fr st.data ∧ ∃ i', MapS P i' nnt' st.data)
      ⟨d, tA kS⟩

/-- **`.Lsc_S`, one test**: `ptn[i] > level` to `.Lsc_cell`; else `NNTCELL[lab[i]] = n` and
`i + 1` to `.Lsc_S` or, at `n`, to `.Lsc_scanned`. -/
def SegShead : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → i < P.n →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => (P.level < P.ptn i ∧ st.pc = tA kCell ∧ At t P s fr st.data ∧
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
    Fx P → At t P s fr d → MapS P i nnt d → i < P.n → 2 * nnt ≤ i → P.level < P.ptn i →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kFill ∧
        At t P { s with w1 := upd s.w1 nnt (i : Int), w4 := upd s.w4 nnt (P.lab i) } fr
          st.data ∧
        MapS P i nnt st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 i)
      ⟨d, tA kCell⟩

/-- **The fill loop** (head `.Lsc_fill`, do-while, `rax` j, `rbx` i), to after its `jg` with
`rax` the cell's end. -/
def SegFill : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (k i j j' nnt : Nat) (w2' : Nat → Int),
    Fx P → At t P s fr d → MapS P j nnt d → d.regs.rbx.toBitVec = BitVec.ofNat 64 i →
    i ≤ j → j < P.n → 2 * nnt ≤ i →
    cFill P nnt k j s.w2 = some (j', w2') →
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
      (fun st => At t P { s with w1 := upd s.w1 (P.h + nnt) ((j : Int) - i) } fr st.data ∧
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

/-- **Z** (head `.Lsc_Z`, do-while, `rax` x): `HITS[x .. nnt) = 0`, then STACK, `i = 0`,
`maxcnt = -1`, `best = 0` at `.Lsc_C`. -/
def SegZ : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (k x nnt : Nat),
    Fx P → At t P s fr d → MapZ P x nnt d → x < nnt → 2 * nnt ≤ P.n → nnt - x ≤ k →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kC ∧ At t P { s with w3 := cZero nnt k x s.w3 } fr st.data ∧
        MapC P nnt 0 (-1) 0 st.data)
      ⟨d, tA kZ⟩

/-! ## C: the cell loop -/

/-- **C** (head `.Lsc_C`, `r13` i, `r14` maxcnt, `r15` best): the cells from `i`, to
`.Lsc_best`. `hpres` is the pure side's: each count keeps `CInv` and is in bounds. -/
def SegC : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (k nnt i : Nat) (mx : Int) (best : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → CInv P nnt s →
    (∀ s' kv, CInv P nnt s' → 0 ≤ kv → kv < P.n →
      CellOk P nnt s' kv ∧ CInv P nnt (cCount P s' kv).2) →
    i < nnt → -1 ≤ mx → mx ≤ P.n → best < nnt → nnt - i ≤ k →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kBest ∧ At t P (cLoop P nnt k i mx best s).2.2 fr st.data ∧
        ∃ i', MapC P nnt i' (cLoop P nnt k i mx best s).2.1 (cLoop P nnt k i mx best s).1
          st.data)
      ⟨d, tA kC⟩

/-- **One cell** (`.Lsc_C` back to `.Lsc_C`, or to `.Lsc_best`): `cLoop`'s body. -/
def SegCell : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat),
    Fx P → At t P s fr d → MapC P nnt i mx best d → CInv P nnt s → CellOk P nnt s (s.w4 i) →
    i < nnt → -1 ≤ mx → mx ≤ P.n → best < nnt →
    Eventually (step1 t3sProg.toExecutable)
      (fun st =>
        ((nnt : Int) ≤ mx ∧ st.pc = tA kBest ∧ At t P s fr st.data ∧
          MapC P nnt i mx best st.data) ∨
        ((mx < (nnt : Int)) ∧
          let u : Nat × Int × St :=
            if P.dv (s.w4 i).toNat ≤ mx then (best, mx, s) else
              let r := cCount P s (s.w4 i)
              if mx < (r.1 : Int) then (i, (r.1 : Int), r.2) else (best, mx, r.2)
          At t P u.2.2 fr st.data ∧
          ((i + 1 < nnt ∧ st.pc = tA kC ∧ MapC P nnt (i + 1) u.2.1 u.1 st.data) ∨
           (nnt ≤ i + 1 ∧ st.pc = tA kBest ∧ MapC P nnt (i + 1) u.2.1 u.1 st.data))))
      ⟨d, tA kC⟩

/-- **`.Lsc_C`'s head** (`k = FIRST[i]`, `di = d[k]`): `maxcnt ≥ nnt` to `.Lsc_best`;
`di ≤ maxcnt` to `.Lsc_Cnext`; `di = 0` to `.Lsc_K0` with `hc = 0`; else to `.Lsc_N0` with
`ep = e + v[k]`, `t = di`. -/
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
           MapN0 P nnt i mx best (P.vv (s.w4 i).toNat).toNat (P.dv (s.w4 i).toNat).toNat
             st.data)))
      ⟨d, tA kC⟩

/-- **N0** (head `.Lsc_N0`, `rsi` ep, `rdx` t > 0): to `.Lsc_K0` with `hc = 0` if every
neighbour left is a singleton, else to `.Lsc_first` (`rax` c, `rsi` past it, `rdx` not yet
decremented). -/
def SegN0 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best p tl : Nat),
    Fx P → At t P s fr d → MapN0 P nnt i mx best p tl d → CInv P nnt s →
    0 < tl → p + tl ≤ P.nde →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((cN0 P s.w2 p tl = none ∧ st.pc = tA kK0 ∧ MapC P nnt i mx best st.data ∧
            st.data.regs.rbx.toBitVec = 0#64) ∨
         (∃ p' t' c, cN0 P s.w2 p tl = some (p', t', c) ∧ st.pc = tA kFirst ∧
            MapN0 P nnt i mx best p' t' st.data ∧ st.data.regs.rax.toBitVec = BitVec.ofInt 64 c)))
      ⟨d, tA kN0⟩

/-- **`.Lsc_first`**: `STACK[0] = c`, `hc = 1`, `cur = c`, `run = 1`, `t - 1`; to `.Lsc_N` if
`t - 1 > 0`, else to `.Lsc_flush`. -/
def SegFirst : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best p tl : Nat) (c : Int),
    Fx P → At t P s fr d → MapN0 P nnt i mx best p tl d →
    d.regs.rax.toBitVec = BitVec.ofInt 64 c → 0 ≤ c → c < nnt → 2 * nnt ≤ P.n → 0 < tl →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P { s with w3 := upd s.w3 P.h c } fr st.data ∧
        MapN P nnt i mx best p (tl - 1) ⟨1, c, 1, upd s.w3 P.h c⟩ st.data ∧
        ((1 < tl ∧ st.pc = tA kN) ∨ (tl ≤ 1 ∧ st.pc = tA kFlush)))
      ⟨d, tA kFirst⟩

/-- **N** (head `.Lsc_N`, `rsi` ep, `rdx` t > 0, `rbx` hc, `rbp` cur, `r11d` run): the run
count over the `t` neighbours left, to `.Lsc_flush`. The blocks' `work3` is `q.w3`. -/
def SegN : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best p tl : Nat) (q : NS),
    Fx P → At t P { s with w3 := q.w3 } fr d → MapN P nnt i mx best p tl q d → CInv P nnt s →
    0 < tl → p + tl ≤ P.nde → NTraj P s.w2 nnt p tl q →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kFlush ∧ At t P { s with w3 := (cN P s.w2 p tl q).w3 } fr st.data ∧
        MapN P nnt i mx best (p + tl) 0 (cN P s.w2 p tl q) st.data)
      ⟨d, tA kN⟩

/-- **`.Lsc_flush`**: `HITS[cur] += run`, to `.Lsc_K0` (`rbx` hc). -/
def SegFlush : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best p tl : Nat) (q : NS),
    Fx P → At t P { s with w3 := q.w3 } fr d → MapN P nnt i mx best p tl q d →
    0 ≤ q.cur → q.cur < nnt → 2 * nnt ≤ P.n → q.w3 q.cur.toNat + q.run < 2147483648 →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kK0 ∧
        At t P { s with w3 := upd q.w3 q.cur.toNat (q.w3 q.cur.toNat + q.run) } fr st.data ∧
        MapC P nnt i mx best st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 q.hc)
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

/-- **K** (head `.Lsc_K`, `rsi` h < hc, `rbp` cnt): the count of the stacked cells with
`HITS < SIZE`, clearing HITS, to `.Lsc_cmp` with `rbp` the count. -/
def SegK : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best h hc cnt : Nat),
    Fx P → At t P s fr d → MapK P nnt i mx best h hc cnt d → 2 * nnt ≤ P.n →
    (∀ c < nnt, 0 ≤ s.w1 (P.h + c) ∧ s.w1 (P.h + c) ≤ P.n) →
    KInv P nnt hc s.w3 → h < hc → cnt ≤ h →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kCmp ∧
        At t P { s with w3 := (cK P s.w1 h (hc - h) cnt s.w3).2 } fr st.data ∧
        MapC P nnt i mx best st.data ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (cK P s.w1 h (hc - h) cnt s.w3).1)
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
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Nat),
    At t P s fr d → d.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 res →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s) ⟨d, tA kRet⟩

/-- **B after the prologue** (`.Lsc_S` with `i = nnt = 0` to the `ret`): `cBody`. The
composition of SegS, SegScanned, SegZ, SegC, SegBest and SegRet (with the pure side's `CInv`
after the scan and `hpres`). -/
def SegBody : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Nat) (s' : St),
    Fx P → At t P s fr d → MapS P 0 0 d → cBody P s = some (res, s') →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s') ⟨d, tA kS⟩

end Segs

end Track3.SpTargetcell
