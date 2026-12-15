import Track4.Fn.T3Targetcell.TcRW1
import Track4.Fn.T3Targetcell.TcRP

/-!
# `t3_tcR`'s new segment statements (iteration 11, TC2b)

Over `t3tcRProg` for any layout. With the ported `rh_cmp` (`TcRHead.lean`), `TSegP`
(`TcRP.lean`) and `TSegW1` (`TcRW1.lean`):

```
rH  --rh_cmp--> rPs (pair setup done, MapP)    | rW1 (MapW1, j = s)
rPs --TSegPs--> rP (a, b in two words)         | rP1 (one word, MapP1)
rP  --TSegP-->  rXP  (= .Ltc_R_store)          rP1 --TSegP1--> rXP1 (= .Ltc_R_store)
rW1 --TSegW1--> rW1x (rsi = e, the cell's end)
rW1x --TSegWs--> rW1w (wlo = whi) | rXW2 (= .Ltc_W2init; 2k > nw) | rWv (2k <= nw)
rW1w --TSegW1w--> rXW4 (= .Ltc_R_store)        rWv --TSegWv--> rXWv (= .Ltc_R_store)
```

W1w and Wv do not compute the C's `workset`: their post has some `ws` (the contract's workset
is an owned block with arbitrary contents), and the row's counts are the model's `winRow` on
the model's `workset` after W2/W3 (`ws'`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-- `.Ltr_P1` for the cell `{a, b}` in one word: `MapP` with `rsi` = mask(a) | mask(b) and
`r8` = that minus one. -/
structure MapP1 (P : TP) (nnt a b v2 v1 : Nat) (c2 : Int) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v1
  rdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2
  rsi : d.regs.rsi.toBitVec = bit a ||| bit b
  rdi : d.regs.rdi.toBitVec = P.g + BitVec.ofNat 64 (8 * (a / 64))
  r8 : d.regs.r8.toBitVec = (bit a ||| bit b) - 1#64
  r11 : d.regs.r11.toBitVec = P.pW + BitVec.ofNat 64 (4 * nnt)
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 P.M
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

/-- The model of a window row `v2` (start `st`, end `e`, words `lo .. hi`, the model's workset
after W2/W3 `ws'`). -/
structure WRow (P : TP) (s : St) (v2 st e lo hi : Nat) (ws' : Nat → BitVec 64) : Prop where
  hst : st = (s.workperm v2).toNat
  win : P.ptn (st + 1) > P.level
  wend : WEnd P st e
  range : wRange P.par P.n st ((P.lab st).toNat / 64) ((P.lab st).toNat / 64) = some (lo, hi)
  fill : wFill P.par P.n st (wClear hi (hi + 1 - lo) lo s.ws) = some ws'

/-- The model's window row `v2` on the workset `ws'`: `(bucket, c2)`. -/
abbrev wRow (P : TP) (s : St) (ws' : Nat → BitVec 64) (nnt lo hi v2 : Nat) : (Nat → Int) × Int :=
  winRow P.par s.workperm ws' nnt lo hi v2 v2 0 s.bucket 0

section
variable [WellFormedLayout t3tcRProg]

/-- **`rPs`**: `cmpq %rdi, %r9; je .Ltr_P1s`, and `.Ltr_P1s`'s `mAB`, `mAB - 1`. -/
def TSegPs : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (nnt a b v2 : Nat),
    Fx P → At t P s fr d → MapP P nnt a b v2 0 0 d → a < P.n → b < P.n →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (a / 64 ≠ b / 64 ∧ q.pc = rA rP ∧ At t P s fr q.data ∧
          MapP P nnt a b v2 0 0 q.data) ∨
        (a / 64 = b / 64 ∧ q.pc = rA rP1 ∧ At t P s fr q.data ∧ MapP1 P nnt a b v2 0 0 q.data))
      ⟨d, rA rPs⟩

/-- **P1** (head `.Ltr_P1`, bottom-tested): the two-position row in one word, to `rXP`. -/
def TSegP1 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt a b v2 v1 : Nat) (c2 : Int) (bk' : Nat → Int) (c2' : Int),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapP1 P nnt a b v2 v1 c2 d → RInv P nnt v2 s →
    a / 64 = b / 64 →
    v1 < v2 → v2 < nnt → a < P.n → b < P.n → 0 ≤ c2 → c2 ≤ v1 → v2 - v1 ≤ k →
    pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2 = (bk', c2') →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun st => st.pc = rXP1 ∧ At t P { s with bucket := bk' } fr st.data ∧
        MapR P v2 st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2')
      ⟨d, rA rP1⟩

/-- **`rW1x`**: one word (`wlo = whi`) to `.Ltr_W1w`; else `2k > nw` to `.Ltc_W2init`, or
`2k ≤ nw` to Wv (`k = e - st + 1` positions, `nw = whi - wlo + 1` words). -/
def TSegWs : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (st v2 e lo hi : Nat),
    Fx P → At t P s fr d → MapW1 P st v2 e lo hi d → st < e → e < P.n → lo ≤ hi → hi < P.M →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => At t P s fr q.data ∧ MapW1 P st v2 e lo hi q.data ∧
        ((lo = hi ∧ q.pc = rA rW1w) ∨
         (lo < hi ∧ hi + 1 - lo < 2 * (e + 1 - st) ∧ q.pc = rXW2) ∨
         (lo < hi ∧ 2 * (e + 1 - st) ≤ hi + 1 - lo ∧ q.pc = rA rWv)))
      ⟨d, rA rW1x⟩

/-- **W1w** (`.Ltr_W1w`, one word `lo`): the window row with `ws` in a register, to `rXW4`. -/
def TSegW1w : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt v2 st e lo : Nat) (ws' : Nat → BitVec 64),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapW1 P st v2 e lo lo d → RInv P nnt v2 s →
    v2 < nnt → lo < P.M → WRow P s v2 st e lo lo ws' →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rXW4 ∧ ∃ w, At t P { s with ws := w, bucket := (wRow P s ws' nnt lo lo v2).1 } fr q.data ∧
        MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 (wRow P s ws' nnt lo lo v2).2)
      ⟨d, rA rW1w⟩

/-- **Wv** (`2k ≤ nw`): the pairs `(word, bit)` of the cell in `workset[0 .. 2k)`, then per `v1`
an early-exit scan for a vertex whose `ISELEMENT` differs from `lab[st]`'s, to `rXWv`. -/
def TSegWv : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt v2 st e lo hi : Nat) (ws' : Nat → BitVec 64),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapW1 P st v2 e lo hi d → RInv P nnt v2 s →
    v2 < nnt → lo ≤ hi → hi < P.M → 2 * (e + 1 - st) ≤ hi + 1 - lo → WRow P s v2 st e lo hi ws' →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rXWv ∧ ∃ w, At t P { s with ws := w, bucket := (wRow P s ws' nnt lo hi v2).1 } fr q.data ∧
        MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 (wRow P s ws' nnt lo hi v2).2)
      ⟨d, rA rWv⟩

end

/-- **`.Ltc_W2init`** in `t3_targetcell` (`kW1x`): `movq T_WS(%rsp), %r10; movq %rdi, %r9`, to
`.Ltc_W2` with `w = wlo`. -/
def SegW2i [WellFormedLayout t3tcProg] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (st v2 e lo hi : Nat),
    At t P s fr d → MapW1 P st v2 e lo hi d →
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tA kW2 ∧ At t P s fr q.data ∧ MapW2 P st v2 lo lo hi q.data)
      ⟨d, tA kW1x⟩

/-- The new segments of `t3_tcR` and `t3_targetcell` that iteration 11 adds. -/
structure TcROk : Prop where
  hPs : ∀ [WellFormedLayout t3tcRProg], TSegPs
  hP1 : ∀ [WellFormedLayout t3tcRProg], TSegP1
  hWs : ∀ [WellFormedLayout t3tcRProg], TSegWs
  hW1w : ∀ [WellFormedLayout t3tcRProg], TSegW1w
  hWv : ∀ [WellFormedLayout t3tcRProg], TSegWv

end Track3.Targetcell
