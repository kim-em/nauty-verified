import Track4.Fn.T3Targetcell.TcRW1
import Track4.Fn.T3Targetcell.TcRP
import Track4.Fn.T3Targetcell.TcRTp1Prog

/-!
# `t3_tcR`'s new segment statements (iteration 11, TC2b)

Over `t3tcRProg` for any layout. With the ported `rh_cmp` (`TcRHead.lean`), `TSegP`
(`TcRP.lean`) and `TSegW1` (`TcRW1.lean`):

```
rH  --rh_cmp--> rPs (pair setup done, MapP)    | rW1 (MapW1, j = s)
rPs --TSegPs--> rP (a, b in two words)         | rXT (one word, MapP; = t3_tp1, tpA 0)
rP  --TSegP-->  rXP  (= .Ltc_R_store)          tpA 0 --TSegT--> tpXT (= .Ltc_R_store; t3tp1Prog)
rW1 --TSegW1--> rW1x (rsi = e, the cell's end)
rW1x --TSegWs--> rW1w (wlo = whi) | rXW2 (= .Ltc_W2init; 2k > nw) | rWv (2k <= nw)
rW1w --TSegW1w--> rXW4 (= .Ltc_R_store)        rWv --TSegWv--> rXWv (= .Ltc_R_store)
```

W1w and Wv do not compute the C's `workset`: their post has some `ws` (the contract's workset
is an owned block with arbitrary contents), and the row's counts are the model's `winRow` on
the model's `workset` after W2/W3 (`ws'`).

Since iteration 16 (D16-TP) the one-word P1 loop is `t3_tp1` (`t3tp1Prog`), entered by `.Ltr_P1s`'s
`jmp t3_tp1`: `TSegPs` ends at that jump's target `rXT` and `TSegT` (over `t3tp1Prog`) replaces the
old `TSegP1`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-- `t3_tp1`'s loop `.Ltp_l` for the cell `{a, b}` in one word: `MapP` with `rsi` = mask(a) | mask(b) and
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

/-- **`rPs`**: `cmpq %rdi, %r9; je .Ltr_P1s`, and `.Ltr_P1s`'s `jmp t3_tp1` (to `rXT`). -/
def TSegPs : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (nnt a b v2 : Nat),
    Fx P → At t P s fr d → MapP P nnt a b v2 0 0 d → a < P.n → b < P.n →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (a / 64 ≠ b / 64 ∧ q.pc = rA rP ∧ At t P s fr q.data ∧
          MapP P nnt a b v2 0 0 q.data) ∨
        (a / 64 = b / 64 ∧ q.pc = rXT ∧ At t P s fr q.data ∧ MapP P nnt a b v2 0 0 q.data))
      ⟨d, rA rPs⟩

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

/-! ## `t3_tp1` (`t3tp1Prog`, iteration 16) -/

abbrev tpL : Nat := 2          -- `.Ltp_l` (head, bottom-tested: rcx v1, rdx c2)
abbrev tpN : Nat := 10         -- `.Ltp_n` (`++v1`, the loop test)
abbrev tpX : Nat := 14         -- `jmp .Ltc_R_store`
abbrev tpHit : Nat := 15       -- `.Ltp_hit` (`++bucket[v1]`, `++c2`)

section
variable [WellFormedLayout t3tp1Prog]

/-- The address of directive `k` of `t3tp1Prog`. -/
noncomputable abbrev tpA (k : Nat) : Int64 := t3tp1Prog.toExecutable.addrOf k

/-- The exit: `jmp .Ltc_R_store`. -/
noncomputable abbrev tpXT : Int64 := tpA (tpX + 1) + -7294

end

/-- **TP** (`t3_tp1`, entered from `t3_tcR`'s `.Ltr_P1s` by `jmp t3_tp1` with `.Ltr_P1s`'s map
`MapP` and `a`, `b` in one word): the two-position row, by `jmp .Ltc_R_store` to `tpXT`, with the
same post as the old `TSegP1`. -/
def TSegT [WellFormedLayout t3tp1Prog] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt a b v2 v1 : Nat) (c2 : Int) (bk' : Nat → Int) (c2' : Int),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapP P nnt a b v2 v1 c2 d → RInv P nnt v2 s →
    a / 64 = b / 64 →
    v1 < v2 → v2 < nnt → a < P.n → b < P.n → 0 ≤ c2 → c2 ≤ v1 → v2 - v1 ≤ k →
    pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2 = (bk', c2') →
    Eventually (step1 t3tp1Prog.toExecutable)
      (fun st => st.pc = tpXT ∧ At t P { s with bucket := bk' } fr st.data ∧
        MapR P v2 st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2')
      ⟨d, tpA 0⟩

/-- The new segments of `t3_tcR` and `t3_targetcell` that iteration 11 adds (with iteration 16's
`t3_tp1`, `TSegT`, in place of the old P1 loop). -/
structure TcROk : Prop where
  hPs : ∀ [WellFormedLayout t3tcRProg], TSegPs
  hT : ∀ [WellFormedLayout t3tp1Prog], TSegT
  hWs : ∀ [WellFormedLayout t3tcRProg], TSegWs
  hW1w : ∀ [WellFormedLayout t3tcRProg], TSegW1w
  hWv : ∀ [WellFormedLayout t3tcRProg], TSegWv

end Track3.Targetcell
