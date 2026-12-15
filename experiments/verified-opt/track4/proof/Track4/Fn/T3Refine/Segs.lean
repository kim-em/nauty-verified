import Track4.Fn.T3Refine.State

/-!
# `t3_refine`'s segment statements (Tier A)

One `Prop` per segment between the program points of `State.lean` (directive indices `k*` of
`t3Prog`), each proved in its own file, for any layout (`[WellFormedLayout t3Prog]`), against
P1's model (`Model.lean`). The composition (Tier C) runs:

```
kPush --SegStart--> kMain --SegHead--> kFinish --SegFinish--> ret
                      |                kPicked
                      |                kRet1 - 16667 (call 1: nextelement(active, m, hint))
       kRet1 --SegRet1--> kPicked | kRet2 - 16693 (call 2: nextelement(active, m, -1))
       kRet2 --SegRet2--> kPicked | kFinish
       kPicked --SegSplit2--> kT (split1 = split2) | kNt (split1 ≠ split2)
       kT --SegTriv--> kMain                      (model: pass = trivCells ...)
       kNt --SegNt--> kMain                       (model: pass = ntCells ...)
           = kNt --SegNtW--> kNCell --SegNCell--> kNDone --SegNDone--> kMain
```

Conventions. `*numcells` only grows in a pass, so a pass segment takes the bound
`s'.numcells < 2 n` of its result (from `inv_glob` at the next loop head) for its 32-bit
increments. A segment's model result is a hypothesis (`f ... = some s'`): the pure proof
(`run_refine`) gives `run P s = some _`, so every sub-result is `some`. The facts about the
model state the code needs are `Glob` (global; supplied by the composer from the pure side)
and `Scr` (scratch `int` ranges and `longcode`; each segment proves it of its output). The
interface for the composition is `SegStart`, `SegHead`, `SegRet1`, `SegRet2`, `SegSplit2`,
`SegTriv`, `SegNt`, `SegFinish`. The inner heads `SegTCell`, `SegNCell` (with the invariant
`HInv`) are suggestions for the loop agents, who may change them (and `HInv`): nothing else
uses them.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-! ## Model terms -/

/-- The state the main loop starts with (`Model.run`'s `let`s). -/
def initS (P : TP) (s : St) : St :=
  { s with count := build P.par s.ptn P.n 0 0 (upd s.count 0 P.n), hint := 0, maxpos := 0,
           longcode := s.numcells.toNat }

theorem run_eq (P : TP) (s : St) :
    run P.par s = match loop P.par (4 * P.n + 8) (initS P s) with
      | none => none
      | some s => let lc := mash s.longcode s.numcells.toNat
                  some ({ s with longcode := lc }, cleanup lc) := rfl

/-- `split2`, the end of the cell at `split1`. -/
def split2Of (P : TP) (s : St) (split1 : Nat) : Nat :=
  cellEnd s.ptn (P.level : Int) (P.n - split1) split1

/-- The main loop's state before the pass: `DELELEMENT(active, split1)`,
`longcode = MASH(longcode, split1 + split2)`. -/
def delS (P : TP) (s : St) (split1 : Nat) : St :=
  { s with active := delElt s.active split1,
           longcode := mash s.longcode (split1 + split2Of P s split1) }

/-- `workset` of a nontrivial splitter `[split1, split2]`. -/
def ntWs (P : TP) (s : St) (split1 split2 : Nat) : Nat → BitVec 64 :=
  wsFill s.lab (split2 + 1 - split1) split1 (wsClear P.M s.ws)

/-- The nontrivial pass's splitter record. -/
def ntSp (P : TP) (s : St) (split1 split2 : Nat) : Spl :=
  { wlo := wsLo (ntWs P s split1 split2) P.M 0,
    wn := wsHi (ntWs P s split1 split2) P.M P.M - wsLo (ntWs P s split1 split2) P.M 0,
    pair := split2 = split1 + 1, v1 := (s.lab split1).toNat, v2 := (s.lab split2).toNat }

/-- The nontrivial pass's state at its first cell. -/
def ntS (P : TP) (s : St) (split1 split2 : Nat) : St :=
  { s with ws := ntWs P s split1 split2, longcode := mash s.longcode (split2 - split1 + 1) }

theorem pass_triv (P : TP) (s : St) (split1 : Nat) :
    pass P.par split1 split1 s = trivCells P.par (s.lab split1).toNat (P.n + 1) 0 0 s := by
  simp [pass]

theorem pass_nt (P : TP) (s : St) {split1 split2 : Nat} (h : split1 ≠ split2) :
    pass P.par split1 split2 s =
      ntCells P.par (ntSp P s split1 split2) (P.n + 1) 0 0 (ntS P s split1 split2) := by
  simp [pass, h, ntSp, ntS, ntWs]

/-! ## Interfaces -/

/-- At `nextelement`'s entry after a `call` with return address `ret`: `SysV.Call 0` with the
body (less nextelement's slot, which holds `ret`), Map T and the arguments
`(active, m, pos)`. -/
structure CallSt (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (ret : Int64) (pos : Int)
    (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = P.r - 192#64
  df : d.df = false
  rom : d.rom = t.rom
  mem : d.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ BodyC P s fr
  fix : FrFix t P fr
  loc : Loc s fr
  mapT : MapT P d
  rdi : d.regs.rdi.toBitVec = P.pact
  rsi : d.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M
  rdx : d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos

/-- After the epilogue's `ret`: back at the return address with `rsp` above it, the saved
registers restored, `*code = code`, the frame and nextelement's slot still as the body's. -/
structure Done (t : MachineData) (P : TP) (s : St) (code : Int) (st : MachineState) : Prop where
  pc : st.pc = P.ra
  rsp : st.data.regs.rsp.toBitVec = P.r + 8#64
  df : st.data.df = false
  rom : st.data.rom = t.rom
  saved : SavedRegs t st.data
  mem : ∃ fr, st.data.dmem =⋆ BodyF P s fr code

/-- The local invariant at the passes' list heads (suggestion; see the module doc). -/
structure HInv (P : TP) (cell1 : Nat) (s : St) : Prop where
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  ptn : ∀ i < P.n, I32 (s.ptn i)
  ptnLast : s.ptn (P.n - 1) ≤ P.level
  nc : 0 ≤ s.numcells
  hint : 0 ≤ s.hint ∧ s.hint < P.n
  maxpos : 0 ≤ s.maxpos ∧ s.maxpos < P.n
  scr : Scr P s

section Segs
variable [WellFormedLayout t3Prog]

/-- Directive `k`'s address. -/
noncomputable abbrev tA (k : Nat) : Int64 := t3Prog.toExecutable.addrOf k

/-! ## Start: prologue, cell list, locals (K1) -/

/-- **`kPush` to `.Linit`**: the six pushes, the frame slots, Map T, `count[0] = n`,
`prev = cell1 = 0`. `d` is the state after the guard (`Agree t d`); `fr` the frame's old
contents. -/
def SegPro : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → Agree t d → t.regs.rsp.toBitVec = P.r → t.df = false →
    t.regs.rdi.toBitVec = P.g → t.regs.rsi.toBitVec = P.pl → t.regs.rdx.toBitVec = P.pp →
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level → t.regs.r8.toBitVec = P.pnc →
    t.regs.r9.toBitVec = P.pcnt → (d.dmem =⋆ Body P s fr) →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kInit ∧
        ∃ fr', At t P { s with count := upd s.count 0 P.n } fr' st.data ∧ MapT P st.data ∧
          st.data.regs.rax.toBitVec = 0#64 ∧ st.data.regs.rdx.toBitVec = 0#64 ∧
          st.data.regs.r8.toBitVec = P.pnc)
      ⟨d, tA kPush⟩

/-- **`.Linit` (head) to `.Linit_done`**: the cell list build from `cell1` (`rax`) with last
listed start `prev` (`rdx`), fuel `k ≥ n - cell1`. -/
def SegInit : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k cell1 prev : Nat),
    Fx P → At t P s fr d → MapT P d → (∀ i < P.n, I32 (s.ptn i)) →
    s.ptn (P.n - 1) ≤ P.level → cell1 ≤ P.n → prev < P.n → P.n - cell1 ≤ k →
    d.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rdx.toBitVec = BitVec.ofNat 64 prev →
    d.regs.r8.toBitVec = P.pnc →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kInitDone ∧
        ∃ fr', At t P { s with count := build P.par s.ptn k cell1 prev s.count } fr' st.data ∧
          MapT P st.data ∧ st.data.regs.r8.toBitVec = P.pnc)
      ⟨d, tA kInit⟩

/-- **`.Linit_done` to `.Lmain`**: `longcode = *numcells; hint = 0; maxpos = 0`. -/
def SegInitDone : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    At t P s fr d → MapT P d → d.regs.r8.toBitVec = P.pnc →
    0 ≤ s.numcells → s.numcells < 2147483648 →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧
        AtT t P { s with hint := 0, maxpos := 0, longcode := s.numcells.toNat } st.data)
      ⟨d, tA kInitDone⟩

/-- **`kPush` to `.Lmain`** (`SegPro`, `SegInit`, `SegInitDone`): the main loop's head with
`initS P s`. -/
def SegStart : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → Agree t d → t.regs.rsp.toBitVec = P.r → t.df = false →
    t.regs.rdi.toBitVec = P.g → t.regs.rsi.toBitVec = P.pl → t.regs.rdx.toBitVec = P.pp →
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level → t.regs.r8.toBitVec = P.pnc →
    t.regs.r9.toBitVec = P.pcnt → (d.dmem =⋆ Body P s fr) →
    (∀ i < P.n, I32 (s.ptn i)) → s.ptn (P.n - 1) ≤ P.level →
    0 ≤ s.numcells → s.numcells < 2147483648 →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P (initS P s) st.data)
      ⟨d, tA kPush⟩

/-! ## The main loop's head and the `nextelement` calls (main-loop agent) -/

/-- **`.Lmain`**: `*numcells ≥ n` to `.Lfinish`; `hint` active to `.Lpicked` (`rdx = hint`);
otherwise the first `call` (`nextelement(active, m, hint)`, return address `kRet1`). -/
def SegHead : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s →
    Eventually (step1 t3Prog.toExecutable)
      (fun st =>
        (st.pc = tA kFinish ∧ ¬ s.numcells < P.n ∧ At t P s fr st.data ∧ MapT P st.data) ∨
        (st.pc = tA kPicked ∧ s.numcells < P.n ∧ isElt s.active s.hint.toNat = true ∧
          At t P s fr st.data ∧ MapT P st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofNat 64 s.hint.toNat) ∨
        (st.pc = tA kRet1 + (-16672) ∧ s.numcells < P.n ∧ isElt s.active s.hint.toNat = false ∧
          CallSt t P s fr (tA kRet1) s.hint st.data))
      ⟨d, tA kMain⟩

/-- **After the first call** (`eax` = its result `v`): `v ≥ 0` to `.Lpicked` (`rdx = v`),
otherwise the second `call` (`nextelement(active, m, -1)`, return address `kRet2`). -/
def SegRet1 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v : Int),
    Fx P → At t P s fr d → Loc s fr → MapT P d →
    (d.regs.rax.toBitVec.setWidth 32).toInt = v →
    Eventually (step1 t3Prog.toExecutable)
      (fun st =>
        (0 ≤ v ∧ st.pc = tA kPicked ∧ At t P s fr st.data ∧ MapT P st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v) ∨
        (v < 0 ∧ st.pc = tA kRet2 + (-16698) ∧ CallSt t P s fr (tA kRet2) (-1) st.data))
      ⟨d, tA kRet1⟩

/-- **After the second call**: `v ≥ 0` to `.Lpicked` (`rdx = v`), otherwise `.Lfinish`. -/
def SegRet2 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v : Int),
    Fx P → At t P s fr d → Loc s fr → MapT P d →
    (d.regs.rax.toBitVec.setWidth 32).toInt = v →
    Eventually (step1 t3Prog.toExecutable)
      (fun st =>
        (0 ≤ v ∧ st.pc = tA kPicked ∧ At t P s fr st.data ∧ MapT P st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v) ∨
        (v < 0 ∧ st.pc = tA kFinish ∧ At t P s fr st.data ∧ MapT P st.data))
      ⟨d, tA kRet2⟩

/-! ## The splitter (K1) -/

/-- **`.Lpicked` to the pass**: `DELELEMENT(active, split1)`, the scan for `split2` (`rsi`),
`MASH(longcode, split1 + split2)`; to region T if `split1 = split2`, else to `.Lnt`. -/
def SegSplit2 : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 : Nat),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s → split1 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => ∃ fr', At t P (delS P s split1) fr' st.data ∧ Loc (delS P s split1) fr' ∧
        MapT P st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofNat 64 split1 ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (split2Of P s split1) ∧
        ((st.pc = tA kT ∧ split1 = split2Of P s split1) ∨
         (st.pc = tA kNt ∧ split1 ≠ split2Of P s split1)))
      ⟨d, tA kPicked⟩

/-! ## The passes (trivial-pass and nontrivial-pass agents) -/

/-- **Region T** (`kT` to `.Lmain`): the trivial pass of `split1` (`rdx`). -/
def SegTriv : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 : Nat)
    (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s → split1 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 →
    trivCells P.par (s.lab split1).toNat (P.n + 1) 0 0 s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, tA kT⟩

/-- **`.Lt_cell`** (head; suggestion): the trivial pass from `cell1` (`r8`), `prev` (`r11`),
`gptr` (`rdi`) the row of `v`, fuel `k`. -/
def SegTCell : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (v k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → HInv P cell1 s → v < P.n → prev < P.n →
    d.regs.rdi.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v)) →
    d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 → d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    trivCells P.par v k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, tA kTCell⟩

/-- **`.Lnt` to `.Lmain`**: the nontrivial pass of `[split1, split2]` (`rdx`, `rsi`). -/
def SegNt : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 split2 : Nat)
    (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s →
    split1 < split2 → split2 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 → d.regs.rsi.toBitVec = BitVec.ofNat 64 split2 →
    ntCells P.par (ntSp P s split1 split2) (P.n + 1) 0 0 (ntS P s split1 split2) = some s' →
    s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, tA kNt⟩

/-- **`.Lnt` to `.Ln_cell`**: the workset, its window, `MASH(longcode, split2 - split1 + 1)`,
the counting mode (Map N), `cell1 = prev = 0`. -/
def SegNtW : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 split2 : Nat),
    Fx P → At t P s fr d → Loc s fr → MapT P d → Glob P s → Scr P s →
    split1 < split2 → split2 < P.n →
    d.regs.rdx.toBitVec = BitVec.ofNat 64 split1 → d.regs.rsi.toBitVec = BitVec.ofNat 64 split2 →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kNCell ∧
        ∃ fr', At t P (ntS P s split1 split2) fr' st.data ∧ Loc (ntS P s split1 split2) fr' ∧
          MapN P (ntSp P s split1 split2) (ntS P s split1 split2).ws fr' st.data ∧ SpOk P (ntSp P s split1 split2) ∧
          st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.r11.toBitVec = 0#64)
      ⟨d, tA kNt⟩

/-- **`.Ln_cell`** (head; suggestion) to `.Ln_done`: the nontrivial pass from `cell1` (`r8`),
`prev` (`r11`), fuel `k`. -/
def SegNCell : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp s.ws fr d → SpOk P sp → HInv P cell1 s →
    prev < P.n → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCells P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kNDone ∧
        ∃ fr', At t P s' fr' st.data ∧ Loc s' fr' ∧ st.data.regs.r12.toBitVec = P.pl ∧
          st.data.regs.r14.toBitVec = P.pcnt ∧ Scr P s')
      ⟨d, tA kNCell⟩

/-- **`.Ln_done` to `.Lmain`**: Map T's `r13`, `r15`, `rbp` back from the frame (K1). -/
def SegNDone : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    At t P s fr d → Loc s fr → d.regs.r12.toBitVec = P.pl → d.regs.r14.toBitVec = P.pcnt →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s st.data)
      ⟨d, tA kNDone⟩

/-! ## The end (K1) -/

/-- **`.Lfinish` to `ret`**: `longcode = MASH(longcode, *numcells)`, `*code = CLEANUP(...)`,
the epilogue. -/
def SegFinish : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    At t P s fr d → Loc s fr → 0 ≤ s.numcells → s.numcells < 2147483648 →
    s.longcode < 2147483648 →
    Eventually (step1 t3Prog.toExecutable)
      (Done t P s (cleanup (mash s.longcode s.numcells.toNat) : Nat))
      ⟨d, tA kFinish⟩

end Segs

end Track3.Refine
