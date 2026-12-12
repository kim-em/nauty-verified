import Track4.Fn.Refine.Base
import Track4.Fn.Refine.Prog
import Track4.Fn.Isautom
import Track4.Lib.RomInv
import NautyVerified.Spec.RefineFuel

/-!
# `refine`'s states between its block groups

The proof of `refine` is split at a few program points of `refineProg` (directive indices; see
the comments in `Prog.lean`):

* `50` (`L407df6`): after the three `DYNALLOC1`s;
* `66` (`L407e5b`): the head of the `while` loop, `rax = bit[hint]`;
* `76` (`L407e81`): `split1` chosen, its word of `active` in `rcx`, its address in `rdx`;
* `493` (`L4084bd`): the trivial splitter's pass;
* `143` (`L407fa0`): the nontrivial splitter's pass, at its first cell;
* `458` (`L408436`): after either pass;
* `656` (`L40871a`): `longcode = MASH(longcode, *numcells); *code = CLEANUP(longcode)`, then
  the epilogue.

Each segment is a `Prop` here (`Seg*`), proved in its own file. Every state is described by:

* `Fixed t P ctx`: the run's parameters (the entry state `t`, the body's parameters `P`);
* `Mach t P s`: the machine (stack pointer, direction flag, read-only memory, `bit[]` not
  shadowed);
* `Body P V` (`Base.lean`) and `FrOk t P V.fr`: the frame's constant slots (saved registers,
  argument copies);
* `Rep P V st`: the values hold HexGraphIso's `RefineSt` `st` (`lab`, `ptn`, `*numcells`,
  `active`, and the slots of `longcode`, `hint`, `maxpos`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)
open Track4.RefineC (StackArgs)

/-- Directive `k` of `refine` in the dense program. -/
noncomputable abbrev dA (k : Nat) : Int64 := denseProg.toExecutable.addrOf (7607 + k)

/-- The arrays and the fixed parts of the body (components 4 to 15 of `items`). -/
def Data (P : RP) (V : BV) : Mem 64 → Prop := sepList ((items P V).drop 4)

/-! ## The run's parameters -/

/-- The run's fixed facts: `P` belongs to the call whose entry state is `t`, the sizes, the
graph, naugraph.c's statics pointing at the work arrays, and `bit[]` in read-only memory. -/
structure Fixed (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) : Prop where
  r : P.r = t.regs.rsp.toBitVec
  n0 : 0 < P.n
  nlt : P.n < 1073741824
  nM : P.n ≤ 64 * P.M
  M0 : 0 < P.M
  Mlt : P.M < 33554432
  levlt : P.level < 2147483648
  rows : ∀ v < P.n, SetRep (fun w => P.gw (P.M * v + w)) P.M ctx.g[v]!
  nbW : P.nb .workperm = ptr P.pW
  nbS : P.nb .workset = ptr P.pS
  nbB : P.nb .bucket = ptr P.pB
  pS : P.pS.toNat + 8 * P.M ≤ 2 ^ 47
  bit : RomCells 8 bitTbl bitsU 64 t.rom
  /-- The entry `rsp` is `8` mod `16` (for the calls from the body). -/
  al : Kraken.X64.Stack.EntryAligned t

/-- The machine in the body: `rsp` at the frame, `df` clear, read-only memory unchanged and not
shadowed at `bit[]`. -/
structure Mach (t : MachineData) (P : RP) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 248#64
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent bitTbl 512 s.dmem

/-- The frame's slots that hold the saved registers. -/
structure Saved (t : MachineData) (fr : RF → Int) : Prop where
  rbx : fr .rbx = t.regs.rbx.toBitVec.toInt
  rbp : fr .rbp = t.regs.rbp.toBitVec.toInt
  r12 : fr .r12 = t.regs.r12.toBitVec.toInt
  r13 : fr .r13 = t.regs.r13.toBitVec.toInt
  r14 : fr .r14 = t.regs.r14.toBitVec.toInt
  r15 : fr .r15 = t.regs.r15.toBitVec.toInt

/-- The argument copies the prologue stores (`g`, `lab`, `ptn`, `level`, `numcells`, `count`,
`m`). -/
structure Args (P : RP) (fr : RF → Int) : Prop where
  g : BitVec.ofInt 64 (fr .s30) = P.g
  lab : BitVec.ofInt 64 (fr .s48) = P.pl
  ptn : BitVec.ofInt 64 (fr .s60) = P.pp
  level : BitVec.ofInt 32 (fr .s58) = BitVec.ofNat 32 P.level
  nc : BitVec.ofInt 64 (fr .sa0) = P.pnc
  cnt : BitVec.ofInt 64 (fr .s80) = P.pcnt
  M : BitVec.ofInt 64 (fr .sb0) = BitVec.ofNat 64 P.M

/-- The frame's constant slots from the loop on: also `8 m` twice. -/
structure FrOk (t : MachineData) (P : RP) (fr : RF → Int) : Prop where
  saved : Saved t fr
  args : Args P fr
  m8 : BitVec.ofInt 64 (fr .s28) = BitVec.ofNat 64 (8 * P.M)
  m8' : BitVec.ofInt 64 (fr .sb8) = BitVec.ofNat 64 (8 * P.M)

/-! ## The refinement state -/

/-- The values hold HexGraphIso's state `st`: `lab`, `ptn`, `*numcells`, `active`, and the slots
of `longcode` (`0x50`), `hint` (`0x70`) and `maxpos` (`0x98`). -/
structure Rep (P : RP) (V : BV) (st : RefineSt P.n) : Prop where
  lab : ∀ i < P.n, V.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (st.ptn[i]! : Int)
  nc : V.nc = (st.numcells : Int)
  act : SetRep V.aw P.M st.active
  code : BitVec.ofInt 64 (V.fr .s50) = BitVec.ofNat 64 st.longcode
  hint : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 st.hint
  maxpos : BitVec.ofInt 32 (V.fr .s98) = BitVec.ofNat 32 st.maxpos

/-- The facts about `st` the machine code needs (Clight `StInv`): sizes, entries in range, and the
scalars small enough for their `int` slots. -/
structure StI (P : RP) (st : RefineSt P.n) : Prop where
  labSize : st.lab.size = P.n
  labSmall : ∀ i < P.n, st.lab[i]! < P.n
  ptnSize : st.ptn.size = P.n
  ptnSmall : ∀ i < P.n, st.ptn[i]! < 2147483648
  ptnLast : st.ptn[P.n - 1]! ≤ P.level
  hint : st.hint < P.n
  maxpos : st.maxpos < P.n
  code : st.longcode < 2147483648
  nc : st.numcells < 2 * P.n

/-- Everything at a program point but the registers. -/
structure At (t : MachineData) (P : RP) (V : BV) (s : MachineData) : Prop where
  mach : Mach t P s
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ Body P V

/-! ## The segments -/

/-- The epilogue's result: `*code` written, the frame and the callees' stack given back. -/
def Done (t : MachineData) (P : RP) (V : BV) (code : Nat) (st : MachineState) : Prop :=
  st.pc = P.ra ∧ SysV.Ret 280 (cell 4 P.pcode code ⋆ Data P V) P.ra t st.data ∧
    st.data.rom = t.rom

/-- **`L40871a` to `ret`**: with `rax = *numcells` (`nc`, sign-extended) and `longcode` `lc` in
its slot, `refine` stores `CLEANUP(MASH(lc, nc))` and returns. -/
def SegFinish : Prop :=
  ∀ (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (V : BV) (s : MachineData)
    (lc nc : Nat), Fixed t P ctx → At t P V s →
    BitVec.ofInt 64 (V.fr .s50) = BitVec.ofNat 64 lc → lc < 2147483648 → nc < 2147483648 →
    s.regs.rax.toBitVec = BitVec.ofNat 64 nc →
    Eventually (step1 denseProg.toExecutable)
      (Done t P V (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash lc nc)))
      ⟨s, dA 656⟩

/-- At the loop head `L407e5b` with HexGraphIso's state `st` (`*numcells < n` checked):
`rax = bit[hint % 64]`, `r15d = m - 1`. -/
structure Head (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  lt : st.numcells < P.n
  rax : s.regs.rax.toBitVec = bitAt (st.hint % 64)
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- At `L40871a` with the state `st` the loop ended with: `rax = *numcells`. -/
structure Fin (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells

/-- **`L407e5b` to `L407e81` or `L40871a`**: the loop guard. When `pickSplit` finds nothing,
`L40871a` with `rax = *numcells`; otherwise `L407e81` with `split1` in `r14d`, the address of
its word of `active` in `rdx`, the word in `rcx` and `bit[split1 % 64]` in `rax` (two calls to
`nextelement`). Memory and the frame are unchanged. -/
def SegPick : Prop :=
  ∀ (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s : MachineData), Fixed t P ctx → Head t P st V s →
    Eventually (step1 denseProg.toExecutable)
      (fun st' =>
        (st'.pc = dA 656 ∧ Hex.GraphIso.Nauty.pickSplit st.active st.hint = none ∧
          ∃ V, Fin t P st V st'.data) ∨
        (st'.pc = dA 76 ∧ ∃ s1, Hex.GraphIso.Nauty.pickSplit st.active st.hint = some s1 ∧
          ∃ V, At t P V st'.data ∧ Rep P V st ∧
          st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1 ∧
          st'.data.regs.rdx.toBitVec = cellAddr 8 P.pact (s1 / 64) ∧
          st'.data.regs.rcx.toBitVec = V.aw (s1 / 64) ∧
          st'.data.regs.rax.toBitVec = bitAt (s1 % 64) ∧
          st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)))
      ⟨s, dA 66⟩

/-- The state after `DELELEMENT(active, split1)` and `longcode = MASH(longcode, split1 + split2)`
(the first lines of HexGraphIso's `refineStep`). -/
def stepSt {n : Nat} (level split1 : Nat) (st : RefineSt n) : RefineSt n :=
  let split2 := Hex.GraphIso.Nauty.cellEnd st.ptn level split1
  { st with active := st.active.erase split1,
            longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + split2) }

/-- `stepSt`, then the nontrivial pass's `MASH(longcode, split2 - split1 + 1)`. -/
def ntSt {n : Nat} (level split1 : Nat) (st : RefineSt n) : RefineSt n :=
  let split2 := Hex.GraphIso.Nauty.cellEnd st.ptn level split1
  let st1 := stepSt level split1 st
  { st1 with longcode := Hex.GraphIso.Nauty.mash st1.longcode (split2 - split1 + 1) }

theorem refineStep_eq {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level split1 : Nat)
    (st : RefineSt n) :
    Hex.GraphIso.Nauty.refineStep ctx level split1 st =
      if split1 = Hex.GraphIso.Nauty.cellEnd st.ptn level split1 then
        Hex.GraphIso.Nauty.refineTrivial ctx level split1 (stepSt level split1 st)
      else
        Hex.GraphIso.Nauty.refineNontrivial ctx level split1
          (Hex.GraphIso.Nauty.cellEnd st.ptn level split1) (stepSt level split1 st) := by
  unfold Hex.GraphIso.Nauty.refineStep stepSt
  by_cases h : split1 = Hex.GraphIso.Nauty.cellEnd st.ptn level split1
  · rw [if_pos h, if_pos (beq_iff_eq.mpr h)]
  · rw [if_neg h, if_neg (by simpa using h)]

/-- At the trivial pass `L4084bd` for the splitter `split1`, from the state `st` (`stepSt`
taken): `rdx = 4 split1`, `r15d = m - 1`. -/
structure TrivIn (t : MachineData) (P : RP) (split1 : Nat) (st : RefineSt P.n)
    (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * split1)
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- At the nontrivial pass `L407fa0`, first cell: the splitter cell's set in `workset`, its code
taken (`longcode = MASH(longcode, split2 - split1 + 1)`, the state `st`), `cell1 = 0` in the slot
`0x18`, `r13 = workset`, `r12 = bucket`, the slot `0x78` `workperm`, the slot `0xa8` `lab + 8`,
`r15d = m - 1`. -/
structure NontrivIn (t : MachineData) (P : RP) (W : VSet P.n) (st : RefineSt P.n)
    (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  ws : SetRep V.ws P.M W
  cell1 : BitVec.ofInt 32 (V.fr .s18) = 0#32
  wp : BitVec.ofInt 64 (V.fr .s78) = P.pW
  lab8 : BitVec.ofInt 64 (V.fr .sa8) = P.pl + 8#64
  r13 : s.regs.r13.toBitVec = P.pS
  r12 : s.regs.r12.toBitVec = P.pB
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- After either pass, at `L408436`, with the state `st` (and its `StI`): `r15d = m - 1`. -/
structure Out (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- **`L407e81` to the passes**: `DELELEMENT(active, split1)`, the end `split2` of `split1`'s
cell, `MASH(longcode, split1 + split2)` (`stepSt`); then the trivial pass's entry, or (after
`EMPTYSET(workset)` — a `memset` — the splitter cell's members put in `workset`, and
`MASH(longcode, split2 - split1 + 1)`) the nontrivial pass's. -/
def SegStep : Prop :=
  ∀ (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (split1 : Nat) (V : BV) (s : MachineData), Fixed t P ctx → At t P V s → Rep P V st →
    StI P st → st.numcells < P.n → split1 < P.n →
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 split1 →
    s.regs.rdx.toBitVec = cellAddr 8 P.pact (split1 / 64) →
    s.regs.rcx.toBitVec = V.aw (split1 / 64) →
    s.regs.rax.toBitVec = bitAt (split1 % 64) →
    s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) →
    Eventually (step1 denseProg.toExecutable)
      (fun st' =>
        (st'.pc = dA 493 ∧ split1 = Hex.GraphIso.Nauty.cellEnd st.ptn P.level split1 ∧
          ∃ V, TrivIn t P split1 (stepSt P.level split1 st) V st'.data) ∨
        (st'.pc = dA 143 ∧ split1 ≠ Hex.GraphIso.Nauty.cellEnd st.ptn P.level split1 ∧
          ∃ V, NontrivIn t P
            (Hex.GraphIso.Nauty.worksetOf P.n st.lab split1
              (Hex.GraphIso.Nauty.cellEnd st.ptn P.level split1))
            (ntSt P.level split1 st) V st'.data))
      ⟨s, dA 76⟩

/-- **The trivial pass, `L4084bd` to `L408436`**: HexGraphIso's `refineTrivial`. -/
def SegTrivial : Prop :=
  ∀ (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (split1 : Nat) (V : BV) (s : MachineData), Fixed t P ctx → TrivIn t P split1 st V s →
    StI P st → st.numcells < P.n → split1 < P.n →
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = dA 458 ∧
        ∃ V, Out t P (Hex.GraphIso.Nauty.refineTrivial ctx P.level split1 st) V st'.data)
      ⟨s, dA 493⟩

/-- **The nontrivial pass, `L407fa0` to `L408436`**: HexGraphIso's `refineNontrivial.go` over
the cells of the partition at the pass's start, with the splitter set `W`. -/
def SegNontrivial : Prop :=
  ∀ (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (W : VSet P.n) (V : BV) (s : MachineData), Fixed t P ctx → NontrivIn t P W st V s →
    StI P st → st.numcells < P.n →
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = dA 458 ∧ ∃ V,
        Out t P (Hex.GraphIso.Nauty.refineNontrivial.go ctx P.level W
          (Hex.GraphIso.Nauty.cells st.ptn P.level P.n) st) V st'.data)
      ⟨s, dA 143⟩

/-- **`L408436`**: the loop test `*numcells < n`; to the loop head with `rax = bit[hint % 64]`,
or to `L40871a` with `rax = *numcells`. -/
def SegPassEnd : Prop :=
  ∀ (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s : MachineData), Fixed t P ctx → Out t P st V s →
    Eventually (step1 denseProg.toExecutable)
      (fun st' =>
        (st'.pc = dA 66 ∧ st.numcells < P.n ∧ ∃ V, Head t P st V st'.data) ∨
        (st'.pc = dA 656 ∧ P.n ≤ st.numcells ∧ ∃ V, Fin t P st V st'.data))
      ⟨s, dA 458⟩

/-- At `L407df6`, after the allocations, with the frame's argument copies stored. -/
structure Start (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) : Prop where
  mach : Mach t P s
  saved : Saved t V.fr
  args : Args P V.fr
  mem : s.dmem =⋆ Body P V
  lab : ∀ i < P.n, V.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (st.ptn[i]! : Int)
  nc : V.nc = (st.numcells : Int)
  act : SetRep V.aw P.M st.active

/-- **`L407df6`**: `longcode = *numcells`, `hint = maxpos = 0`, the slots of `8 m`, `r15d = m - 1`,
then the loop test: to the loop head, or (`*numcells ≥ n`) to `L40871a`. The state is HexGraphIso's
initial one (`RefineC.initSt`). -/
def SegStart : Prop :=
  ∀ (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (lab ptn : Array Nat)
    (active : VSet P.n) (numcells : Nat) (V : BV) (s : MachineData), Fixed t P ctx →
    Start t P (RefineC.initSt lab ptn active numcells) V s → StI P (RefineC.initSt lab ptn active numcells) →
    Eventually (step1 denseProg.toExecutable)
      (fun st' =>
        (st'.pc = dA 66 ∧ numcells < P.n ∧
          ∃ V, Head t P (RefineC.initSt lab ptn active numcells) V st'.data) ∨
        (st'.pc = dA 656 ∧ P.n ≤ numcells ∧
          ∃ V, Fin t P (RefineC.initSt lab ptn active numcells) V st'.data))
      ⟨s, dA 50⟩

/-! ## The prologue -/

/-- `refine`'s entry in the dense image (`chunk048`'s index 0, `0x407d10`). -/
noncomputable def denseRefine : Int64 := denseProg.toExecutable.addrOf 7607

/-- The body's parameters of the call from the entry state `t`, with the work arrays at `pW`,
`pS`, `pB`, naugraph.c's statics `nb` and the rest of memory `Other`. -/
def mkP (n M level : Nat) (t : MachineData) (ra : Int64) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp pnc pcnt pact pcode pW pS pB : BitVec 64) (nb : NaugraphF → Int)
    (Other : Mem 64 → Prop) : RP :=
  { n, M, level, r := t.regs.rsp.toBitVec, ra, g, gw, pl, pp, pnc, pcnt, pact, pcode, pW, pS, pB,
    nb, Other }

/-- `RefineContract`'s precondition. -/
def RPre (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop :=
  SysV.Call d (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
    (RefineC.RefineMem ctx g gw M pl pp pnc pcnt pact (RefineC.initSt lab ptn active numcells)
      dnSz dn ⋆ Owned 4 pcode ⋆ Heap ⋆ R)) ra t ∧
  t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
  t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
  t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pcnt ∧
  t.rom = denseImage.romMem ∧ Absent 0x40dba0#64 512 t.dmem ∧
  RefineC.RefinePre n M level lab ptn numcells

/-- What the body's final memory gives back: with `st`'s arrays in the values `V`, the body's
memory at the return is the contract's. -/
def CloseOk (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (P : RP) (dnSz dn : Int)
    (R : Mem 64 → Prop) : Prop :=
  ∀ (st : RefineSt n) (V : BV) (code : Int) (m : Mem 64),
    (∀ i < n, V.lab i = (st.lab[i]! : Int)) → (∀ i < n, V.ptn i = (st.ptn[i]! : Int)) →
    V.nc = (st.numcells : Int) → SetRep V.aw P.M st.active → st.lab.size = n →
    st.ptn.size = n →
    (m =⋆ Owned 8 P.r ⋆ (Reserve 280 P.r ⋆ (cell 4 P.pcode code ⋆ Data P V))) →
    m =⋆ Owned 8 P.r ⋆ (Reserve d P.r ⋆ (StackArgs P.r P.pact P.pcode P.M n ⋆
      (RefineC.RefineMem ctx P.g P.gw P.M P.pl P.pp P.pnc P.pcnt P.pact st dnSz dn ⋆
        cell 4 P.pcode code ⋆ Heap ⋆ Junk ⋆ R)))

/-- **The prologue, `0x407d10` to `L407df6`**: the six pushes, the frame, the argument copies, and
naugraph.c's three `DYNALLOC1`s (`workperm` `n` ints, `workset` `m` setwords, `bucket` `n + 2`
ints; each `free` of the old block and `nauty_zalloc` of the new one, whose non-null result rules
out `alloc_error`). The continuation gets the body's parameters (`mkP`), `Fixed`, `Start` with
`initSt`, and `CloseOk` for the end. -/
def SegPrologue : Prop :=
  ∀ (d : Nat), 280 ≤ d → ∀ {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData)
    (Q : Proc → Prop),
    RPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra t →
    (∀ (pW pS pB : BitVec 64) (nb : NaugraphF → Int) (Other : Mem 64 → Prop) (V : BV)
        (s : MachineData),
      Fixed t (mkP n M level t ra g gw pl pp pnc pcnt pact pcode pW pS pB nb Other) ctx →
      Start t (mkP n M level t ra g gw pl pp pnc pcnt pact pcode pW pS pB nb Other)
        (RefineC.initSt lab ptn active numcells) V s →
      CloseOk d ctx (mkP n M level t ra g gw pl pp pnc pcnt pact pcode pW pS pB nb Other)
        dnSz dn R →
      Eventually (Proc.step denseImage) Q ⟨⟨s, dA 50⟩, os, none⟩) →
    Eventually (Proc.step denseImage) Q ⟨⟨t, denseRefine⟩, os, none⟩

/-! ## From `refineProg` to the dense program -/

theorem at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- A run of `refineProg` (under any layout) from directive `k` is a run of the dense program
from `dA k`; the postcondition sees directive addresses through `A j` (`j ≤ 709`). -/
theorem xfer (F : (Nat → Int64) → MachineState → Prop) (k : Nat) (hk : k ≤ 709)
    (s : MachineData)
    (h : ∀ [WellFormedLayout refineProg], Eventually (step1 refineProg.toExecutable)
      (F fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf k⟩) :
    Eventually (step1 denseProg.toExecutable) (F fun j => dA (min j 709)) ⟨s, dA k⟩ := by
  have key : ∀ q : Program, q = refineProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf (min j 709))
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  have h1 := chunk048_eventually (@key chunk048 chunk048_eq chunk048_WF)
  have e : (fun j => (letI := chunk048_WF; chunk048.toExecutable.addrOf (min j 709))) =
      fun j => dA (min j 709) := funext fun j => chunk048_addrOf _ (Nat.min_le_right _ _)
  rw [e, chunk048_addrOf k hk] at h1
  exact h1

end Track4.Fn.RefineP
