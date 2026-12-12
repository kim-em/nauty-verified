import Track4.Fn.Refine1.Frame
import Track4.Lib.RomInv
import Track4.Fn.Isautom
import Track4.Fn.DenseNextelement
import Track4.Lib.Memset
import Track4.Fn.Free

/-!
# The states of `refine1`'s body

The predicates the block lemmas of `refine1` (`Refine1/*.lean`) are stated with.

* `Env`: what does not change during the body: the graph `ctx` and its words `gw` at `g`, the
  argument pointers, `level`, `n`, naugraph.c's statics `nb` after the two `DYNALLOC`s (so
  `nb .workperm`/`nb .bucket` point to blocks of at least `n`/`n + 2` ints), the entry state
  `t` (the saved registers), the return address and the caller's memory `Rest` (the heap, the
  abandoned blocks and the frame `R` of the contract).
* `Body E st w`: memory holding the refinement state `st` (HexGraphIso's `RefineSt`): the graph,
  `lab`, `ptn`, `*numcells`, the `active` word `w`, the scratch arrays (`count`, naugraph.c's
  statics and work blocks), `*code` (owned) and `Rest`.
* `Mem E st w b s`: `s.dmem` is the frame (`frameR`, slots `b`), the return address, the stack
  arguments and `Body E st w`; `Slots E b`: the slots holding the argument copies and the saved
  registers; `Base E s`: `rsp`, `df`, read-only memory.
* The program points of the main loop: `Head` (`L4088bf`, index 47: the loop test with
  `numcells < n` known), `AfterPass` (`L408d99`, index 366, after a splitting pass), `TrivEntry`
  (`L408df7`, index 389), `NtEntry` (`0x408948`, index 81), `ExitPt` (`L409014`, index 538).
* `StInv`: HexGraphIso's invariants the code needs (Clight `StInv`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC

/-! ## Frame slots -/

theorem frame_load {a : BitVec 64} {b : FrameF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR a).At b ⋆ F) (f : FrameF) :
    m =⋆ Eq ((Int.toBytes f.width (b f)).At (a + BitVec.ofNat 64 f.off)) ⋆
      ((frameR a).rest b f ⋆ F) :=
  (frameR a).load h f

theorem frame_store {a : BitVec 64} {b : FrameF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR a).At b ⋆ F) (f : FrameF) (v : Int) :
    m.storeInt (a + BitVec.ofNat 64 f.off) f.width v =⋆ (frameR a).At (setF b f v) ⋆ F :=
  (frameR a).store h f v

/-! ## The environment -/

/-- What stays fixed during `refine1`'s body. -/
structure Env (n : Nat) where
  ctx : Hex.GraphIso.Nauty.Ctx n
  gw : Nat → BitVec 64
  g : BitVec 64
  pl : BitVec 64
  pp : BitVec 64
  pnc : BitVec 64
  pcnt : BitVec 64
  pact : BitVec 64
  pcode : BitVec 64
  level : Nat
  /-- naugraph.c's statics after the allocations. -/
  nb : NaugraphF → Int
  /-- The state at entry (the stack pointer and the registers to restore). -/
  t : MachineData
  ra : Int64
  /-- The caller's memory: heap, abandoned blocks and the contract's frame. -/
  Rest : Mem 64 → Prop

namespace Env
variable {n : Nat} (E : Env n)

/-- The entry `rsp` (the return address cell). -/
abbrev r : BitVec 64 := E.t.regs.rsp.toBitVec
/-- The body's `rsp`. -/
abbrev a : BitVec 64 := E.t.regs.rsp.toBitVec - 216#64

/-- The facts about the environment the body relies on. -/
structure Ok : Prop where
  n0 : 0 < n
  n64 : n ≤ 64
  levlt : E.level < 2147483648
  rows : ∀ v < n, SetRep (fun w => E.gw (1 * v + w)) 1 E.ctx.g[v]!
  wcap : (n : Int) ≤ E.nb .workpermSz
  bcap : (n : Int) + 2 ≤ E.nb .bucketSz
  rom : RomCells 8 bitTbl bitsU 64 denseImage.romMem

end Env

/-- naugraph.c's statics `nb` with its three work blocks. -/
def WorkB (nb : NaugraphF → Int) : Mem 64 → Prop :=
  naugraphR.At nb ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
    (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)))

/-- The scratch memory between two passes: `count`, the work blocks, `*code` and the caller's
memory. -/
def Scratch {n : Nat} (E : Env n) : Mem 64 → Prop :=
  Owned (4 * n) E.pcnt ⋆ (WorkB E.nb ⋆ (Owned 4 E.pcode ⋆ E.Rest))

/-- Memory holding the refinement state `st` with `active` the word `w`, the scratch `S`. -/
def BodyS {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (S : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
    (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (cell 4 E.pnc st.numcells ⋆
      (cell 8 E.pact w.toInt ⋆ S))))

/-- `BodyS` with the scratch between passes. -/
abbrev Body {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) : Mem 64 → Prop :=
  BodyS E st w (Scratch E)

/-- The stack above the frame: the return address and the stack arguments. -/
def Above {n : Nat} (E : Env n) : Mem 64 → Prop :=
  RetCell E.ra E.r ⋆ StackArgs E.r E.pact E.pcode 1 n

/-- The whole memory: the frame with slots `b`, the stack above it, and `B`. -/
def MemAt {n : Nat} (E : Env n) (b : FrameF → Int) (B : Mem 64 → Prop) (s : MachineData) : Prop :=
  s.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ B)

/-- The slots that hold the argument copies and the saved registers. -/
structure Slots {n : Nat} (E : Env n) (b : FrameF → Int) : Prop where
  g : BitVec.ofInt 64 (b .g) = E.g
  lab : BitVec.ofInt 64 (b .lab) = E.pl
  ptn : BitVec.ofInt 64 (b .ptn) = E.pp
  nc : BitVec.ofInt 64 (b .nc) = E.pnc
  cnt : BitVec.ofInt 64 (b .cnt) = E.pcnt
  lab8 : BitVec.ofInt 64 (b .lab8) = E.pl + 8#64
  rbx : BitVec.ofInt 64 (b .sRbx) = E.t.regs.rbx.toBitVec
  rbp : BitVec.ofInt 64 (b .sRbp) = E.t.regs.rbp.toBitVec
  r12 : BitVec.ofInt 64 (b .sR12) = E.t.regs.r12.toBitVec
  r13 : BitVec.ofInt 64 (b .sR13) = E.t.regs.r13.toBitVec
  r14 : BitVec.ofInt 64 (b .sR14) = E.t.regs.r14.toBitVec
  r15 : BitVec.ofInt 64 (b .sR15) = E.t.regs.r15.toBitVec

/-- `rsp`, the direction flag and read-only memory in the body. -/
structure Base {n : Nat} (E : Env n) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = E.a
  df : s.df = false
  rom : RomInv denseImage.romMem bitTbl 512 s

/-- The slots holding `st`'s scalars: `longcode`, `hint`, `maxpos`. -/
structure Scal {n : Nat} (b : FrameF → Int) (st : RefineSt n) : Prop where
  code : BitVec.ofInt 64 (b .code) = BitVec.ofNat 64 st.longcode
  hint : BitVec.ofInt 32 (b .hint) = BitVec.ofNat 32 st.hint
  maxpos : BitVec.ofInt 32 (b .maxpos) = BitVec.ofNat 32 st.maxpos

/-- HexGraphIso's invariants of the state that the code needs (Clight `StInv`). -/
structure StInv (n level : Nat) (st : RefineSt n) : Prop where
  ok : Hex.GraphIso.Nauty.StOk n level st
  ptnSmall : ∀ i < n, st.ptn[i]! < 2147483648
  ncSmall : st.numcells < 2 * n
  hint : st.hint < n
  maxpos : st.maxpos < n
  code : st.longcode < 2 ^ 31

/-- Everything common to the program points of the main loop, for the state `st` with the
`active` word `w` and the slots `b`. -/
structure At {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) : Prop where
  base : Base E s
  slots : Slots E b
  scal : Scal b st
  act : SetRep (fun _ => w) 1 st.active
  mem : MemAt E b (Body E st w) s

/-- `level` in `r15d` (the main loop keeps it there). -/
def LevelR15 {n : Nat} (E : Env n) (s : MachineData) : Prop :=
  s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level

/-! ## Program points of the main loop

The chunk indices are `chunk049`'s (`refine1Prog`'s); `A049 k` is index `k`'s address in the
dense image. -/

/-- Index `k` of `chunk049` in the dense image. -/
noncomputable abbrev A049 (k : Nat) : Int64 := (letI := chunk049_WF; chunk049.toExecutable.addrOf k)

/-- `L4088bf` (index 47), the loop test after `*numcells < n`: `rax = bit[hint]`. -/
def Head {n : Nat} (E : Env n) (st : RefineSt n) (s : MachineData) : Prop :=
  ∃ w b, At E st w b s ∧ LevelR15 E s ∧ StInv n E.level st ∧ st.numcells < n ∧
    s.regs.rax.toBitVec = bitAt st.hint

/-- `L408d99` (index 366), after a splitting pass. -/
def AfterPass {n : Nat} (E : Env n) (st : RefineSt n) (s : MachineData) : Prop :=
  ∃ w b, At E st w b s ∧ LevelR15 E s

/-- `L408df7` (index 389), the trivial pass for the splitter `split1` (`st` after `split1` left
`active` and the code took `split1 + split2`): `r8 = 4 * split1`. -/
def TrivEntry {n : Nat} (E : Env n) (st : RefineSt n) (split1 : Nat) (s : MachineData) : Prop :=
  ∃ w b, At E st w b s ∧ LevelR15 E s ∧ StInv n E.level st ∧ st.numcells < n ∧ split1 < n ∧
    Hex.GraphIso.Nauty.cellEnd st.ptn E.level split1 = split1 ∧
    s.regs.r8.toBitVec = BitVec.ofNat 64 (4 * split1)

/-- `0x408948` (index 81), the nontrivial pass for the splitter cell `[split1, split2]`:
`rcx = split1`, `edi = split1`, `eax = split2`, `esi = split2 - 1`, `workset0` (slot `ws0`) 0. -/
def NtEntry {n : Nat} (E : Env n) (st : RefineSt n) (split1 split2 : Nat) (s : MachineData) :
    Prop :=
  ∃ w b, At E st w b s ∧ LevelR15 E s ∧ StInv n E.level st ∧ st.numcells < n ∧
    split1 < split2 ∧ split2 < n ∧
    Hex.GraphIso.Nauty.cellEnd st.ptn E.level split1 = split2 ∧ b .ws0 = 0 ∧
    s.regs.rcx.toBitVec = BitVec.ofNat 64 split1 ∧
    s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 split1 ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 split2 ∧
    s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (split2 - 1)

/-- `L409014` (index 538), the loop's exit: `rax = *numcells` (sign-extended). -/
def ExitPt {n : Nat} (E : Env n) (st : RefineSt n) (s : MachineData) : Prop :=
  ∃ w b, At E st w b s ∧ StInv n E.level st ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells

/-! ## The passes' contracts

The trivial pass (`Refine1/Trivial.lean`) and the nontrivial pass end at `L408d99` with
HexGraphIso's pass. -/

/-- The trivial pass from `TrivEntry` is `refineTrivial`. -/
def TrivPassSpec : Prop :=
  ∀ {n : Nat} (E : Env n) (st : RefineSt n) (split1 : Nat) (s : MachineData), E.Ok →
    TrivEntry E st split1 s →
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = A049 366 ∧
        AfterPass E (Hex.GraphIso.Nauty.refineTrivial E.ctx E.level split1 st) st'.data)
      ⟨s, A049 389⟩

/-! ## One cell of the nontrivial pass

The nontrivial pass's cell loop (`L4089c0`) keeps `level` in the slot `level`, `workperm` in
`wperm`, the splitter's word in `ws0`, `bucket` in `r14`. A nonsingleton cell `[cell1, cell2]`
is processed from `NtCellIn` (index 134, `0x408a1a`) to `NtCellOut` (`L408d7e`, index 360),
through `NtCounted` (`L408b6c`, index 220: the counts in `count`, the multiplicities in
`bucket`). -/

namespace Env
variable {n : Nat} (E : Env n)
/-- `bucket`'s block. -/
abbrev bkp : BitVec 64 := BitVec.ofInt 64 (E.nb .bucket)
/-- `bucket`'s capacity. -/
abbrev bkN : Nat := (E.nb .bucketSz).toNat
/-- `workperm`'s block. -/
abbrev wpp : BitVec 64 := BitVec.ofInt 64 (E.nb .workperm)
/-- `workperm`'s capacity. -/
abbrev wpN : Nat := (E.nb .workpermSz).toNat
end Env

/-- The constant slots and registers of the nontrivial pass's cell loop: the splitter's set
`ws` in `ws0`. -/
structure NtFixed {n : Nat} (E : Env n) (ws : VSet n) (b : FrameF → Int) (s : MachineData) :
    Prop where
  level : BitVec.ofInt 32 (b .level) = BitVec.ofNat 32 E.level
  wperm : BitVec.ofInt 64 (b .wperm) = E.wpp
  ws0 : SetRep (fun _ => BitVec.ofInt 64 (b .ws0)) 1 ws
  r14 : s.regs.r14.toBitVec = E.bkp

/-- The facts about `st` a cell needs. -/
structure CellOk {n : Nat} (E : Env n) (st : RefineSt n) (cell1 cell2 : Nat) : Prop where
  inv : StInv n E.level st
  nc : st.numcells < 2 * n
  c12 : cell1 < cell2
  c2n : cell2 < n
  cellEnd : Hex.GraphIso.Nauty.cellEnd st.ptn E.level cell1 = cell2

/-- Index 134 (`0x408a1a`): the cell `[cell1, cell2]` (`cell2 = cellEnd`), with `r13d = cell2`,
`ebx = ecx = cell2 - 1`, `edi = cell1`, the slots `cell1`, `cell1x`, `cell1y` holding `cell1`,
`off4` `4 * cell1`, `cell2` `cell2 - 1`. -/
def NtCellIn {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat)
    (s : MachineData) : Prop :=
  ∃ w b, At E st w b s ∧ NtFixed E ws b s ∧ CellOk E st cell1 cell2 ∧
    BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 cell1 ∧
    BitVec.ofInt 64 (b .cell1x) = BitVec.ofNat 64 cell1 ∧
    BitVec.ofInt 64 (b .cell1y) = BitVec.ofNat 64 cell1 ∧
    BitVec.ofInt 64 (b .off4) = BitVec.ofNat 64 (4 * cell1) ∧
    BitVec.ofInt 32 (b .cell2) = BitVec.ofNat 32 (cell2 - 1) ∧
    s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 ∧
    s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (cell2 - 1) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (cell2 - 1) ∧
    s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 cell1

/-- The scratch memory while a cell is counted: `count` holding `cnt`, `bucket` holding `bk`
(all `bkN` cells), `workperm` owned. -/
def CntScratch {n : Nat} (E : Env n) (cnt bk : Nat → Int) : Mem 64 → Prop :=
  CellsAt 4 E.pcnt cnt n ⋆ (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆
    (DynBlock 4 (E.nb .workpermSz) (E.nb .workperm) ⋆
      (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))

/-- The counts of the cell's members into the splitter set `ws`. -/
abbrev cellCounts {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat) :
    List Nat :=
  Hex.GraphIso.Nauty.countsOf E.ctx st.lab ws cell1 cell2

/-- `L408b6c` (index 220), the cell counted: `count[cell1 + o]` is the `o`-th count, `bucket[v]`
the multiplicity of `v` for `v` between the least count `bmin` (`ecx`) and the greatest `bmax`
(`ebp`); `r13d = cell2`; the slots `labc` (`&lab[cell1]`), `off4p` (`4 * cell1 + 4`), `diff`
(`cell2 - 1 - cell1`) and `sv13` (`cell2`) set. -/
def NtCounted {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat)
    (s : MachineData) : Prop :=
  ∃ w b cnt bk, Base E s ∧ Slots E b ∧ Scal b st ∧ SetRep (fun _ => w) 1 st.active ∧
    MemAt E b (BodyS E st w (CntScratch E cnt bk)) s ∧
    NtFixed E ws b s ∧ CellOk E st cell1 cell2 ∧
    BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 cell1 ∧
    BitVec.ofInt 64 (b .cell1x) = BitVec.ofNat 64 cell1 ∧
    BitVec.ofInt 64 (b .cell1y) = BitVec.ofNat 64 cell1 ∧
    BitVec.ofInt 64 (b .off4) = BitVec.ofNat 64 (4 * cell1) ∧
    BitVec.ofInt 32 (b .cell2) = BitVec.ofNat 32 (cell2 - 1) ∧
    BitVec.ofInt 64 (b .labc) = cellAddr 4 E.pl cell1 ∧
    BitVec.ofInt 64 (b .off4p) = BitVec.ofNat 64 (4 * cell1 + 4) ∧
    BitVec.ofInt 32 (b .diff) = BitVec.ofNat 32 (cell2 - 1 - cell1) ∧
    BitVec.ofInt 32 (b .sv13) = BitVec.ofNat 32 cell2 ∧
    s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 ∧
    (let cs := cellCounts E ws st cell1 cell2
     let bmin := cs.foldl Nat.min (cs.headD 0)
     let bmax := cs.foldl Nat.max (cs.headD 0)
     (∀ o ≤ cell2 - cell1, cnt (cell1 + o) = cs[o]!) ∧
     (∀ v, bmin ≤ v → v ≤ bmax → bk v = Hex.GraphIso.Nauty.multOf cs v) ∧
     s.regs.rcx.toBitVec = BitVec.ofNat 64 bmin ∧
     s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 bmax)

/-- `L408d7e` (index 360), after the cell: the slot `cell1` holds `cell2`. -/
def NtCellOut {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell2 : Nat)
    (s : MachineData) : Prop :=
  ∃ w b, At E st w b s ∧ NtFixed E ws b s ∧ BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 cell2

/-- Counting a cell. -/
def NtCountSpec : Prop :=
  ∀ {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat) (s : MachineData),
    E.Ok → NtCellIn E ws st cell1 cell2 s →
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = A049 220 ∧ NtCounted E ws st cell1 cell2 st'.data)
      ⟨s, A049 134⟩

/-- The rest of a cell: the window scan, the placement, the copy back and the active-set fix,
or the code of a cell that does not split. -/
def NtPlaceSpec : Prop :=
  ∀ {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat) (s : MachineData),
    E.Ok → NtCounted E ws st cell1 cell2 s →
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = A049 360 ∧
        NtCellOut E ws (Hex.GraphIso.Nauty.nontrivialCell E.ctx E.level ws cell1 cell2 st) cell2
          st'.data)
      ⟨s, A049 220⟩

/-! ## From `refine1Prog` to the dense image -/

/-- A block proof on `refine1Prog`, for any layout, holds in the dense image, with the
addresses of `chunk049`. -/
theorem lift049 {P : (Nat → Int64) → MachineState → Prop} {s : MachineData} {k : Nat}
    (h : ∀ [WellFormedLayout refine1Prog], Eventually (step1 refine1Prog.toExecutable)
      (P fun j => refine1Prog.toExecutable.addrOf j) ⟨s, refine1Prog.toExecutable.addrOf k⟩) :
    Eventually (step1 denseProg.toExecutable) (P A049) ⟨s, A049 k⟩ := by
  have key : ∀ (q : Program), q = refine1Prog → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (P fun j => q.toExecutable.addrOf j)
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  exact chunk049_eventually (@key chunk049 chunk049_eq chunk049_WF)

theorem A049_dense (k : Nat) (hk : k ≤ 588) : A049 k = denseProg.toExecutable.addrOf (8316 + k) :=
  chunk049_addrOf k hk

/-! ## The prologue

From the entry (index 0): the two `DYNALLOC1`s (`workperm` of `n` ints, `bucket` of `n + 2`;
`free` then `nauty_zalloc` when the cached block is too small; `alloc_error` is unreachable since
`nauty_zalloc` returns a nonzero pointer), then the initial state: `Head` at index 47, or `ExitPt`
at index 538 when `*numcells ≥ n` (through `L4090ae`). -/

/-- `RefineContract`'s precondition. -/
def Pre1 (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop :=
  SysV.Call d (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
      (RefineMem ctx g gw M pl pp pnc pcnt pact (initSt lab ptn active numcells) dnSz dn ⋆
        Owned 4 pcode ⋆ Heap ⋆ R)) ra t ∧
    t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
    t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pcnt ∧
    t.rom = denseImage.romMem ∧ Absent 0x40dba0#64 512 t.dmem ∧
    RefinePre n M level lab ptn numcells

/-- The environment the prologue sets up for the contract's arguments. -/
structure EnvFor {n : Nat} (E : Env n) (d : Nat) (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop where
  ctx : E.ctx = ctx
  gw : E.gw = gw
  g : E.g = g
  pl : E.pl = pl
  pp : E.pp = pp
  pnc : E.pnc = pnc
  pcnt : E.pcnt = pcnt
  pact : E.pact = pact
  pcode : E.pcode = pcode
  level : E.level = level
  t : E.t = t
  ra : E.ra = ra
  rest : E.Rest = (Reserve (d - 216) E.a ⋆ (Heap ⋆ (Junk ⋆ R)))
  dnSz : E.nb .dnworkSz = dnSz
  dn : E.nb .dnwork = dn

/-- The prologue: from the entry to the first loop test (or straight to the exit). -/
def PrologueSpec : Prop :=
  ∀ (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (os : OS) (t : MachineData) (P : Proc → Prop), 248 ≤ d →
    Pre1 d ctx g gw 1 pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra t →
    (∀ (E : Env n) (s : MachineData) (pc : Int64),
      EnvFor E d ctx g gw pl pp level pnc pcnt pact pcode dnSz dn R ra t → E.Ok →
      ((pc = A049 47 ∧ Head E (initSt lab ptn active numcells) s) ∨
        (pc = A049 538 ∧ n ≤ numcells ∧ ExitPt E (initSt lab ptn active numcells) s)) →
      Eventually (Proc.step denseImage) P ⟨⟨s, pc⟩, os, none⟩) →
    Eventually (Proc.step denseImage) P ⟨⟨t, A049 0⟩, os, none⟩

end Track4.Fn.Refine1

namespace Track4.Fn.Refine1
open Hex.GraphIso.Nauty (RefineSt)

/-- One iteration of the main loop keeps `StInv` (pure). -/
def StepInvSpec : Prop :=
  ∀ {n level : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (st : RefineSt n) (split1 : Nat),
    level < 2147483648 → StInv n level st → st.numcells < n → split1 < n →
    StInv n level (Hex.GraphIso.Nauty.refineStep ctx level split1 st)

end Track4.Fn.Refine1
