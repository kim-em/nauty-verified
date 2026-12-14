import Track4.Sp.Fn.RefineSg.Addr
import Track4.Lib.SparseDispatch
import NautyVerified.Proofs.Sparse.Refine.Model

/-!
# `refine_sg`: the interfaces between its segments

See `PLAN.md` (same directory) for the segment map. `refine_sg` (chunk 60, `0x40aa40`,
1555 directives `refineSgProg`) is proved in segments between the program points below; every
segment is a `Prop` here (`Seg*`), proved in its own file, and the assembly (`Main.lean`) takes
them as hypotheses as the dense `Fn/Refine/Main.lean` (`mn_contract`) does.

* `RP`: the run's fixed parameters (entry `rsp` `r`, return address, argument pointers, the graph,
  nausparse.c's statics `b` after the prologue (so the six work arrays' addresses and
  capacities), and `Other`: the heap, `count`, the caller's frame).
* `BV`: the values that change: the frame's slots, `lab`, `ptn`, `*numcells`, `active`, the
  six work arrays over their whole capacities, the two stamps.
* `Body P V`: memory in the body (`rsp = r - 184`), `items` right-nested (`sepList`).
* `Rep P V t`: the values hold HexGraphIso's working state `t : Sparse.RefineSt n` on the fields
  `refine_sg` keeps in memory (`lab`, `ptn`, `numcells`, `active`; `cellstart` in `CELLSTART`;
  `queue` in `ACTIVE` and slot `0x24`); `HITS` and the marks are only bounded.
* the passes run on `withScrX t w3` (Clight `withScr`): `t` with the scratch the C finds
  (marks, vmarks, stamp zero; `hits` = `HITS`); `Same`/`loop_same`
  (`NautyVerified.Proofs.Sparse.Refine.Model`) carry the model through.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash cleanup)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

/-- The address of directive `k` of `refine_sg` (of the literal `refineSgProg`, at its own
addresses `sgA`; the same in the sparse program, which runs it through `sg_shadow`). -/
abbrev sA (k : Nat) : Int64 := sgA k

/-! ## The frame (`rsp = r - 184` in the body; offsets from there) -/

/-- `refine_sg`'s frame slots. `s08`, `s10`, `s28`, `s38`, `s40`, `s48` are 8-byte slots the code
also stores and loads as 4 bytes (see `PLAN.md`, frame lemmas). `s20` is never used. -/
inductive RSF where
  | s00 | s08 | s10 | s18 | s20 | s24 | s28 | s30 | s38 | s40 | s48 | s50 | s58 | s60 | s68
  | s70 | s74 | s78 | s80 | rbx | rbp | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

namespace RSF

def off : RSF → Nat
  | .s00 => 0x00 | .s08 => 0x08 | .s10 => 0x10 | .s18 => 0x18 | .s20 => 0x20 | .s24 => 0x24
  | .s28 => 0x28 | .s30 => 0x30 | .s38 => 0x38 | .s40 => 0x40 | .s48 => 0x48 | .s50 => 0x50
  | .s58 => 0x58 | .s60 => 0x60 | .s68 => 0x68 | .s70 => 0x70 | .s74 => 0x74 | .s78 => 0x78
  | .s80 => 0x80 | .rbx => 0x88 | .rbp => 0x90 | .r12 => 0x98 | .r13 => 0xa0 | .r14 => 0xa8
  | .r15 => 0xb0

def width : RSF → Nat
  | .s20 | .s24 | .s70 | .s74 => 4
  | _ => 8

def all : List RSF :=
  [.s00, .s08, .s10, .s18, .s20, .s24, .s28, .s30, .s38, .s40, .s48, .s50, .s58, .s60, .s68,
    .s70, .s74, .s78, .s80, .rbx, .rbp, .r12, .r13, .r14, .r15]

theorem mem_all (f : RSF) : f ∈ all := by cases f <;> decide
theorem nodup_all : all.Nodup := by decide

end RSF

/-- The frame: `0xb8` bytes from `r - 184` (pushes `48` + `sub 0x88`). -/
def frameS (r : BitVec 64) : Region RSF where
  all := RSF.all
  width := RSF.width
  addr f := r - 184#64 + BitVec.ofNat 64 f.off
  nodup := RSF.nodup_all
  complete := RSF.mem_all

/-! ## Parameters and values -/

/-- The fixed parameters of a run in the body (after the prologue). -/
structure RP where
  n : Nat
  M : Nat
  level : Nat
  r : BitVec 64
  ra : Int64
  G : Hex.SparseGraph n
  sg : BitVec 64
  L : SgLoc
  pl : BitVec 64
  pp : BitVec 64
  pnc : BitVec 64
  pcnt : BitVec 64
  pact : BitVec 64
  pcode : BitVec 64
  /-- nausparse.c's statics once the prologue's `DYNALLOC1`s and `PREPAREMARKS`s are done. -/
  b : NausparseF → Int
  /-- The heap, `count`, everything the caller passed in `R`. -/
  Other : Mem 64 → Prop

namespace RP
variable (P : RP)
/-- The graph as HexGraphIso's view. -/
abbrev g : Graph P.n := Graph.ofGraph P.G
abbrev p1 : BitVec 64 := BitVec.ofInt 64 (P.b .work1)   -- CELLSTART
abbrev p2 : BitVec 64 := BitVec.ofInt 64 (P.b .work2)   -- ACTIVE (the queue)
abbrev p3 : BitVec 64 := BitVec.ofInt 64 (P.b .work3)   -- HITS
abbrev p4 : BitVec 64 := BitVec.ofInt 64 (P.b .work4)   -- HITCELL
abbrev pm1 : BitVec 64 := BitVec.ofInt 64 (P.b .vmark1)
abbrev pm2 : BitVec 64 := BitVec.ofInt 64 (P.b .vmark2)
abbrev c1 : Nat := (P.b .work1Sz).toNat
abbrev c2 : Nat := (P.b .work2Sz).toNat
abbrev c3 : Nat := (P.b .work3Sz).toNat
abbrev c4 : Nat := (P.b .work4Sz).toNat
abbrev mc1 : Nat := (P.b .vmark1Sz).toNat
abbrev mc2 : Nat := (P.b .vmark2Sz).toNat
end RP

/-- The values that change in the body. The work arrays are described over their whole
capacity (the marks' `memset` clears all of it; `HITS` must stay bounded on all of it). -/
structure BV where
  fr : RSF → Int
  lab : Nat → Int
  ptn : Nat → Int
  nc : Int
  aw : Nat → BitVec 64
  w1 : Nat → Int
  w2 : Nat → Int
  w3 : Nat → Int
  w4 : Nat → Int
  mk1 : Nat → Int
  mk2 : Nat → Int
  st1 : Int
  st2 : Int

/-- The body's memory components, in order (indices in the comments). Item 0 is the callees'
stack: `refineSgD - 184 = 728` bytes below the frame. -/
def items (P : RP) (V : BV) : List (Mem 64 → Prop) :=
  [Owned 728 (P.r - 912#64),                    -- 0: the callees' stack
   (frameS P.r).At V.fr,                         -- 1: the frame
   RetCell P.ra P.r,                             -- 2: the return address
   Owned 4 P.pcode,                              -- 3: `*code`
   CellsAt 4 P.pl V.lab P.n,                     -- 4: `lab`
   CellsAt 4 P.pp V.ptn P.n,                     -- 5: `ptn`
   cell 4 P.pnc V.nc,                            -- 6: `*numcells`
   CellsAt 8 P.pact (words V.aw) P.M,            -- 7: `active`
   CellsAt 4 P.p1 V.w1 P.c1,                     -- 8: `work1` = CELLSTART
   CellsAt 4 P.p2 V.w2 P.c2,                     -- 9: `work2` = ACTIVE
   CellsAt 4 P.p3 V.w3 P.c3,                     -- 10: `work3` = HITS
   CellsAt 4 P.p4 V.w4 P.c4,                     -- 11: `work4` = HITCELL
   CellsAt 2 P.pm1 V.mk1 P.mc1,                  -- 12: `vmark1`
   CellsAt 2 P.pm2 V.mk2 P.mc2,                  -- 13: `vmark2`
   cell 2 vmark1ValA V.st1,                      -- 14: `vmark1_val`
   cell 2 vmark2ValA V.st2,                      -- 15: `vmark2_val`
   nausparseR.At P.b,                            -- 16: nausparse.c's statics (fixed)
   SgAt P.sg P.L P.G,                            -- 17: the graph (read only)
   StackArgs P.r P.pact P.pcode P.M P.n,         -- 18: the stack arguments
   P.Other]                                      -- 19: everything else

/-- `refine_sg`'s memory in its body. -/
def Body (P : RP) (V : BV) : Mem 64 → Prop := sepList (items P V)

/-! ## Fixed facts, machine, frame -/

/-- The run's fixed facts. -/
structure Fixed (t : MachineData) (P : RP) : Prop where
  r : P.r = t.regs.rsp.toBitVec
  nm : NM P.n P.M
  levlt : P.level < 2147483648
  al : EntryAligned t
  /-- every work array has room for `n` entries and does not wrap -/
  c1 : P.n ≤ P.c1
  c2 : P.n ≤ P.c2
  c3 : P.n ≤ P.c3
  c4 : P.n ≤ P.c4
  mc1 : P.n ≤ P.mc1
  mc2 : P.n ≤ P.mc2
  b1 : 0 ≤ P.b .work1 ∧ P.b .work1 + 4 * P.c1 ≤ 2 ^ 47
  b2 : 0 ≤ P.b .work2 ∧ P.b .work2 + 4 * P.c2 ≤ 2 ^ 47
  b3 : 0 ≤ P.b .work3 ∧ P.b .work3 + 4 * P.c3 ≤ 2 ^ 47
  b4 : 0 ≤ P.b .work4 ∧ P.b .work4 + 4 * P.c4 ≤ 2 ^ 47
  bm1 : 0 ≤ P.b .vmark1 ∧ P.b .vmark1 + 2 * P.mc1 ≤ 2 ^ 47
  bm2 : 0 ≤ P.b .vmark2 ∧ P.b .vmark2 + 2 * P.mc2 ≤ 2 ^ 47
  /-- the sizes the code compares unsigned are small (`snwork`'s pair is the caller's) -/
  szs : ∀ f, f ≠ .snworkSz → f ≠ .snwork → P.b f < 2 ^ 62 ∧ 0 ≤ P.b f
  /-- `work4` (`HITCELL`, passed to `sortints`) is at least 16 (`DynBlock16`) -/
  b4lo : 16 ≤ P.b .work4
  /-- `lab` (passed to `sortindirect`) is above 4 and does not wrap (`RefineSgC`'s pre) -/
  labB : 4 ≤ P.pl.toNat ∧ P.pl.toNat + 4 * P.n ≤ 2 ^ 47

/-- The machine in the body: `rsp` at the frame, `df` clear, `bit[]` in read-only memory. -/
structure Mach (t : MachineData) (P : RP) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 184#64
  df : s.df = false
  rom : RomInv sparseImage.romMem sparseBit 512 s

/-- The frame slots that hold the saved registers. -/
structure Saved (t : MachineData) (fr : RSF → Int) : Prop where
  rbx : fr .rbx = t.regs.rbx.toBitVec.toInt
  rbp : fr .rbp = t.regs.rbp.toBitVec.toInt
  r12 : fr .r12 = t.regs.r12.toBitVec.toInt
  r13 : fr .r13 = t.regs.r13.toBitVec.toInt
  r14 : fr .r14 = t.regs.r14.toBitVec.toInt
  r15 : fr .r15 = t.regs.r15.toBitVec.toInt

/-- The slots constant after the prologue: `g->v` (`0x50`), `g->d` (`0x58`), `numcells`
(`0x60`), `g->e` (`0x68`). -/
structure FrOk (t : MachineData) (P : RP) (fr : RSF → Int) : Prop where
  saved : Saved t fr
  v : BitVec.ofInt 64 (fr .s50) = P.L.v
  d : BitVec.ofInt 64 (fr .s58) = P.L.d
  nc : BitVec.ofInt 64 (fr .s60) = P.pnc
  e : BitVec.ofInt 64 (fr .s68) = P.L.e

/-- Everything at a program point but the registers and the model. -/
structure At (t : MachineData) (P : RP) (V : BV) (s : MachineData) : Prop where
  mach : Mach t P s
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ Body P V

/-! ## The model state -/

/-- `t` with the scratch the C finds (Clight `withScr`): marks, vmarks and stamp zero, `hits`
the contents of `HITS`. Only the fields of `Same` and `cellstart` matter between passes. -/
def withScrX {n : Nat} (t : RefineSt n) (w3 : Nat → Int) : RefineSt n :=
  { t with
    marks := Array.replicate n 0
    vmarks := Array.replicate n 0
    stamp := 0
    hits := (Array.range n).map fun v => (w3 v).toNat }

/-- The marks and stamps the C keeps between passes (`MarksAt`'s invariant). -/
structure MarksOk (P : RP) (V : BV) : Prop where
  st1 : 1 ≤ V.st1 ∧ V.st1 ≤ 32000
  st2 : 1 ≤ V.st2 ∧ V.st2 ≤ 32000
  mk1 : ∀ i < P.mc1, 0 ≤ V.mk1 i ∧ V.mk1 i ≤ V.st1
  mk2 : ∀ i < P.mc2, 0 ≤ V.mk2 i ∧ V.mk2 i ≤ V.st2
  hits : ∀ i < P.c3, 0 ≤ V.w3 i ∧ V.w3 i < 2 ^ 31

/-- The values hold `t` on the fields `refine_sg` keeps, `CELLSTART` holds `t.cellstart`,
`ACTIVE` the queue, slot `0x24` its length. -/
structure Rep (P : RP) (V : BV) (t : RefineSt P.n) : Prop where
  lab : ∀ i < P.n, V.lab i = (t.lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (t.ptn[i]! : Int)
  nc : V.nc = (t.numcells : Int)
  act : NautyVerified.Spec.SetRep V.aw P.M t.active
  starts : ∀ v < P.n, V.w1 v = (t.cellstart[v]! : Int)
  queue : ∀ i < t.queue.size, V.w2 i = (t.queue[i]! : Int)
  nactive : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 t.queue.size
  marks : MarksOk P V
  /-- The `ptn` values fit in a signed 32-bit int (Clight `Rep.ptnSmall`): the scans compare
  them with `level` as signed numbers. -/
  ptnSmall : ∀ i < P.n, t.ptn[i]! < 2147483648

/-- The part of `Rep` the epilogue's caller needs (no `CELLSTART` index, no queue): used on
`SegStart`'s empty-queue exit, where the code skips the cell-start loop, so `work1` holds
whatever the prologue left. -/
structure RepE (P : RP) (V : BV) (t : RefineSt P.n) : Prop where
  lab : ∀ i < P.n, V.lab i = (t.lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (t.ptn[i]! : Int)
  nc : V.nc = (t.numcells : Int)
  act : NautyVerified.Spec.SetRep V.aw P.M t.active
  marks : MarksOk P V

theorem Rep.toE {P : RP} {V : BV} {t : RefineSt P.n} (h : Rep P V t) : RepE P V t :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.marks⟩

/-- The facts about `t` the machine code needs: the working-state invariant, the cell budget
(Clight `Budget`), the code in `MASH` range. -/
structure StI (P : RP) (t : RefineSt P.n) : Prop where
  valid : t.Valid P.level
  budget : t.numcells + P.n ≤ 2 * P.n + Hex.GraphIso.Nauty.bcount t.ptn P.level P.n
  code : t.longcode < 2 ^ 31
  qle : t.queue.size ≤ P.n

/-! ## Program points -/

/-- The callee-saved registers in the main loop: `r15 = lab`, `r12 = ptn`, `r11d = level`. -/
structure LoopRegs (P : RP) (s : MachineData) : Prop where
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  level : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level

/-- **Loop head `L40af60` (directive 335)**: the queue is not empty, `eax = *numcells`,
slot `0x8` = longcode. -/
structure Head (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) : Prop
    where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  ne : 0 < st.queue.size
  regs : LoopRegs P s
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.numcells

/-- **After a pass, `L40b4fa` (directive 683)**: `rax` = slot `0x8` = longcode. No `StI`: the
assembly re-establishes it from HexGraphIso (`RefineSt.Valid.selected`, Clight `Budget.step`). -/
structure PassEnd (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) :
    Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.longcode

/-- **The bottom test's entry `L40b505` (directive 686)**: slot `0x8` = longcode, slot `0x28` =
longcode xor `0x6b1d`. Reached from `PassEnd` (683-685) and directly by the trivial pass when
the splitter has no neighbours (791). -/
structure BotIn (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) :
    Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode
  code' : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)

/-- **Finish entry `L40b518` (directive 692)**: `eax = *numcells`, slot `0x28` = longcode xor
`0x6b1d` (the first half of `MASH(longcode, *numcells)`). -/
structure FinEntry (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) :
    Prop where
  at_ : At t P V s
  rep : Rep P V st
  lcLt : st.longcode < 2 ^ 31
  ncLe : st.numcells ≤ 2 * P.n
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.numcells

/-- **The epilogue's entry `L40b54b` (directive 705)**: `ecx` = the code to store. -/
structure EpiIn (t : MachineData) (P : RP) (V : BV) (code : Nat) (s : MachineData) : Prop where
  at_ : At t P V s
  ecx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 code

/-- The state after the splitter choice (Clight `selected` before the pass): the queue entry
`pos` removed, `split` erased from `active`, `MASH(longcode, split)`. -/
def preSplit {n : Nat} (pos : Nat) (s : RefineSt n) : RefineSt n :=
  let split := s.queue[pos]!
  ({ s with queue := (s.queue.set! pos s.queue[s.queue.size - 1]!).pop,
            active := s.active.erase split }).hash split

/-- **A pass's entry** (`TrivEntry`: `L40b63c`, directive 770; `NtEntry`: directive 443): the
splitter `split` at `rbp = 4 split`; `st` is the state after `preSplit`; slot `0x28` = its
longcode; `rax = vmark1_val` zero-extended (and, nontrivial, `r9w = vmark1_val + 1`). -/
structure PassIn (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  regs : LoopRegs P s
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  eax : s.regs.rax.toBitVec = BitVec.ofInt 64 V.st1
  /-- Slot `0x40` = the `ACTIVE` (`work2`) pointer (the pass appends to `ACTIVE` through it). -/
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  /-- The code is a `MASH` result (`st = preSplit … = (…).hash split`): the trivial pass's
  no-neighbour exit (791) stores `longcode xor 0x6b1d` unmasked as `mash longcode 0`. -/
  code15 : st.longcode < 32768
  /-- `split` is a cell start (it was in the queue, `CellQueue.starts`). -/
  start : split = 0 ∨ st.ptn[split - 1]! ≤ P.level

/-- The epilogue's result: `*code` written, the frame and the callees' stack given back. -/
def Done (t : MachineData) (P : RP) (V : BV) (code : Nat) (st : MachineState) : Prop :=
  st.pc = P.ra ∧
    SysV.Ret refineSgD (cell 4 P.pcode code ⋆ sepList ((items P V).drop 4)) P.ra t st.data ∧
    RomInv sparseImage.romMem sparseBit 512 st.data

/-! ## The entry and the prologue -/

/-- `RefineSgC`'s precondition (verbatim). -/
def RPre {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (M : Nat)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) : Prop :=
  SysV.Call refineSgD (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
      (RefineMemS G sg L M pl pp pnc pcnt pact lab ptn active numcells snSz sn ⋆
        Owned 4 pcode ⋆ HeapS ⋆ R)) ra t ∧
    t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
    t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pcnt ∧
    RomInv sparseImage.romMem sparseBit 512 t ∧
    RefinePre n M level lab ptn numcells ∧ SRefinePre n level lab ptn active numcells ∧
    4 ≤ pl.toNat ∧ pl.toNat + 4 * n ≤ 2 ^ 47

/-- The run parameters of a call (`b`: the statics after the prologue). `Other` is the heap,
`count` and the caller's `R`. -/
def mkP {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (M : Nat)
    (pl pp : BitVec 64) (level : Nat) (pnc pcnt pact pcode : BitVec 64) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) (b : NausparseF → Int) : RP :=
  { n, M, level, r := t.regs.rsp.toBitVec, ra, G, sg, L, pl, pp, pnc, pcnt, pact, pcode, b,
    Other := HeapS ⋆ (Owned (4 * n) pcnt ⋆ R) }

/-- The registers at `L40ac42` (directive 116, after the prologue): `r12 = g`, `r11 = lab`,
`r14 = ptn`, `r15d = level`, `rbp = n`, `ebx = m`. -/
structure ProRegs (P : RP) (s : MachineData) : Prop where
  g : s.regs.r12.toBitVec = P.sg
  lab : s.regs.r11.toBitVec = P.pl
  ptn : s.regs.r14.toBitVec = P.pp
  level : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  n : s.regs.rbp.toBitVec = BitVec.ofNat 64 P.n
  M : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M

/-- **After the prologue** (`L40ac42`): the arrays hold the inputs, the marks are bounded. -/
structure ProOut (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  regs : ProRegs P s
  lab : ∀ i < P.n, V.lab i = (lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (ptn[i]! : Int)
  nc : V.nc = (numcells : Int)
  act : NautyVerified.Spec.SetRep V.aw P.M active
  marks : MarksOk P V

/-- **The prologue** (directives 0-115 and the out-of-line `free` blocks 311-316, 1239-1266):
`DYNALLOC1` of work1..work4 (`free`, `nauty_zalloc`; `alloc_error` at 1367/1543 unreached:
`nauty_zalloc`'s post gives `p ≠ 0`) and `PREPAREMARKS1/2` inlined (a reallocated mark array
gets stamp `32000`). `snwork`'s pair is untouched. In the process (the callees are
`ProcSpec`s; `nauty_zalloc` reaches `mmap`), continuation form as dense `Fn/Refine/State.lean`. -/
def SegPrologue : Prop :=
  ∀ {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (M : Nat) (pl pp : BitVec 64)
    (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64) (os : OS)
    (t : MachineData) (Q : Proc → Prop),
    RPre G sg L M pl pp level pnc pcnt pact pcode lab ptn active numcells snSz sn R ra t →
    (∀ (b : NausparseF → Int) (V : BV) (s : MachineData),
      b .snworkSz = snSz → b .snwork = sn →
      Fixed t (mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b) →
      ProOut t (mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b) lab ptn active
        numcells V s →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 116⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨t, sA 0⟩, os, none⟩

/-! ## Model states of the start -/

/-- HexGraphIso's state after the active scan and `CELLSTART` (fresh scratch). -/
def startIdx {n : Nat} (level : Nat) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) :
    RefineSt n :=
  Hex.GraphIso.Nauty.Sparse.Refinement.indexed level
    (Hex.GraphIso.Nauty.Sparse.Refinement.start lab ptn active numcells (.fresh n))

/-- The distance split's guard (`level <= 2 && nactive == 1 && ptn[ACTIVE[0]] <= level &&
*numcells <= n/8`), as in `NautyVerified.Proofs.Sparse.Refine.entry`. -/
def distGuard {n : Nat} (level : Nat) (s : RefineSt n) (ptn : Array Nat) (numcells : Nat) :
    Bool :=
  level <= 2 && s.queue.size == 1 && ptn[s.queue[0]!]! <= level && numcells <= n / 8

/-- **The distance split's entry** (directive 196, after its guard): `rsi = ACTIVE[0]`
sign-extended (= `edx` = `eax`), `r11 = lab`, `r14 = ptn`, `r15d = level`, `r12 = active`'s
caller value saved; see PLAN.md for the exact registers. -/
structure DistIn (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) :
    Prop where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  split : s.regs.rsi.toBitVec = BitVec.ofNat 64 st.queue[0]!
  lab : s.regs.r11.toBitVec = P.pl
  ptn : s.regs.r14.toBitVec = P.pp
  level : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  q1 : st.queue.size = 1
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode
  /-- `rdx = ACTIVE[0]` (185; the `DELELEMENT` bit index at 197, 204) -/
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[0]!
  /-- `ebx = n` (188; `distvals`' 4th argument via 198) -/
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n
  /-- `r12 = g` (142; `distvals`' 1st argument via 202) -/
  g : s.regs.r12.toBitVec = P.sg
  /-- Slot `0x30` = the `ACTIVE` (`work2`) pointer (184; read at 1321, 1428, 1489) -/
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p2

/-! ## The segments -/

/-- **The start** (directives 116-195, 1210-1238): the active scan (`nextelement` loop,
116-142), the empty-queue exit (`L40bcef`, `CLEANUP(longcode)` and to the epilogue), the
`CELLSTART` loop (145-174), the distance guard (176-195). `hNext` is `nextelement`'s contract
(`Track4.Sp.Fn.sparse_nextelement_spec`). -/
def SegStart : Prop :=
  ∀ (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n) (numcells : Nat)
    (V : BV) (s : MachineData) (os : OS) (Q : Proc → Prop),
    Fixed t P → ProOut t P lab ptn active numcells V s →
    RefinePre P.n P.M P.level lab ptn numcells → SRefinePre P.n P.level lab ptn active numcells →
    let st := startIdx P.level lab ptn active numcells
    (∀ V' s', st.queue.size = 0 → EpiIn t P V' (cleanup numcells) s' → RepE P V' st →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 705⟩, os, none⟩) →
    (∀ V' s', distGuard P.level st ptn numcells = false → Head t P st V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 335⟩, os, none⟩) →
    (∀ V' s', distGuard P.level st ptn numcells = true → DistIn t P st V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 196⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 116⟩, os, none⟩

/-- **The distance split** (directives 196-334 and 1274-1542): `DELELEMENT(active, ACTIVE[0])`,
`distvals` into HITS, the cell scan (`Refinement.distance`, loop head `L40ade2` 226), then to
the loop head or (queue empty) the finish. `hDV`: distvals' contract; `hSI`: sortindirect's. -/
def SegDist (DistvalsSpec SortindirectSpec : Prop) : Prop :=
  DistvalsSpec → SortindirectSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) (os : OS)
    (Q : Proc → Prop),
    Fixed t P → DistIn t P st V s →
    let r := Hex.GraphIso.Nauty.Sparse.Refinement.distance P.level
      (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st)
    (∀ V' s', 0 < r.queue.size → Head t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 335⟩, os, none⟩) →
    (∀ V' s', r.queue.size = 0 → FinEntry t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 692⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 196⟩, os, none⟩

/-- **The splitter choice** (directives 335-443, 748-770; the `i < 10` scan unrolled): from the
head, either `*numcells ≥ n` (to the finish, `L40bd2d`) or `pos = position level st` chosen,
`split` removed and hashed, and the trivial (770) or nontrivial (443) pass entered. -/
def SegPick : Prop :=
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData),
    Fixed t P → Head t P st V s →
    Eventually (step1 sparseProg.toExecutable)
      (fun s' =>
        (s'.pc = sA 692 ∧ P.n ≤ st.numcells ∧ ∃ V', FinEntry t P st V' s'.data) ∨
        (st.numcells < P.n ∧
          ∃ V', PassIn t P (preSplit (Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st) st)
              st.queue[Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st]! V' s'.data ∧
            ((s'.pc = sA 770 ∧
                st.ptn[st.queue[Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st]!]! ≤
                  P.level) ∨
             (s'.pc = sA 443 ∧
                P.level <
                  st.ptn[st.queue[Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st]!]! ∧
               s'.data.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V'.st1 + 1)))))
      ⟨s, sA 335⟩

/-- **The trivial (singleton) pass** (directives 770-959 and the out-of-line blocks 1140-1146,
1165-1194): RESETMARKS1/2 (`memset` at overflow), the neighbour scan (`L40b6e0`), `sortints`,
the cell loop (`L40b760`); from `PassIn` to `PassEnd` with `splitSingleton` run on the scratch
the C finds. -/
def SegTrivial (SortintsSpec : Prop) : Prop :=
  SortintsSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData)
    (os : OS) (Q : Proc → Prop),
    Fixed t P → PassIn t P st split V s → st.ptn[split]! ≤ P.level →
    let r := Hex.GraphIso.Nauty.Sparse.splitSingleton P.g P.level split (withScrX st V.w3)
    (∀ V' s', PassEnd t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩) →
    (∀ V' s', BotIn t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 770⟩, os, none⟩

/-- **The nontrivial pass** (directives 443-680, 717-747 and 982-1153, 1195-1209): RESETMARKS1,
the count scan (`L40b198`), `sortints`, the cell loop (`L40b2a0`, `sortindirect`); from `PassIn`
to `PassEnd` with `splitNontrivial` on the scratch the C finds. -/
def SegNontrivial (SortintsSpec SortindirectSpec : Prop) : Prop :=
  SortintsSpec → SortindirectSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData)
    (os : OS) (Q : Proc → Prop),
    Fixed t P → PassIn t P st split V s → P.level < st.ptn[split]! →
    s.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V.st1 + 1) →
    let r := Hex.GraphIso.Nauty.Sparse.splitNontrivial P.g P.level split (withScrX st V.w3)
    (∀ V' s', PassEnd t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩) →
    (∀ V' s', BotIn t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 443⟩, os, none⟩

/-- **The loop's bottom test** (directives 683-691, from `PassEnd` at 683 or `BotIn` at 686):
back to the head when the queue is not empty, else to the finish. -/
def SegBottom : Prop :=
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) (k : Nat),
    Fixed t P → (k = 683 ∧ PassEnd t P st V s ∨ k = 686 ∧ BotIn t P st V s) → StI P st →
    Eventually (step1 sparseProg.toExecutable)
      (fun s' =>
        (s'.pc = sA 335 ∧ 0 < st.queue.size ∧ ∃ V', Head t P st V' s'.data) ∨
        (s'.pc = sA 692 ∧ st.queue.size = 0 ∧ ∃ V', FinEntry t P st V' s'.data))
      ⟨s, sA k⟩

/-- **`L40b518` to `ret`** (directives 692-715): `*code = CLEANUP(MASH(longcode, *numcells))`
(the magic-multiply `% 077777`). -/
def SegFinish : Prop :=
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData),
    Fixed t P → FinEntry t P st V s →
    Eventually (step1 sparseProg.toExecutable)
      (Done t P V (cleanup (mash st.longcode st.numcells))) ⟨s, sA 692⟩

/-- **`L40b54b` to `ret`** (directives 705-715): store `ecx` at `*code`, the epilogue. -/
def SegEpi : Prop :=
  ∀ (t : MachineData) (P : RP) (V : BV) (code : Nat) (s : MachineData),
    Fixed t P → EpiIn t P V code s →
    Eventually (step1 sparseProg.toExecutable) (Done t P V code) ⟨s, sA 705⟩

end Track4.Sp.Fn.RefineSg
