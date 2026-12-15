import Track4.Sp.Fn.T3Triv.Prog
import Track4.Sp.Fn.RefineSg.TrivZ
import Track4.Sp.Fn.RefineSg.TrivLZ
import Track4.Sp.Fn.RefineSg.PickC

/-!
# TPMC (sparse iteration 7): the frozen intermediate states and segment statements

The trivial pass of `refine_sg` moved into sparse F (`tpProg`, `Prog.lean`). Every statement here
is a `Prop`-valued `def` (no proofs); the proofs live in their own files and are composed in
`Body.lean`. Program points are directive indices of `tpProg` (see `Prog.lean`):

* 0 `t3s_tp963` (= gcc 748), 2 `t3s_tp887` (= gcc 750), 22 `t3s_tp950` (= gcc 770, `PassIn`);
* 26 / 31: traps in the slots of `jg 0x40bc72` / `jg 0x40bc33` (stamp overflows: gcc's own
  `memset` blocks 1180 / 1165 finish the pass, `TrOv1` / `TrOv2`);
* 62 `.Ltp_s` / 70 `.Ltp_s2`: the scan's entry points (the scan's own agent renumbers these); 263 after the scan;
* 275 `call t3s_sortints` (`call rel -2247`, no label: the body steps it and ends at the callee,
  `addrOf 276 + -2247`); 276 the return point;
* 280 `.Ltp_sp`: the cell loop's set-up (**the half boundary**);
* 286 `.Ltp_c` cell head, 293 `.Ltp_pre` the unhit prefix, 299 `.Ltp_hb` / 308 `.Ltp_ub`
  the partition, 318 `.Ltp_pd`,
  327 `.Ltp_r` / 399 `.Ltp_rr` the two reverse loops, 342-388 the install, 388 `.Ltp_n`;
* 395 trap of `jmp 0x40b4fa` (`PassEnd`), 398 trap of `jmp 0x40b505` (`BotIn`).

Half A (stamps, scan, the call, the pick prefix): `SegPick963`, `SegPick887`, `SegStamp1`,
`SegStamp2`, `SegScanHead`, `SegScanLoop`, `SegScanTail`, `SegSortRet`, `SegSort3`.
Half B (the cell loop): `SegCellSetup`, `SegPartition`, `SegSplit`, `SegCellNext`, composed to
`SegCells`. The glue (jcc / jmp steps in the whole program, the shadow transfer, the overflow
hand-off to gcc's `memset` blocks and gcc's pass tail) proves `SegTrivialTP` from them.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg
open Track4.Sp.Fn.SortStmt (t3sSortintsA)

/-- Directive `k` of `tpProg` (under whatever layout is in scope). -/
noncomputable abbrev tA [WellFormedLayout tpProg] (k : Nat) : Int64 := tpProg.toExecutable.addrOf k

/-! ## The scan (half A) -/

/-- **MARK2 only for neighbours in nontrivial cells**: `mk` holds `stv` only at the model's `1`s,
and at every model `1` whose cell start (`cs`, the pass input's `cellstart`) is not `n`. -/
def MkRelNT (mc n : Nat) (mk : Nat → Int) (stv : Int) (a cs : Array Nat) : Prop :=
  ∀ i < mc, (mk i = stv → i < n ∧ a[i]! = 1) ∧ (i < n → cs[i]! ≠ n → a[i]! = 1 → mk i = stv)

/-- The splitter's row start `vi = g->v[lab[split]]`. -/
abbrev tvi (P : RP) (st : RefineSt P.n) (split : Nat) : Nat := P.G.offsets[st.lab[split]!]!

/-- The splitter's degree `di`. -/
abbrev tdi (P : RP) (st : RefineSt P.n) (split : Nat) : Nat := P.g.degree st.lab[split]!

/-- The scan's fixed registers and slots: `rbx`/`r13w` the stamps, `rsi` the row's end, `r9`
`HITCELL`, `r14` `vmark2`, `rbp` `CELLSTART`, `rdi` `vmark1`, `r8d = n`; slot `0x28` the code,
slot `0x40` `ACTIVE`. -/
structure SCore (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  lc : st.longcode < 32768
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  rsi : s.regs.rsi.toBitVec = P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + tdi P st split))
  r9 : s.regs.r9.toBitVec = P.p4
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  rdi : s.regs.rdi.toBitVec = P.pm1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n

/-- The scan after `k` edges of the splitter's row (`rcx` = the touched count, all 64 bits). -/
structure TS3 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) : Prop where
  c : SCore t P st split V s
  sp : ScanP P.n (tsc P st split k)
  mk1 : MkRel P.mc1 P.n V.mk1 V.st1 (tsc P st split k).1
  mk2 : MkRelNT P.mc2 P.n V.mk2 V.st2 (tsc P st split k).2.2 st.cellstart
  w4 : W4Rel V.w4 (tsc P st split k).2.1
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tsc P st split k).2.1.size
  hk : k ≤ tdi P st split

/-- **`.Ltp_s` (62)**: `k` edges done, an even number left (at least two), `rax = &e[vi + k]`. -/
structure TSA (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) : Prop where
  ts : TS3 t P st split V k s
  rax : s.regs.rax.toBitVec = P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + k))
  even : (tdi P st split - k) % 2 = 0
  lt : k < tdi P st split

/-- **`.Ltp_s2` (70)**: `k` edges done, an odd number left, `rax + 4 = &e[vi + k]`. -/
structure TSB (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) : Prop where
  ts : TS3 t P st split V k s
  rax : s.regs.rax.toBitVec + 4#64 = P.L.e + BitVec.ofNat 64 (4 * (tvi P st split + k))
  odd : (tdi P st split - k) % 2 = 1

/-- The facts about the pass input every segment of the pass takes. -/
structure PF (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) : Prop where
  fixed : Fixed t P
  sti : StI P st
  lt : split < P.n
  start : split = 0 ∨ st.ptn[split - 1]! ≤ P.level
  triv : st.ptn[split]! ≤ P.level

/-- The stamp test's outcome at the trap of `jg 0x40bc72` (26): the flags of `cmpw $31999, %ax`
with `ax` the old stamp; at overflow gcc's block 1180 expects `TrOv1`, else 27 continues from
`TrA` (gcc's 775 state). -/
def J1 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData) :
    Prop :=
  (V.st1 = 32000 ∧ CondCode.g.interp s.status = true ∧ TrOv1 t P st split V s) ∨
  (V.st1 < 32000 ∧ CondCode.g.interp s.status = false ∧
    TrA t P st split { V with st1 := V.st1 + 1 } s)

/-- The same at the trap of `jg 0x40bc33` (31): `TrOv2` for gcc's block 1165, else `T781`. -/
def J2 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData) :
    Prop :=
  (V.st2 = 32000 ∧ CondCode.g.interp s.status = true ∧ TrOv2 t P st split V s) ∨
  (V.st2 < 32000 ∧ CondCode.g.interp s.status = false ∧
    T781 t P st split { V with st2 := V.st2 + 1 } s)

/-- **At `sortints`' entry** (from 275, back to `ret`): `rdi = HITCELL`, `esi = hitcells`;
slot `0x08` = `MASH(code, hitcells)`, `0x38` = `hitcells` (8 bytes), `0x10` = `level` (4 bytes). -/
structure TK3 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (ret : Int64)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 192#64
  df : s.df = false
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ HB P V
  rep : Rep P V st
  lc : st.longcode < 32768
  s08 : BitVec.ofInt 64 (V.fr .s08) =
    BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size)
  s38 : BitVec.ofInt 64 (V.fr .s38) = BitVec.ofNat 64 (tT P st split).size
  s10 : Int.toBytes 4 (V.fr .s10) = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  sp : ScanP P.n (tsc P st split (tdi P st split))
  mk2 : MkRelNT P.mc2 P.n V.mk2 V.st2 (tsc P st split (tdi P st split)).2.2 st.cellstart
  w4 : W4Rel V.w4 (tT P st split)
  pos : 1 < (tT P st split).size
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  rdi : s.regs.rdi.toBitVec = P.p4
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size

/-- **Back from `sortints`** (276): `HITCELL[0, hitcells)` sorted; the callee-saved registers kept. -/
structure TR3 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  lc : st.longcode < 32768
  s08 : BitVec.ofInt 64 (V.fr .s08) =
    BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size)
  s38 : BitVec.ofInt 64 (V.fr .s38) = BitVec.ofNat 64 (tT P st split).size
  s10 : Int.toBytes 4 (V.fr .s10) = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  sp : ScanP P.n (tsc P st split (tdi P st split))
  mk2 : MkRelNT P.mc2 P.n V.mk2 V.st2 (tsc P st split (tdi P st split)).2.2 st.cellstart
  w4 : W4Rel V.w4 (sortCells (tT P st split))
  pos : 1 < (tT P st split).size
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1

/-! ## The half boundary: `.Ltp_sp` (280) -/

/-- **`.Ltp_sp` (280)**, the cell loop's set-up: `HITCELL[0, hitcells)` holds `X` (sorted when the
cell loop starts), `rcx = hitcells`, `r10 = MASH(code, hitcells)`, `r9 = HITCELL`. -/
structure TSP (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (X : Array Nat) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  lc : st.longcode < 32768
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  r10 : s.regs.r10.toBitVec =
    BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size)
  r9 : s.regs.r9.toBitVec = P.p4
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tT P st split).size
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  sp : ScanP P.n (tsc P st split (tdi P st split))
  mk2 : MkRelNT P.mc2 P.n V.mk2 V.st2 (tsc P st split (tdi P st split)).2.2 st.cellstart
  w4 : W4Rel V.w4 X
  pos : 0 < (tT P st split).size

/-! ## The cell loop (half B) -/

/-- The cell loop's fixed part, model state `w` (`tlu … q` between cells, or a cell in
progress), `L` the sorted touched cells: `r9 = HITS`, `rsi = &HITCELL[|L|]`. -/
structure TPC (t : MachineData) (P : RP) (st : RefineSt P.n) (L : Array Nat) (w : RefineSt P.n)
    (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V w
  regs : LoopRegs P s
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  r9 : s.regs.r9.toBitVec = P.p3
  rsi : s.regs.rsi.toBitVec = P.p4 + BitVec.ofNat 64 (4 * L.size)
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  mk2 : MkRelNT P.mc2 P.n V.mk2 V.st2 w.vmarks st.cellstart
  w4 : W4Rel V.w4 L

/-- **The cell head `.Ltp_c` (286)**: `q` cells done (`q < |L|`), `rbx = &HITCELL[q]`,
`r10` = the code. -/
structure TPH (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (q : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st (tlL P st split) (tlu P st split W q) V s
  rbx : s.regs.rbx.toBitVec = P.p4 + BitVec.ofNat 64 (4 * q)
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (tlu P st split W q).longcode
  hq : q < (tlL P st split).size

/-- The cell's registers: `rbx = &HITCELL[q]`, `rdi = v1 = first`, `r10 = MASH(code, first)`. -/
structure TPK (P : RP) (u : RefineSt P.n) (q first : Nat) (s : MachineData) : Prop where
  rbx : s.regs.rbx.toBitVec = P.p4 + BitVec.ofNat 64 (4 * q)
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 first
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash u.longcode first)

/-- **The partition at `.Ltp_ub` (308) / `.Ltp_hb` (299)**: positions `first .. first + k`
done, `lab[first + k]` loaded in `rdx` (`rax = first + k + 1`); `rcx = v2`, `r8 = |HITS|`. At 308
the vertex is not hit (`¬ tlhit`), at 299 it is. -/
structure TPP (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (q : Nat) (k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st (tlL P st split)
    { tlu P st split W q with lab := (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1 } V s
  w3 : TLW3 V.w3 (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.2
  pk : TPK P (tlu P st split W q) q (tlL P st split)[q]! s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((tlL P st split)[q]! + k + 1)
  rcx : s.regs.rcx.toBitVec =
    BitVec.ofNat 64 (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.1
  r8 : s.regs.r8.toBitVec =
    BitVec.ofNat 64 (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.2.size
  rdx : s.regs.rdx.toBitVec =
    BitVec.ofNat 64 (tlu P st split W q).lab[(tlL P st split)[q]! + k]!
  hq : q < (tlL P st split).size
  hk : k < tlln (tlu P st split W q) (tlL P st split)[q]!

/-- **After the partition, `.Ltp_pd` (318)**: the whole cell (`tlln` positions) done. -/
structure TPD (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (q : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st (tlL P st split)
    { tlu P st split W q with
      lab := (tlpa (tlu P st split W q) (tlL P st split)[q]!
        (tlln (tlu P st split W q) (tlL P st split)[q]!)).1 } V s
  w3 : TLW3 V.w3 (tlpa (tlu P st split W q) (tlL P st split)[q]!
    (tlln (tlu P st split W q) (tlL P st split)[q]!)).2.2
  pk : TPK P (tlu P st split W q) q (tlL P st split)[q]! s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64
    ((tlL P st split)[q]! + tlln (tlu P st split W q) (tlL P st split)[q]!)
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tlpa (tlu P st split W q) (tlL P st split)[q]!
    (tlln (tlu P st split W q) (tlL P st split)[q]!)).2.1
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (tlpa (tlu P st split W q) (tlL P st split)[q]!
    (tlln (tlu P st split W q) (tlL P st split)[q]!)).2.2.size
  hq : q < (tlL P st split).size

/-- **`.Ltp_n` (388)**: `q` cells done (`0 < q`), `rbx + 4 = &HITCELL[q]`, `r10` = the code. -/
structure TPN (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (q : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st (tlL P st split) (tlu P st split W q) V s
  rbx : s.regs.rbx.toBitVec + 4#64 = P.p4 + BitVec.ofNat 64 (4 * q)
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (tlu P st split W q).longcode
  pos : 0 < q
  hq : q ≤ (tlL P st split).size

/-! ## The segment statements: half A -/

/-- `t3s_tp963` (0, gcc's 748): `pk_748`'s hypotheses, to `PassIn` at `t3s_tp950` (22). -/
def SegPick963 : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV)
    (s : MachineData),
    Fixed t P → PkScan t P st V s → st.ptn[st.queue[0]!]! ≤ P.level →
    s.regs.rbx.toBitVec = P.p2 → s.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[0]! →
    s.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[0]! →
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[0]!) →
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 22 ∧
      st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level ∧
      ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' m.data)
      ⟨s, tA 0⟩

/-- `t3s_tp887` (2, gcc's 750): `pk_hit`'s hypotheses, to `PassIn` at `t3s_tp950` (22). -/
def SegPick887 : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV)
    (s : MachineData),
    Fixed t P → PkScan t P st V s → ∀ i < min st.queue.size 10,
    st.ptn[st.queue[i]!]! ≤ P.level → (∀ j < i, ¬ st.ptn[st.queue[j]!]! ≤ P.level) →
    s.regs.rcx.toBitVec = cellAddr 4 P.p2 i → s.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[i]! →
    s.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[i]! →
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[i]!) →
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 22 ∧
      st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level ∧
      ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' m.data)
      ⟨s, tA 2⟩

/-- `RESETMARKS1` (22-25): from `PassIn` to the trap of the first `jg` (26). -/
def SegStamp1 : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (s : MachineData),
    PassIn t P st split V s →
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 26 ∧ J1 t P st split V m.data)
      ⟨s, tA 22⟩

/-- `RESETMARKS2` (27-30): from `TrA` (gcc's 775 state) to the trap of the second `jg` (31). -/
def SegStamp2 : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (s : MachineData),
    TrA t P st split V s →
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 31 ∧ J2 t P st split V m.data)
      ⟨s, tA 27⟩

/-- The scan's set-up (32-56): from `T781` (gcc's 781 state, slot `0x40` = `ACTIVE`) either the
degree-0 exit (`BotIn`, trap 398) or the scan's first half (62, even degree) or second half (70,
odd degree: `rax = &e[vi] - 4`), no edge done. -/
def SegScanHead : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (W : Nat → Int) (s : MachineData),
    PF t P st split → T781 t P st split V s → BitVec.ofInt 64 (V.fr .s40) = P.p2 →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 398 ∧ tdi P st split = 0 ∧
        ∃ V', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = tA 62 ∧ ∃ V', TSA t P st split V' 0 m.data) ∨
      (m.pc = tA 70 ∧ ∃ V', TSB t P st split V' 0 m.data))
      ⟨s, tA 32⟩

/-- The scan loop, from either half to its end (263). -/
def SegScanLoop : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (k : Nat) (s : MachineData) (i : Nat),
    PF t P st split →
    (i = 62 ∧ TSA t P st split V k s ∨ i = 70 ∧ TSB t P st split V k s) →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 263 ∧ ∃ V', TS3 t P st split V' (tdi P st split) m.data)
      ⟨s, tA i⟩

/-- After the scan (263-275, 392-395): no touched cell (`PassEnd`, trap 395), one (to the cell
loop's set-up 280), or more (`call t3s_sortints`, ending at the callee with `TK3`). -/
def SegScanTail : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (W : Nat → Int) (s : MachineData),
    PF t P st split → TS3 t P st split V (tdi P st split) s →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 395 ∧ (tT P st split).size = 0 ∧
        ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = tA 280 ∧ (tT P st split).size = 1 ∧
        ∃ V', TSP t P st split V' (sortCells (tT P st split)) m.data) ∨
      (m.pc = tA 276 + -2247 ∧ 1 < (tT P st split).size ∧
        ∃ V', TK3 t P st split V' (tA 276) m.data))
      ⟨s, tA 263⟩

/-- Back from `sortints` (276-279): to the cell loop's set-up (280). -/
def SegSortRet : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (s : MachineData),
    TR3 t P st split V s →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 280 ∧ ∃ V', TSP t P st split V' (sortCells (tT P st split)) m.data)
      ⟨s, tA 276⟩

/-- **`sortints(HITCELL, hitcells)` in the process** (as `te_si`): from `TK3` at `t3s_sortints`
back at `ret` with `TR3`. -/
def SegSort3 (SortintsSpec : Prop) : Prop :=
  SortintsSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (ret : Int64)
    (s : MachineData) (os : OS) (Q : Proc → Prop),
    Fixed t P → TK3 t P st split V ret s → RomInv sparseImage.romMem sparseBit 512 s →
    (∀ V' s', TR3 t P st split V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, Int64.ofInt t3sSortintsA⟩, os, none⟩

/-! ## The segment statements: half B -/

/-- The cell loop's set-up (280-285): from `TSP` (sorted) to the first cell head (286). -/
def SegCellSetup : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (W : Nat → Int) (s : MachineData),
    PF t P st split → TSP t P st split V (sortCells (tT P st split)) s →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 286 ∧ ∃ V', TPH t P st split W 0 V' m.data)
      ⟨s, tA 280⟩

/-- One cell's partition (286-317): from the cell head to `.Ltp_pd` (318). -/
def SegPartition : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (W : Nat → Int) (q : Nat) (s : MachineData),
    PF t P st split → TPH t P st split W q V s →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 318 ∧ ∃ V', TPD t P st split W q V' m.data)
      ⟨s, tA 286⟩

/-- One cell's split (318-387, 399-405): the hash of the hit count, the reverse loop (327, or
399 when every vertex is hit), the install; to `.Ltp_n` (388) with `q + 1` cells done. -/
def SegSplit : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (W : Nat → Int) (q : Nat) (s : MachineData),
    PF t P st split → TPD t P st split W q V s →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 388 ∧ ∃ V', TPN t P st split W (q + 1) V' m.data)
      ⟨s, tA 318⟩

/-- The cell loop's bottom (388-395): the next cell head, or `PassEnd` (trap 395). -/
def SegCellNext : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (W : Nat → Int) (q : Nat) (s : MachineData),
    PF t P st split → TPN t P st split W q V s →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 286 ∧ ∃ V', TPH t P st split W q V' m.data) ∨
      (m.pc = tA 395 ∧ q = (tlL P st split).size ∧
        ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data))
      ⟨s, tA 388⟩

/-- **Half B, composed**: from the set-up (280) to `PassEnd` (trap 395). -/
def SegCells : Prop :=
  ∀ [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat)
    (V : BV) (W : Nat → Int) (s : MachineData),
    PF t P st split → TSP t P st split V (sortCells (tT P st split)) s →
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.pc = tA 395 ∧
        ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data)
      ⟨s, tA 280⟩

/-! ## The top statement (proved by the glue) -/

/-- **TPMC's trivial pass in the sparse program**, against the unchanged `SegTrivial` interface:
`A k` = the address of `tpProg`'s directive `k` in the whole program. From `PassIn` at
`t3s_tp950` (`A 22`) to `refine_sg`'s `PassEnd` (683) or `BotIn` (686) continuations; the stamp
overflows go through gcc's blocks 1180 / 1165 and gcc's own pass from 775 / 781. -/
def SegTrivialTP (SortintsSpec : Prop) (A : Nat → Int64) : Prop :=
  SortintsSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData)
    (os : OS) (Q : Proc → Prop),
    Fixed t P → PassIn t P st split V s → st.ptn[split]! ≤ P.level →
    let r := splitSingleton P.g P.level split (withScrX st V.w3)
    (∀ V' s', PassEnd t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩) →
    (∀ V' s', BotIn t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, A 22⟩, os, none⟩

end Track4.Sp.Fn.T3Triv
