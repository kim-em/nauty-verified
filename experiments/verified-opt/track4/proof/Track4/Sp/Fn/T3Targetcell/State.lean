import Track4.Sp.Fn.T3Targetcell.Prog
import Track4.Fn.T3Refine.StateLib
import Track4.Fn.T3Refine.PlumbDefs

/-!
# `t3s_targetcell`'s state relation (statements for the Kraken agents)

The memory and registers of `t3s_targetcell` (`track3/asm/t3s.s`, literal program `t3sProg`,
chunk070 of the sparse L0 of the ELF `9adfdb0e…`, `[0x40d730, 0x40d990)`), against the
**reference C** of `track3/lead/sp-iter1-design.md` §3, written here as Lean functions, one per
loop (`cFirst`, `cFill`, `cScan`, `cZero`, `cN0`, `cNStep`/`cN`, `cK`, `cCount`, `cLoop`,
`cRun`). These follow the asm exactly (the values it stores, in the order it stores them); the
pure side (agent SM's `Model.lean`/`Pure*.lean`) relates `cRun` to `Sparse.targetcell`.
Imports only Kraken, `Fn.KStep` (through `T3Refine.StateLib`), `Lib.NautyStateRegion`,
`T3Refine.PlumbDefs` and the literal program: nothing here rebuilds when L0 changes.

* `TP`: the parameters of one call (entry `rsp` `r`, return address, pointers, the read-only
  contents of `lab`/`ptn`/the graph's `v`, `d`, `e`, the stack words of `hint`, `m`, `n`,
  nausparse.c's four block pointers and sizes, `Other`: everything else);
* `St`: the contents of the four work blocks (`w1` START/SIZE, `w2` NNTCELL, `w3` HITS/STACK,
  `w4` FIRST);
* `items`/`Body P s fr`: memory, `fr` the six saved-register slots below the return address;
  `*_load`/`*_store` focus one component in the form `kstep` consumes;
* `AtE` (before the pushes: G, H, F) and `At` (after the six pushes);
* one register map per phase (design §5): `MapE`, `MapF`, `MapS`, `MapZ`, `MapC`, `MapN`,
  `MapK`;
* `Done`: back at the return address.

Program points are directive indices of `t3sProg` (`tA k`); a label directive has size `0`, and
a jump to a label lands at the label's index.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt upd)
open Track4.NautyState (sepList)

/-! ## Program points (directive indices of `t3sProg`) -/

abbrev kG : Nat := 0            -- entry, the guard `G` (0x40d730)
abbrev kH : Nat := 9            -- after the guard: `movslq 8(%rsp), %r9` (H)
abbrev kHyes : Nat := 18        -- `.Lsc_H_yes`
abbrev kHno : Nat := 21         -- `.Lsc_H_no` (`level <= tc_level`?)
abbrev kF : Nat := 25           -- `.Lsc_F` (head: r9 i)
abbrev kFnone : Nat := 32       -- `.Lsc_F_none`
abbrev kFfound : Nat := 35      -- `.Lsc_F_found`
abbrev kB : Nat := 38           -- `.Lsc_B` (the six pushes)
abbrev kS : Nat := 57           -- `.Lsc_S` (head: rax i, r12 nnt)
abbrev kCell : Nat := 66        -- `.Lsc_cell`
abbrev kFill : Nat := 71        -- `.Lsc_fill` (head: rax j, rbx i)
abbrev kFillx : Nat := 77       -- after fill's `jg` (`movl %eax, %edx`)
abbrev kScanned : Nat := 83     -- `.Lsc_scanned`
abbrev kCells : Nat := 88       -- `.Lsc_cells`
abbrev kZ : Nat := 91           -- `.Lsc_Z` (head: rax x)
abbrev kC : Nat := 102          -- `.Lsc_C` (head: r13 i)
abbrev kN0 : Nat := 118         -- `.Lsc_N0` (head: rsi ep, rdx t)
abbrev kFirst : Nat := 127      -- `.Lsc_first`
abbrev kN : Nat := 134          -- `.Lsc_N` (head: rsi ep, rdx t, rbx hc, rbp cur, r11d run)
abbrev kNnext : Nat := 143      -- `.Lsc_Nnext` (join)
abbrev kNew : Nat := 147        -- `.Lsc_new`
abbrev kFlush : Nat := 156      -- `.Lsc_flush`
abbrev kK0 : Nat := 158         -- `.Lsc_K0`
abbrev kK : Nat := 167          -- `.Lsc_K` (head: rsi h, rbp cnt)
abbrev kFull : Nat := 173       -- `.Lsc_full` (join)
abbrev kCmp : Nat := 178        -- `.Lsc_cmp`
abbrev kCnext : Nat := 183      -- `.Lsc_Cnext`
abbrev kBest : Nat := 187       -- `.Lsc_best`
abbrev kRet : Nat := 190        -- `.Lsc_ret` (six pops, `ret`; rax the result)
abbrev kOld : Nat := 198        -- `.Lsc_old` (label; `jmp 0x409610` at 199)
abbrev kNop : Nat := 200        -- the 5-byte nop after the `jmp` (the `jmp`'s next address)
abbrev kEnd : Nat := 201        -- the end of the chunk (0x40d990)

section
variable [WellFormedLayout t3sProg]

/-- Directive `k`'s address. -/
noncomputable abbrev tA (k : Nat) : Int64 := t3sProg.toExecutable.addrOf k

/-- The `jmp 0x409610`'s target (`tA kNop + -17275`; the wrapper shows it is `0x409610`, gcc's
`targetcell_sg`). -/
noncomputable abbrev tOld : Int64 := tA kNop + -17275

end

/-! ## Parameters -/

/-- The fixed parameters of one call. `r` is the entry `rsp` (the return address's slot); `vH`,
`vM`, `vN` the 8-byte stack words of the `int` arguments `hint` (`r + 8`), `m` (`r + 16`), `n`
(`r + 24`); `sg` the `sparsegraph *`, `pv`, `pd`, `pe` its arrays with contents `vv`, `dv`, `ev`
(`nde` edge entries); `lab`, `ptn` the contents of the arrays at `pl`/`pp`; `w1 .. w4`
nausparse.c's `work1 .. work4` and `c1 .. c4` their `_sz` statics. `Other`: the rest of memory
(the caller's frame, the heap, the other statics, the stack below `r - 48`). -/
structure TP where
  n : Nat
  M : Nat
  level : Nat
  tcLevel : Nat
  hint : Int
  r : BitVec 64
  ra : Int64
  sg : BitVec 64
  pv : BitVec 64
  pd : BitVec 64
  pe : BitVec 64
  nde : Nat
  vv : Nat → Int
  dv : Nat → Int
  ev : Nat → Int
  pl : BitVec 64
  pp : BitVec 64
  lab : Nat → Int
  ptn : Nat → Int
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  vH : BitVec 64
  vM : BitVec 64
  vN : BitVec 64
  Other : Mem 64 → Prop

/-- `n / 2`: SIZE is at `work1 + n/2`, STACK at `work3 + n/2`. -/
abbrev TP.h (P : TP) : Nat := P.n / 2

/-- The run's fixed facts: `TBounds`, the stack words, `PartOk`'s facts on the contents (as
`Int`s), the alignment, the guard's outcome (`n ≤` every block size) and the address-space bounds
of the blocks and of the graph's arrays (`DynBlock`, `SgBounds`), and the graph's shape
(`v[i] + d[i] ≤ nde`, neighbours `< n`: facts of `Sparse.Graph.ofGraph`, which the composer
derives from `SgAt`). -/
structure Fx (P : TP) : Prop where
  n0 : 0 < P.n
  nlt : P.n < 1073741824
  levlt : P.level < 2147483648
  tclt : P.tcLevel < 2147483648
  hintlt : P.hint < P.n
  hintge : -2147483648 ≤ P.hint
  vH : P.vH.setWidth 32 = BitVec.ofInt 32 P.hint
  vM : P.vM.setWidth 32 = BitVec.ofNat 32 P.M
  vN : P.vN.setWidth 32 = BitVec.ofNat 32 P.n
  lab : ∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n
  ptn : ∀ i < P.n, 0 ≤ P.ptn i ∧ P.ptn i < 2147483648
  ptnLast : P.ptn (P.n - 1) ≤ P.level
  al : P.r.toNat % 16 = 8
  c1 : P.n ≤ P.c1
  c2 : P.n ≤ P.c2
  c3 : P.n ≤ P.c3
  c4 : P.n ≤ P.c4
  b1 : P.w1.toNat + 4 * P.c1 ≤ 2 ^ 47
  b2 : P.w2.toNat + 4 * P.c2 ≤ 2 ^ 47
  b3 : P.w3.toNat + 4 * P.c3 ≤ 2 ^ 47
  b4 : P.w4.toNat + 4 * P.c4 ≤ 2 ^ 47
  bsg : P.sg.toNat + 80 ≤ 2 ^ 47
  bv : P.pv.toNat + 8 * P.n ≤ 2 ^ 47
  bd : P.pd.toNat + 4 * P.n ≤ 2 ^ 47
  be : P.pe.toNat + 4 * P.nde ≤ 2 ^ 47
  nde : 4 * P.nde ≤ 2 ^ 40
  vv : ∀ i < P.n, 0 ≤ P.vv i ∧ P.vv i + P.dv i ≤ P.nde
  dv : ∀ i < P.n, 0 ≤ P.dv i ∧ P.dv i ≤ P.nde ∧ P.dv i < 2147483648
  ev : ∀ j < P.nde, 0 ≤ P.ev j ∧ P.ev j < P.n

/-! ## The work blocks -/

/-- The contents of nausparse.c's four work blocks: `w1` (START at `[0, n/2)`, SIZE from
`n/2`), `w2` (NNTCELL), `w3` (HITS at `[0, n/2)`, STACK from `n/2`), `w4` (FIRST). -/
structure St where
  w1 : Nat → Int
  w2 : Nat → Int
  w3 : Nat → Int
  w4 : Nat → Int

/-! ## The reference C (design §3), loop by loop -/

section C
variable (P : TP)

/-- F (`.Lsc_F`, fuel `k`): the first `i' ≥ i` with `i' = n` or `ptn[i'] > level`. -/
def cFirst : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => if P.n ≤ i then i else if P.level < P.ptn i then i else cFirst k (i + 1)

/-- The fill loop (`.Lsc_fill`, do-while, fuel `k`) of cell `nnt` from position `j`:
`NNTCELL[lab[j]] = nnt; ++j` while `ptn[j-1] > level`; returns the end `j` and NNTCELL. -/
def cFill (nnt : Nat) : Nat → Nat → (Nat → Int) → Option (Nat × (Nat → Int))
  | 0, _, _ => none
  | k + 1, j, w2 =>
    let w2' := upd w2 (P.lab j).toNat (nnt : Int)
    if P.level < P.ptn j then cFill nnt k (j + 1) w2' else some (j + 1, w2')

/-- The scan (`.Lsc_S`, do-while, fuel `k` shared with the fill loops) from position `i` with
`nnt` cells so far: returns the number of cells and the blocks. -/
def cScan : Nat → Nat → Nat → St → Option (Nat × St)
  | 0, _, _, _ => none
  | k + 1, i, nnt, s =>
    if P.level < P.ptn i then
      let s1 : St := { s with w1 := upd s.w1 nnt (i : Int), w4 := upd s.w4 nnt (P.lab i) }
      match cFill P nnt k i s1.w2 with
      | none => none
      | some (j, w2') =>
        let s2 : St := { s1 with w2 := w2', w1 := upd s1.w1 (P.h + nnt) ((j : Int) - i) }
        if j < P.n then cScan k j (nnt + 1) s2 else some (nnt + 1, s2)
    else
      let s1 : St := { s with w2 := upd s.w2 (P.lab i).toNat (P.n : Int) }
      if i + 1 < P.n then cScan k (i + 1) nnt s1 else some (nnt, s1)

/-- Z (`.Lsc_Z`, do-while, fuel `k`): `HITS[x] = 0` for `x` from `x` to `nnt - 1`. -/
def cZero (nnt : Nat) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, w3 => w3
  | k + 1, x, w3 =>
    let w3' := upd w3 x 0
    if x + 1 < nnt then cZero nnt k (x + 1) w3' else w3'

/-- N0 (`.Lsc_N0`, do-while on `t`, the neighbours left) from edge index `p`: the first
neighbour `c = NNTCELL[e[p']] ≠ n`, as `some (p' + 1, t', c)` with `t'` the count left before
it (the asm's `rsi`, `rdx`, `rax` at `.Lsc_first`), or `none` if all are singletons. -/
def cN0 (w2 : Nat → Int) : Nat → Nat → Option (Nat × Nat × Int)
  | _, 0 => none
  | p, t + 1 =>
    let c := w2 (P.ev p).toNat
    if c ≠ (P.n : Int) then some (p + 1, t + 1, c) else cN0 w2 (p + 1) t

/-- The state of N: `hc` (stack height), `cur`, `run`, and the block `work3` (HITS and STACK). -/
structure NS where
  hc : Nat
  cur : Int
  run : Nat
  w3 : Nat → Int

/-- One body of N (`.Lsc_N` to `.Lsc_Nnext`) on the neighbour `e[p]`. -/
def cNStep (w2 : Nat → Int) (p : Nat) (q : NS) : NS :=
  let c := w2 (P.ev p).toNat
  if c = (P.n : Int) then q
  else if c = q.cur then { q with run := q.run + 1 }
  else
    let w3a := upd q.w3 q.cur.toNat (q.w3 q.cur.toNat + q.run)
    if w3a c.toNat = 0 then ⟨q.hc + 1, c, 1, upd w3a (P.h + q.hc) c⟩ else ⟨q.hc, c, 1, w3a⟩

/-- N (`.Lsc_N`, do-while on `t ≥ 1`, the neighbours left) from edge index `p`, to
`.Lsc_flush`. -/
def cN (w2 : Nat → Int) : Nat → Nat → NS → NS
  | _, 0, q => q
  | p, t + 1, q => cN w2 (p + 1) t (cNStep P w2 p q)

/-- K (`.Lsc_K`, do-while on `rem`, the stack entries left) from stack index `h`:
`cnt += HITS[c] < SIZE[c]; HITS[c] = 0` for `c = STACK[h]`. -/
def cK (w1 : Nat → Int) : Nat → Nat → Nat → (Nat → Int) → Nat × (Nat → Int)
  | _, 0, cnt, w3 => (cnt, w3)
  | h, rem + 1, cnt, w3 =>
    let c := w3 (P.h + h)
    let cnt' := if w3 c.toNat < w1 (P.h + c.toNat) then cnt + 1 else cnt
    cK w1 (h + 1) rem cnt' (upd w3 c.toNat 0)

/-- One count (`.Lsc_C`'s body from `ep = e + v[k]`, `di = d[k] > maxcnt`, to `.Lsc_cmp`) of
the cell whose first vertex is `kv`: the count `cnt` and the blocks after N0, N, the flush and
K. -/
def cCount (s : St) (kv : Int) : Nat × St :=
  let di := P.dv kv.toNat
  if di ≤ 0 then (0, s) else
  match cN0 P s.w2 (P.vv kv.toNat).toNat di.toNat with
  | none => (0, s)
  | some (p, t, c) =>
    let q := cN P s.w2 p (t - 1) ⟨1, c, 1, upd s.w3 P.h c⟩
    let w3f := upd q.w3 q.cur.toNat (q.w3 q.cur.toNat + q.run)
    let r := cK P s.w1 0 q.hc 0 w3f
    (r.1, { s with w3 := r.2 })

/-- C (`.Lsc_C`, do-while, fuel `k`) from cell `i` with `(best, maxcnt)`: returns
`(best, maxcnt, blocks)` at `.Lsc_best`. -/
def cLoop (nnt : Nat) : Nat → Nat → Int → Nat → St → Nat × Int × St
  | 0, _, mx, b, s => (b, mx, s)
  | k + 1, i, mx, b, s =>
    if (nnt : Int) ≤ mx then (b, mx, s) else
    let kv := s.w4 i
    let u : Nat × Int × St :=
      if P.dv kv.toNat ≤ mx then (b, mx, s) else
        let r := cCount P s kv
        if mx < (r.1 : Int) then (i, (r.1 : Int), r.2) else (b, mx, r.2)
    if i + 1 < nnt then cLoop nnt k (i + 1) u.2.1 u.1 u.2.2 else u

/-- H's test: `hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level)`. -/
def hintOk : Prop :=
  0 ≤ P.hint ∧ P.level < P.ptn P.hint.toNat ∧ (P.hint = 0 ∨ P.ptn (P.hint.toNat - 1) ≤ P.level)

instance : Decidable (hintOk P) := by unfold hintOk; infer_instance

/-- B after the prologue (`.Lsc_S` to `.Lsc_ret`): the scan (fuel `2 n`), then `n` if there is
no nonsingleton cell, else Z, C and `START[best]`. -/
def cBody (s : St) : Option (Nat × St) :=
  match cScan P (2 * P.n) 0 0 s with
  | none => none
  | some (nnt, s1) =>
    if nnt = 0 then some (P.n, s1) else
    let s2 : St := { s1 with w3 := cZero nnt nnt 0 s1.w3 }
    let r := cLoop P nnt nnt 0 (-1) 0 s2
    some ((r.2.2.w1 r.1).toNat, r.2.2)

/-- **The whole routine after the guard** (`.Lsc_H` on): the result and the final blocks. -/
def cRun (s : St) : Option (Nat × St) :=
  if hintOk P then some (P.hint.toNat, s)
  else if P.tcLevel < P.level then
    let i := cFirst P P.n 0
    some (if i = P.n then 0 else i, s)
  else cBody P s

end C

/-! ## The body's memory -/

/-- A pointer as a stored value (`rfl`-equal to `NautyState.ptr`). -/
abbrev ptrI (p : BitVec 64) : Int := (p.toNat : Int)

/-- The stack arguments above the return address: the 8-byte words holding `hint`, `m`, `n`. -/
def ArgCells (P : TP) : Mem 64 → Prop :=
  cell 8 (P.r + 8#64) P.vH.toInt ⋆ cell 8 (P.r + 16#64) P.vM.toInt ⋆
    cell 8 (P.r + 24#64) P.vN.toInt

/-- nausparse.c's statics the routine reads (`work4_sz` `0x4343c0` .. `work1` `0x4343f8`). -/
def SnPtrs (P : TP) : Mem 64 → Prop :=
  cell 8 0x4343c0#64 (P.c4 : Int) ⋆ cell 8 0x4343c8#64 (ptrI P.w4) ⋆
    cell 8 0x4343d0#64 (P.c3 : Int) ⋆ cell 8 0x4343d8#64 (ptrI P.w3) ⋆
    cell 8 0x4343e0#64 (P.c2 : Int) ⋆ cell 8 0x4343e8#64 (ptrI P.w2) ⋆
    cell 8 0x4343f0#64 (P.c1 : Int) ⋆ cell 8 0x4343f8#64 (ptrI P.w1)

/-- The `sparsegraph` fields the routine reads: `v` (`+8`), `d` (`+24`), `e` (`+32`). -/
def SgFields (P : TP) : Mem 64 → Prop :=
  cell 8 (P.sg + 8#64) (ptrI P.pv) ⋆ cell 8 (P.sg + 24#64) (ptrI P.pd) ⋆
    cell 8 (P.sg + 32#64) (ptrI P.pe)

/-- The components of the body's memory. `fr` are the six 8-byte slots below the return
address (`r - 48 + 8 j`: `r15`, `r14`, `r13`, `r12`, `rbp`, `rbx`). -/
def items (P : TP) (s : St) (fr : Nat → Int) : List (Mem 64 → Prop) :=
  [CellsAt 8 (P.r - 48#64) fr 6,              -- 0: the pushes' slots
   RetCell P.ra P.r,                           -- 1: the return address
   ArgCells P,                                 -- 2: the stack arguments
   CellsAt 4 P.pl P.lab P.n,                   -- 3: `lab` (read-only)
   CellsAt 4 P.pp P.ptn P.n,                   -- 4: `ptn` (read-only)
   CellsAt 4 P.w1 s.w1 P.c1,                   -- 5: `work1` (START, SIZE)
   CellsAt 4 P.w2 s.w2 P.c2,                   -- 6: `work2` (NNTCELL)
   CellsAt 4 P.w3 s.w3 P.c3,                   -- 7: `work3` (HITS, STACK)
   CellsAt 4 P.w4 s.w4 P.c4,                   -- 8: `work4` (FIRST)
   SnPtrs P,                                   -- 9: the block statics
   SgFields P,                                 -- 10: the graph's fields (read-only)
   CellsAt 8 P.pv P.vv P.n,                    -- 11: `v` (read-only)
   CellsAt 4 P.pd P.dv P.n,                    -- 12: `d` (read-only)
   CellsAt 4 P.pe P.ev P.nde,                  -- 13: `e` (read-only)
   P.Other]                                    -- 14: everything else

/-- `t3s_targetcell`'s memory (at every program point after the guard). -/
def Body (P : TP) (s : St) (fr : Nat → Int) : Mem 64 → Prop := sepList (items P s fr)

/-! ## Focusing a component -/

theorem sepList_focus : ∀ (l : List (Mem 64 → Prop)) (i : Nat) (h : i < l.length),
    sepList l = l[i] ⋆ sepList (l.eraseIdx i)
  | [], i, h => absurd h (Nat.not_lt_zero _)
  | p :: l, 0, _ => rfl
  | p :: l, i + 1, h => by
    show (p ⋆ sepList l) = l[i]'(by simp at h; omega) ⋆ (p ⋆ sepList (l.eraseIdx i))
    rw [sepList_focus l i (by simpa using h), sep_comm_l]

/-- The rest of the body once component `i` is split out. -/
def rest (P : TP) (s : St) (fr : Nat → Int) (i : Nat) : Mem 64 → Prop :=
  sepList ((items P s fr).eraseIdx i)

theorem body_focus (P : TP) (s : St) (fr : Nat → Int) (i : Nat) (h : i < 15) :
    Body P s fr = (items P s fr)[i]'(by simp [items]; omega) ⋆ rest P s fr i :=
  sepList_focus _ i _

section Rest
variable (P : TP) (s : St) (fr : Nat → Int)

theorem rest_fr (x : Nat → Int) : rest P s x 0 = rest P s fr 0 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w1 (x : Nat → Int) : rest P { s with w1 := x } fr 5 = rest P s fr 5 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w2 (x : Nat → Int) : rest P { s with w2 := x } fr 6 = rest P s fr 6 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w3 (x : Nat → Int) : rest P { s with w3 := x } fr 7 = rest P s fr 7 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w4 (x : Nat → Int) : rest P { s with w4 := x } fr 8 = rest P s fr 8 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

end Rest

section Focus
variable {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64}

theorem body_get (h : m =⋆ Body P s fr) (i : Nat) (hi : i < 15) :
    m =⋆ (items P s fr)[i]'(by simp [items]; omega) ⋆ rest P s fr i := by
  rw [body_focus P s fr i hi] at h; exact h

/-! ### Loads -/

theorem lab_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (P.lab i)).At (cellAddr 4 P.pl i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 3 (by decide)) hi

theorem ptn_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (P.ptn i)).At (cellAddr 4 P.pp i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 4 (by decide)) hi

theorem w1_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c1) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.w1 i)).At (cellAddr 4 P.w1 i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 5 (by decide)) hi

theorem w2_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.w2 i)).At (cellAddr 4 P.w2 i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 6 (by decide)) hi

theorem w3_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c3) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.w3 i)).At (cellAddr 4 P.w3 i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 7 (by decide)) hi

theorem w4_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c4) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.w4 i)).At (cellAddr 4 P.w4 i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 8 (by decide)) hi

theorem vv_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (P.vv i)).At (cellAddr 8 P.pv i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 11 (by decide)) hi

theorem dv_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (P.dv i)).At (cellAddr 4 P.pd i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 12 (by decide)) hi

theorem ev_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.nde) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (P.ev i)).At (cellAddr 4 P.pe i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 13 (by decide)) hi

theorem fr_load (h : m =⋆ Body P s fr) {j : Nat} (hj : j < 6) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (fr j)).At (cellAddr 8 (P.r - 48#64) j)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 0 (by decide)) hj

theorem ret_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 P.ra.toBitVec.toInt).At P.r) ⋆ F :=
  ⟨_, body_get h 1 (by decide)⟩

theorem args_get (h : m =⋆ Body P s fr) : m =⋆ ArgCells P ⋆ rest P s fr 2 :=
  body_get h 2 (by decide)

theorem sn_get (h : m =⋆ Body P s fr) : m =⋆ SnPtrs P ⋆ rest P s fr 9 :=
  body_get h 9 (by decide)

theorem sg_get (h : m =⋆ Body P s fr) : m =⋆ SgFields P ⋆ rest P s fr 10 :=
  body_get h 10 (by decide)

/-! ### Stores -/

theorem w1_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c1) (v : Int) :
    m.storeInt (cellAddr 4 P.w1 i) 4 v =⋆ Body P { s with w1 := upd s.w1 i v } fr := by
  rw [body_focus _ _ _ 5 (by decide), rest_w1]
  exact Track3.Refine.CellsAt.store (body_get h 5 (by decide)) hi v

theorem w2_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c2) (v : Int) :
    m.storeInt (cellAddr 4 P.w2 i) 4 v =⋆ Body P { s with w2 := upd s.w2 i v } fr := by
  rw [body_focus _ _ _ 6 (by decide), rest_w2]
  exact Track3.Refine.CellsAt.store (body_get h 6 (by decide)) hi v

theorem w3_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c3) (v : Int) :
    m.storeInt (cellAddr 4 P.w3 i) 4 v =⋆ Body P { s with w3 := upd s.w3 i v } fr := by
  rw [body_focus _ _ _ 7 (by decide), rest_w3]
  exact Track3.Refine.CellsAt.store (body_get h 7 (by decide)) hi v

theorem w4_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.c4) (v : Int) :
    m.storeInt (cellAddr 4 P.w4 i) 4 v =⋆ Body P { s with w4 := upd s.w4 i v } fr := by
  rw [body_focus _ _ _ 8 (by decide), rest_w4]
  exact Track3.Refine.CellsAt.store (body_get h 8 (by decide)) hi v

theorem fr_store (h : m =⋆ Body P s fr) {j : Nat} (hj : j < 6) (v : Int) :
    m.storeInt (cellAddr 8 (P.r - 48#64) j) 8 v =⋆ Body P s (upd fr j v) := by
  rw [body_focus _ _ _ 0 (by decide), rest_fr _ _ fr]
  exact Track3.Refine.CellsAt.store (body_get h 0 (by decide)) hj v

end Focus

/-! ## The machine at a program point -/

/-- The six slots after the pushes hold `t`'s callee-saved registers (`r15` lowest). -/
structure FrFix (t : MachineData) (fr : Nat → Int) : Prop where
  r15 : fr 0 = t.regs.r15.toBitVec.toInt
  r14 : fr 1 = t.regs.r14.toBitVec.toInt
  r13 : fr 2 = t.regs.r13.toBitVec.toInt
  r12 : fr 3 = t.regs.r12.toBitVec.toInt
  rbp : fr 4 = t.regs.rbp.toBitVec.toInt
  rbx : fr 5 = t.regs.rbx.toBitVec.toInt

/-- Before the pushes (H, F, the guard's fast exit): `rsp` at the return address, `df` clear,
read-only memory unchanged, the callee-saved registers `t`'s, the body (any slot contents). -/
structure AtE (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = P.r
  df : d.df = false
  rom : d.rom = t.rom
  mem : d.dmem =⋆ Body P s fr
  saved : SavedRegs t d

/-- After the six pushes: `rsp` at `r - 48`, `df` clear, read-only memory unchanged, the body
holding `s` and `fr`, `fr` the saved registers. -/
structure At (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = P.r - 48#64
  df : d.df = false
  rom : d.rom = t.rom
  mem : d.dmem =⋆ Body P s fr
  fix : FrFix t fr

/-- After the `ret` (H, F, or the epilogue): at the return address with `rsp` above it, the
callee-saved registers restored, `eax = res`, the blocks holding `s` (the model's final
blocks: `HitsAt` needs `work3`'s contents), any slot contents. -/
structure Done (t : MachineData) (P : TP) (res : Nat) (s : St) (st : MachineState) : Prop where
  pc : st.pc = P.ra
  rsp : st.data.regs.rsp.toBitVec = P.r + 8#64
  df : st.data.df = false
  rom : st.data.rom = t.rom
  saved : SavedRegs t st.data
  rax : st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 res
  mem : ∃ fr, st.data.dmem =⋆ Body P s fr

/-! ## Register maps (design §5) -/

/-- The entry registers (G, H, the prologue): `rdi` g, `rsi` lab, `rdx` ptn, `ecx` level,
`r8d` tc_level, and the guard's `rax` = n. -/
structure MapE (P : TP) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = P.sg
  rsi : d.regs.rsi.toBitVec = P.pl
  rdx : d.regs.rdx.toBitVec = P.pp
  rcx : d.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  r8 : d.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.tcLevel
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 P.n

/-- `.Lsc_S`, `.Lsc_cell`, `.Lsc_fill`, `.Lsc_scanned`: `rdi` g, `rbp` lab, `r9` ptn, `esi`
level, `rcx` n, `r10` START, `r8` NNTCELL, `r13` FIRST, `r11` SIZE, `rax` i (or j), `r12`
nnt. -/
structure MapS (P : TP) (i nnt : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = P.sg
  rbp : d.regs.rbp.toBitVec = P.pl
  r9 : d.regs.r9.toBitVec = P.pp
  rsi : d.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 P.n
  r10 : d.regs.r10.toBitVec = P.w1
  r8 : d.regs.r8.toBitVec = P.w2
  r13 : d.regs.r13.toBitVec = P.w4
  r11 : d.regs.r11.toBitVec = P.w1 + BitVec.ofNat 64 (4 * P.h)
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 i
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 nnt

/-- `.Lsc_Z`: `rdi` g, `rcx` n, `r8` NNTCELL, `r9` HITS, `rax` x, `r12` nnt. -/
structure MapZ (P : TP) (x nnt : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = P.sg
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 P.n
  r8 : d.regs.r8.toBitVec = P.w2
  r9 : d.regs.r9.toBitVec = P.w3
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 x
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 nnt

/-- `.Lsc_C` (and every point of the cell body): `rdi` g, `rcx` n, `r8` NNTCELL, `r9` HITS,
`r10` STACK, `r12` nnt, `r13` i, `r14` maxcnt, `r15` best. -/
structure MapC (P : TP) (nnt i : Nat) (mx : Int) (best : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = P.sg
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 P.n
  r8 : d.regs.r8.toBitVec = P.w2
  r9 : d.regs.r9.toBitVec = P.w3
  r10 : d.regs.r10.toBitVec = P.w3 + BitVec.ofNat 64 (4 * P.h)
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 nnt
  r13 : d.regs.r13.toBitVec = BitVec.ofNat 64 i
  r14 : d.regs.r14.toBitVec = BitVec.ofInt 64 mx
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 best

/-- `.Lsc_N0` at edge index `p` with `t` neighbours left: `MapC`, `rsi` ep = e + 4 p, `rdx` t,
`rbx` hc = 0. -/
structure MapN0 (P : TP) (nnt i : Nat) (mx : Int) (best p t : Nat) (d : MachineData) : Prop where
  c : MapC P nnt i mx best d
  rsi : d.regs.rsi.toBitVec = P.pe + BitVec.ofNat 64 (4 * p)
  rdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 t
  rbx : d.regs.rbx.toBitVec = 0#64

/-- `.Lsc_N` (and `.Lsc_flush`) at edge index `p` with `t` neighbours left: `MapC`, `rsi` ep,
`rdx` t, `rbx` hc, `rbp` cur, `r11` run (zero-extended: `movl`/`incl` on `r11d`). -/
structure MapN (P : TP) (nnt i : Nat) (mx : Int) (best p t : Nat) (q : NS) (d : MachineData) :
    Prop where
  c : MapC P nnt i mx best d
  rsi : d.regs.rsi.toBitVec = P.pe + BitVec.ofNat 64 (4 * p)
  rdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 t
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 q.hc
  rbp : d.regs.rbp.toBitVec = BitVec.ofInt 64 q.cur
  r11 : d.regs.r11.toBitVec = BitVec.ofNat 64 q.run

/-- `.Lsc_K` at stack index `h`: `MapC`, `r11` SIZE, `rsi` h, `rbx` hc, `rbp` cnt. -/
structure MapK (P : TP) (nnt i : Nat) (mx : Int) (best h hc cnt : Nat) (d : MachineData) :
    Prop where
  c : MapC P nnt i mx best d
  r11 : d.regs.r11.toBitVec = P.w1 + BitVec.ofNat 64 (4 * P.h)
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 h
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 hc
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 cnt

end Track3.SpTargetcell
