import Track4.Sp.Fn.RefineSg.NtMid
import Track4.Sp.Fn.RefineSg.DistCPure

/-!
# `refine_sg`'s nontrivial pass, the cell loop (`SegNtCells`): program points

The loop `L40b2a0` (525-678) runs over the sorted touched starts `T` (`HITCELL`); turn `i` splits
the cell at `first = T[i]` (`last = cellend[first] + 1`) by the inlined
`splitCounts level first false b` (HexGraphIso), followed along
`NautyVerified.Proofs.Sparse.Refine.Count` (`splitCounts_split`, `minima_eq`, `finish_split`,
`tail`). In the loop: `r15 = lab`, `rbx = HITS`, `r12 = level`, `r11 = CELLSTART` (at the head
and the join), slot `0x30` = `ptn`, `0x18` = `HITCELL`, `0x40` = `ACTIVE`, `0x10` = `i`,
`0x74` = `T.size`, `0x08` = longcode (`NlM`).

* `NlH` (525): the loop head at `i`; `NlE` (674, `L40b4d8`): the join after turn `i`.
* `NtRunSeg` (525 → 614 or 674): `MASH(first)`, the first run (548-557), the three-way insertion
  (`L40b39b`, 569-613, 717-735); `NlM614` after it.
* `NtInsSeg` (614 → 674 or 998): `MASH(w1)`, `MASH(v2)`, the two leading fragments installed
  (615-672, 736-747, 982-997); one or two fragments end at 674, more go to `L40b9ad` (998, `NlT998`).
* `NtTailSeg` (998 → 674, in the process): `MASH(v3)`, `sortindirect(lab + v3, HITS, last - v3)`
  (1013), `v2` queued, the later fragments (`L40ba70` 1037-1103, run `L40baf8`, 1136-1139,
  1154-1164) and `bigpos` replaced by `first` (1104-1135, 1267-1273).
* `NtCellSeg`: one turn, 525 → 674 (`NtLCell.lean` proves it from the three).

The pure facts each piece gets are `NlPre`, `NlInsPre`, `NlTailPre` (derived in `NtLCell.lean`
from `Nontrivial.Fold`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash cleanup IsCell)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitCounts)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep install2 tail)

/-- The machine and memory hold the model state `b` in the cell loop (`T` the touched starts in
`HITCELL`). -/
structure NlM (t : MachineData) (P : RP) (T : Array Nat) (b : RefineSt P.n) (V : BV)
    (m : MachineData) : Prop where
  at_ : At t P V m
  rep : Rep P V b
  hits : ∀ v < P.n, V.w3 v = (b.hits[v]! : Int)
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 b.longcode
  lc : b.longcode < 2 ^ 31
  cells : ∀ i < T.size, V.w4 i = (T[i]! : Int)
  s74 : V.fr .s74 = (T.size : Int)
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.p4
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.pp
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  lab : m.regs.r15.toBitVec = P.pl
  hitsp : m.regs.rbx.toBitVec = P.p3
  level : m.regs.r12.toBitVec = BitVec.ofNat 64 P.level

/-- **The loop head `L40b2a0` (525)** at turn `i < T.size`: `r11 = CELLSTART`, slot `0x10 = i`. -/
structure NlH (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n) (V : BV)
    (m : MachineData) : Prop where
  cm : NlM t P T b V m
  r11 : m.regs.r11.toBitVec = P.p1
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  lt : i < T.size
  /-- `HITCELL[i]` is inside `work4` (`T.size ≤ n ≤ c4`). -/
  tn : T.size ≤ P.n

/-- **The join `L40b4d8` (674)** after turn `i` (`b` the state after the split). -/
structure NlE (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n) (V : BV)
    (m : MachineData) : Prop where
  cm : NlM t P T b V m
  r11 : m.regs.r11.toBitVec = P.p1
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i

/-- The model facts at the turn for the cell at `first` (from `Nontrivial.Fold`): a valid state,
the cell nontrivial with its end, its counts at most `n`; `qb`/`ncb`: room for the pushes and
the new cells (at most one per position of the cell). -/
structure NlPre (P : RP) (b : RefineSt P.n) (first : Nat) : Prop where
  valid : b.Valid P.level
  cell : IsCell b.ptn P.level first (b.cellend[first]! + 1 - first)
  lt : first < b.cellend[first]!
  en : b.cellend[first]! < P.n
  hk : ∀ q, first ≤ q → q ≤ b.cellend[first]! → b.hits[b.lab[q]!]! ≤ P.n
  qb : b.queue.size + (b.cellend[first]! + 1 - first) ≤ P.n + 1
  ncb : b.numcells + (b.cellend[first]! + 1 - first) ≤ 2 * P.n + 1

/-- The insertion's result from the first run's end `u` (`Count.minima_eq`). -/
abbrev nlMin {n : Nat} (b : RefineSt n) (first u last : Nat) : MinSt :=
  (List.range' u (last - u)).foldl (minStep b.hits first) (b.hits[b.lab[first]!]!, u, n + 2, u, b.lab)

/-- **After the insertion (`L40b3e1`, 614)**: the memory holds `mstate b first lab` (`lab` the
insertion's), `ecx = w1` (`rcx` zero-extended), `r14d = v2`, `r8 = v2`, `ebp = v3`,
`esi = last`, `r13d = last - 1`; slots `0x70` = `first`, `0x28` (low half) = `first + 1`,
`0x38` = `&lab[first]`, `0x78` = `CELLSTART`. -/
structure NlM614 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first last : Nat) (st : MinSt) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T (mstate b first st.2.2.2.2) V m
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  s38 : BitVec.ofInt 64 (V.fr .s38) = P.pl + BitVec.ofNat 64 (4 * first)
  s78 : BitVec.ofInt 64 (V.fr .s78) = P.p1
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - 1)
  rcx : m.regs.rcx.toBitVec = BitVec.ofNat 64 st.1
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.1
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 st.2.1
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.2.2.1

/-- **One turn's first part** (525-613, 717-735): from the head to the join (674) when the cell is
one run (the model is `b.hash first`), or to 614 after the insertion (`nlMin`). -/
def NtRunSeg : Prop :=
  ∀ [WellFormedLayout refineSgProg] (t : MachineData) (P : RP) (T : Array Nat) (i : Nat)
    (b : RefineSt P.n) (V : BV) (m : MachineData),
    Fixed t P → NlH t P T i b V m → NlPre P b T[i]! →
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧
          Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits T[i]! (b.cellend[T[i]!]! + 1) =
            b.cellend[T[i]!]! + 1 ∧
          NlE t P T i (b.hash T[i]!) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 614 1555) ∧
          ∃ u, Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits T[i]!
              (b.cellend[T[i]!]! + 1) = u ∧ u ≠ b.cellend[T[i]!]! + 1 ∧
            NlM614 t P T i b T[i]! (b.cellend[T[i]!]! + 1)
              (nlMin b T[i]! u (b.cellend[T[i]!]! + 1)) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 525⟩

/-- The model facts at 614 (the insertion's state `st`, cell `[first, last)`); `qb`/`ncb` as in
`NlPre`. -/
structure NlInsPre (P : RP) (b : RefineSt P.n) (first last : Nat) (st : MinSt) : Prop where
  fv2 : first < st.2.1
  v23 : st.2.1 < st.2.2.2.1
  v3l : st.2.2.2.1 ≤ last
  ln : last ≤ P.n
  w1 : st.1 ≤ P.n
  w2 : st.2.2.1 ≤ P.n
  labSz : st.2.2.2.2.size = P.n
  labLt : ∀ q < P.n, st.2.2.2.2[q]! < P.n
  csSz : b.cellstart.size = P.n
  ptnSz : b.ptn.size = P.n
  hitsSz : b.hits.size = P.n
  qe : ∀ i < b.queue.size, b.queue[i]! < P.n
  qb : b.queue.size + (last - first) ≤ P.n + 1
  ncb : b.numcells + (last - first) ≤ 2 * P.n + 1

/-- The state after the two leading fragments are installed (`Count.finish_split`). -/
abbrev nlIns {n : Nat} (level : Nat) (b : RefineSt n) (first : Nat) (st : MinSt) : RefineSt n :=
  install2 level first (((mstate b first st.2.2.2.2).hash st.1).hash st.2.1) st.2.1 st.2.2.2.1

/-- **At `L40b9ad` (998)**: the two leading fragments `[first, v2)`, `[v2, v3)` installed (the
memory holds `σ`), the cell `[first, last)` has more (`v3 < last`). `ebp = v3`, `r14d = v2`,
`esi = last`, `r13d = last - 1`, `r8d = nactive + 1`, `r9d = v2 - first`,
`rax = &ACTIVE[nactive]`, `r11 = CELLSTART`; slot `0x70` = `first`. -/
structure NlT998 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (σ : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T σ V m
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  r11 : m.regs.r11.toBitVec = P.p1
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - 1)
  r8 : m.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (σ.queue.size + 1)
  r9 : m.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first)
  rax : m.regs.rax.toBitVec = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size)

/-- **The install** (614-672, 736-747, 982-997): `MASH(w1)`, `MASH(v2)`; one fragment
(`last = v2`) or two (`last = v3`, one of them queued) to the join; else the two leading
fragments installed and on to 998. -/
def NtInsSeg : Prop :=
  ∀ [WellFormedLayout refineSgProg] (t : MachineData) (P : RP) (T : Array Nat) (i : Nat)
    (b : RefineSt P.n) (first last : Nat) (st : MinSt) (V : BV) (m : MachineData),
    Fixed t P → NlM614 t P T i b first last st V m → NlInsPre P b first last st →
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧
          (last = st.2.1 ∨ last = st.2.2.2.1) ∧
          NlE t P T i (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first last false
            (mstate b first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 998 1555) ∧
          last ≠ st.2.1 ∧ last ≠ st.2.2.2.1 ∧
          NlT998 t P T i (nlIns P.level b first st) first st.2.1 st.2.2.2.1 last V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 614⟩

/-- The model facts at 998. `qb`: room in `ACTIVE` for `v2` and one start per later fragment;
`ncb`: room in `*numcells` for one cell per later fragment. -/
structure NlTailPre (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) : Prop where
  fv2 : first < v2
  v23 : v2 < v3
  v3l : v3 < last
  ln : last ≤ P.n
  labSz : σ.lab.size = P.n
  labLt : ∀ q < P.n, σ.lab[q]! < P.n
  hitsSz : σ.hits.size = P.n
  csSz : σ.cellstart.size = P.n
  ptnSz : σ.ptn.size = P.n
  qe : ∀ i < σ.queue.size, σ.queue[i]! < P.n
  qb : σ.queue.size + 1 + (last - v3) ≤ P.n
  ncb : σ.numcells + (last - v3) ≤ 2 * P.n

/-- **The tail of a cell with more than two fragments** (998-1139, 1154-1164, 1267-1273):
`MASH(v3)`, `sortindirect` on `lab[v3..last)` keyed by `HITS` (1013), `v2` queued, the later
fragments split off (`fragLit`), `bigpos` replaced by `first`; to the join (674). In the
process. -/
def NtTailSeg : Prop :=
  SortindirectSpec →
  ∀ (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (σ : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (os : OS) (Q : Proc → Prop),
    Fixed t P → NlT998 t P T i σ first v2 v3 last V m → NlTailPre P σ first v2 v3 last →
    (∀ V' m', NlE t P T i (tail P.level first last false σ v2 v3) V' m' →
      Eventually (Proc.step sparseImage) Q ⟨⟨m', sA 674⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 998⟩, os, none⟩

/-- **One turn of the cell loop** (525 → 674): `splitCounts level T[i] false b`. -/
def NtCellSeg : Prop :=
  SortindirectSpec →
  ∀ (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n) (V : BV)
    (m : MachineData) (os : OS) (Q : Proc → Prop),
    Fixed t P → NlH t P T i b V m → NlPre P b T[i]! →
    (∀ V' m', NlE t P T i (splitCounts P.level T[i]! false b) V' m' →
      Eventually (Proc.step sparseImage) Q ⟨⟨m', sA 674⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 525⟩, os, none⟩

end Track4.Sp.Fn.RefineSg
