import Track4.Sp.Fn.RefineSg.DistH
import NautyVerified.Proofs.Sparse.Refine.Count.Model

/-!
# `refine_sg`'s distance split, one nontrivial cell (`CellSeg`): program points

The cell at `first` (`last = cellend[first] + 1`) is split by the inlined
`splitCounts level first true s` (HexGraphIso), followed piece by piece along
`NautyVerified.Proofs.Sparse.Refine.Count` (`splitCounts_split`, `minima_eq`, `finish_split`,
`tail`):

* `R255`: the first run's head `L40ae4f` (255), run `[first, v2)` so far (238-258, 249-254);
  exits to 224 (`v1 := v2`, the whole cell is one run) or past 258 (a different key).
* `MH`: the three-way insertion's head `L40aecc` (291) at `j` with state `st` (`minStep`);
  `MS`: its join `L40aeb4` (285) after the step at `j`; `M1292`: after the loop (1292).
* `T1371`: after the two leading fragments are installed (`install2`), when the cell has more
  (`L40bf50`, the `sortindirect` call). From there `TailSeg` (1371-1525) runs
  `tail level first last true σ v2 v3` back to the head 226.

In every state the memory holds a model state (`DM`): `s.hash first` with the insertion's
current `lab` in the loops, `install2 …` at 1371.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash cleanup)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitCounts DistanceState)

/-- The C's value of the model's second key: `NAUTY_INFINITY` (`0x77359402`) for the model's
cap `n + 2`. -/
def cw (n w : Nat) : Nat := if w = n + 2 then 2000000002 else w

/-- The insertion's state `(w1, v2, w2, v3, lab)` (`Count.minStep`). -/
abbrev MinSt := Nat × Nat × Nat × Nat × Array Nat

/-- The model state in the insertion loop: `s.hash first` with the current `lab`. -/
abbrev mstate {n : Nat} (s : RefineSt n) (first : Nat) (lab : Array Nat) : RefineSt n :=
  { s.hash first with lab := lab }

/-- **The first run's head `L40ae4f` (255)**: `[first, v2)` is one run of key `w1 =
HITS[lab[first]]`; `rax = 4 v2`, `ebx = v2`, `edx = ptn[v2 - 1]`, `esi = w1`, `r10 = ptn - 4`,
`r11 = &lab[first]`; slot `0x08` holds `MASH(longcode, first)` (`DM` of `s.hash first`). -/
structure R255 (t : MachineData) (P : RP) (s : RefineSt P.n) (first v2 : Nat) (V : BV)
    (m : MachineData) : Prop where
  dm : DM t P (s.hash first) V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 (4 * v2)
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rdx : m.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 s.ptn[v2 - 1]!
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 s.hits[s.lab[first]!]!
  r10 : m.regs.r10.toBitVec = P.pp - 4#64
  r11 : m.regs.r11.toBitVec = P.pl + BitVec.ofNat 64 (4 * first)
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)

/-- The registers and slots of the insertion loop that hold `(w1, v2, w2, v3)` and the cell
start: `esi = w1`, `ebp = v2` (and `rdx = v2` at the head), `r9d = cw w2`, `ebx = v3`,
`r11 = &lab[first]`, slots `0x28` (low half), `0x38` = `first + 1`, `0x40` (low half) =
`first`. -/
structure MRegs (P : RP) (first : Nat) (st : MinSt) (V : BV) (m : MachineData) : Prop where
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 st.1
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.1
  r9 : m.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n st.2.2.1)
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.2.2.1
  r11 : m.regs.r11.toBitVec = P.pl + BitVec.ofNat 64 (4 * first)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  s38 : BitVec.ofInt 64 (V.fr .s38) = BitVec.ofNat 64 (first + 1)
  s40 : BitVec.ofInt 32 (V.fr .s40) = BitVec.ofNat 32 first

/-- **The insertion's head `L40aecc` (291)** at `j` with state `st`: `rax = j`, `rdx = v2`. -/
structure MH (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) : Prop where
  dm : DM t P (mstate s first st.2.2.2.2) V m
  regs : MRegs P first st V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 j
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 st.2.1

/-- **The insertion's join `L40aeb4` (285)** after the step at `j` (`st` already stepped):
`rax = r14d = j`, slot `0x10` (low half) = `j`. -/
structure MS (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) : Prop where
  dm : DM t P (mstate s first st.2.2.2.2) V m
  regs : MRegs P first st V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 j
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 st.2.1
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 j
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 j

/-- **After the insertion (1292)**, the last step at `last - 1`: `rax = r14d = last`, slot `0x10`
(low half) = `last - 1`. -/
structure M1292 (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat) (st : MinSt)
    (V : BV) (m : MachineData) : Prop where
  dm : DM t P (mstate s first st.2.2.2.2) V m
  regs : MRegs P first st V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 last
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 st.2.1
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 (last - 1)

/-- **At `L40bf50` (1371)**: the two leading fragments `[first, v2)`, `[v2, v3)` are installed
(the memory holds `σ = install2 …`), the cell `[first, last)` has more (`v3 < last`).
`r13d = first`, `ebp = v2`, `ebx = v3`, `r14d = last`, `r11d = v2 - first`,
`r10 = &ACTIVE[nactive]`, `eax = nactive + 1` (slot `0x24` still `nactive`), slot `0x10`
(low half) = `last - 1`. -/
structure T1371 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) : Prop where
  dm : DM t P σ V m
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  r11 : m.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first)
  r10 : m.regs.r10.toBitVec = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size)
  rax : m.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (σ.queue.size + 1)
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 (last - 1)

/-- The model facts in force at 1371. `qfin`: the queue after the whole split fits (it is valid,
`dist_qle`), so every push of the tail is below `n ≤ c2`. -/
structure TailPre (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) : Prop where
  fv2 : first < v2
  v23 : v2 < v3
  v3l : v3 < last
  ln : last ≤ P.n
  labSz : σ.lab.size = P.n
  labLt : ∀ q < P.n, σ.lab[q]! < P.n
  hitsSz : σ.hits.size = P.n
  hitsLe : ∀ v < P.n, σ.hits[v]! ≤ P.n
  csSz : σ.cellstart.size = P.n
  ptnSz : σ.ptn.size = P.n
  qe : ∀ i < σ.queue.size, σ.queue[i]! < P.n
  qfin : (NautyVerified.Proofs.Sparse.Refine.Count.tail P.level first last true σ v2 v3).queue.size
    ≤ P.n

/-- **The tail of a cell with more than two fragments** (1371-1525): `sortindirect` on
`lab[v3..last)` keyed by `HITS` (1382), `v2` queued, the later fragments split off
(`fragLit`, loop `L40bfee` 1411-1473 with the run `L40c085`), and `bigpos` replaced by `first`
(1474-1506); back to 226 with `r13d = last`. In the process. -/
def TailSeg : Prop :=
  SortindirectSpec →
  ∀ (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) (os : OS) (Q : Proc → Prop),
    Fixed t P → T1371 t P σ first v2 v3 last V m → TailPre P σ first v2 v3 last →
    (∀ V' m', DM t P (NautyVerified.Proofs.Sparse.Refine.Count.tail P.level first last true σ v2 v3)
        V' m' →
      m'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last →
      Eventually (Proc.step sparseImage) Q ⟨⟨m', sA 226⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 1371⟩, os, none⟩

/-- The model facts in force at 1292 (the insertion's state `st`, cell `[first, last)`). `qfin`:
the queue after the whole split fits. -/
structure InstPre (P : RP) (s : RefineSt P.n) (first last : Nat) (st : MinSt) : Prop where
  fv2 : first < st.2.1
  v23 : st.2.1 < st.2.2.2.1
  v3l : st.2.2.2.1 ≤ last
  ln : last ≤ P.n
  w2 : st.2.2.1 ≤ P.n
  labSz : st.2.2.2.2.size = P.n
  labLt : ∀ q < P.n, st.2.2.2.2[q]! < P.n
  csSz : s.cellstart.size = P.n
  ptnSz : s.ptn.size = P.n
  qe : ∀ i < s.queue.size, s.queue[i]! < P.n
  qfin : (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first last true
    (mstate s first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1).queue.size ≤ P.n

/-- **The install** (1292-1366, 1527-1542): `MASH(w2)`, `MASH(v2)`, then (`finish_split`) back to
226 with `v1 := last` when the cell is one fragment (`last = v2`) or two (`last = v3`, the smaller
queued), else the two leading fragments installed (`install2`) and on to 1371 (`T1371`). -/
def InstSeg : Prop :=
  ∀ [WellFormedLayout refineSgProg] (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat)
    (st : MinSt) (V : BV) (m : MachineData),
    AddrOk (fun j => refineSgProg.toExecutable.addrOf j) →
    Fixed t P → M1292 t P s first last st V m → InstPre P s first last st →
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧
          (last = st.2.1 ∨ last = st.2.2.2.1) ∧
          DM t P (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first last true
            (mstate s first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1) V' m'.data ∧
          m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1371 1555) ∧
          last ≠ st.2.1 ∧ last ≠ st.2.2.2.1 ∧
          T1371 t P (NautyVerified.Proofs.Sparse.Refine.Count.install2 P.level first
            (((mstate s first st.2.2.2.2).hash st.2.2.1).hash st.2.1) st.2.1 st.2.2.2.1)
            first st.2.1 st.2.2.2.1 last V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1292⟩

end Track4.Sp.Fn.RefineSg
