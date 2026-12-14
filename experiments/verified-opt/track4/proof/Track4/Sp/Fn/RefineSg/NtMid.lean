import Track4.Sp.Fn.RefineSg.NtCPure

/-!
# `refine_sg`'s nontrivial pass: the interface between the count phase and the cell loop

`NtMid` is the state at `L40b288` (directive 519), after the count scan (443-509), the hit count
and `sortints(HITCELL, hitcells)` (510-518, 1147-1153), when `hitcells ≥ 1`. The model state is
`ntS = countState g (withScrX st W) split` (HexGraphIso's state after the count phase, hashed with
the number of touched cells); `HITS` holds its `hits`, `HITCELL` the sorted touched starts `ntT`,
slot `0x74` their number, slot `0x08` its longcode. `splitNontrivial_eq` reduces the pass to the
fold of `splitCounts` over `ntT` from `ntS`; `Fold.initial` starts that fold.

`SegNtCells` is the cell loop's segment (519 → 683); `nt_front` (`NtFront.lean`) proves the
count phase (443 → 519, or 518 → 683 when no cell is touched) and `segNontrivial_of` composes them.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

/-- The count phase's result `(marks, hits, touched)` on `withScrX st W`. -/
abbrev ntC (P : RP) (st : RefineSt P.n) (W : Nat → Int) (split : Nat) : CS :=
  countPhase P.g (withScrX st W) split

/-- The model state at the cell loop's start. -/
abbrev ntS (P : RP) (st : RefineSt P.n) (W : Nat → Int) (split : Nat) : RefineSt P.n :=
  countState P.g (withScrX st W) split

/-- The touched cell starts, sorted (`HITCELL[0, hitcells)` after `sortints`). -/
abbrev ntT (P : RP) (st : RefineSt P.n) (W : Nat → Int) (split : Nat) : Array Nat :=
  Hex.GraphIso.Nauty.Sparse.sortCells (ntC P st W split).2.2

/-- **The cell loop's entry `L40b288`** (519), `hitcells ≥ 1`. `st` is the pass's entry state
(`PassIn`), `W` the `HITS` the pass found (`withScrX st W`). Registers: `r15 = lab`, `r12 = ptn`,
`r11d = level` (`LoopRegs`), `r14 = work1` (`CELLSTART`), `rbx = work3` (`HITS`); slot `0x18` =
`work4` (`HITCELL`), slot `0x40` = `work2` (`ACTIVE`). -/
structure NtMid (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V (ntS P st W split)
  sti : StI P st
  lt : split < P.n
  nontriv : P.level < st.ptn[split]!
  /-- `split` is a cell start (`PassIn.start`). -/
  start : split = 0 ∨ st.ptn[split - 1]! ≤ P.level
  hits : ∀ v < P.n, V.w3 v = ((ntS P st W split).hits[v]! : Int)
  cells : ∀ i < (ntT P st W split).size, V.w4 i = ((ntT P st W split)[i]! : Int)
  pos : 0 < (ntT P st W split).size
  s74 : V.fr .s74 = ((ntT P st W split).size : Int)
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 (ntS P st W split).longcode
  regs : LoopRegs P s
  r14 : s.regs.r14.toBitVec = P.p1
  rbx : s.regs.rbx.toBitVec = P.p3
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.p4
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2

/-- **The cell loop** (519-682, 717-747, 982-1139, 1154-1164, 1267-1273): from `NtMid` to
`PassEnd` at 683 with `splitNontrivial` (the fold of `splitCounts` over `ntT` from `ntS`). -/
def SegNtCells (SortindirectSpec : Prop) : Prop :=
  SortindirectSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) (V : BV)
    (s : MachineData) (os : OS) (Q : Proc → Prop),
    Fixed t P → NtMid t P st split W V s →
    (∀ V' s', PassEnd t P (Hex.GraphIso.Nauty.Sparse.splitNontrivial P.g P.level split
        (withScrX st W)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 519⟩, os, none⟩

/-- The pass from the touched starts: the fold of `splitCounts` from `ntS`. -/
theorem ntS_split (P : RP) (st : RefineSt P.n) (W : Nat → Int) (split : Nat) :
    Hex.GraphIso.Nauty.Sparse.splitNontrivial P.g P.level split (withScrX st W) =
      (ntT P st W split).toList.foldl (fun t first => Hex.GraphIso.Nauty.Sparse.splitCounts P.level first false t)
        (ntS P st W split) :=
  splitNontrivial_eq _ _ _ _

end Track4.Sp.Fn.RefineSg
