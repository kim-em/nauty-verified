import Track4.Sp.Fn.SortFrame
import Track4.Sp.Fn.Sortindirect.Inv
import Track4.Sp.Fn.Sortindirect.Entry
import Track4.Sp.Fn.Sortindirect.PartAll
import Track4.Sp.Fn.SortindirectProg
import Track4.Sparse.All
import Track4.Fn.Nextelement
import NautyVerified.Spec.SparseInts
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `sortindirect` (top level)

`sortindirect(x, y, n)` (nausparse.c, sorttemplates.c `SORT_OF_SORT = 3`): the machine computes
HexGraphIso's `Sort.indirect X Y start len`, with the keys `y[x[i]]` loaded from `Y`.

Proved here: the `n ≤ 1` path (`cmp $1, %edx; jle; ret`, `small_spec`), the `n ≥ 2` path
(`big_spec`, from the block contracts of `Sortindirect/*.lean` via `big_of_blocks`) and the
wiring to `chunk044`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Hex.GraphIso.Nauty.Sparse (sortCells)

/-! ## The model -/

/-- A segment of length at most one is left alone. -/
theorem indirect_small (X Y : Array Nat) (start len : Nat) (hl : len ≤ 1) :
    Hex.GraphIso.Nauty.Sparse.Sort.indirect X Y start len = X := by
  rw [NautyVerified.Spec.SortC.indirect_eq, show 2 * len + 1 = 2 * len + 1 from rfl,
    if_neg (by omega)]
  simp [NautyVerified.Spec.SortC.iterF, NautyVerified.Spec.SortC.bodyS]

/-! ## Executions -/

-- `Done` is in `Sortindirect/Inv.lean`.

section Blocks
variable [WellFormedLayout sortindirectProg]

/-- `n ≤ 1`: `cmp $1, %esi; jle L40866a; … L40866a: ret`. -/
theorem small_spec (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (q : BitVec 64) (Y : Array Nat) (R : Mem 64 → Prop) (ra : Int64)
    (hcall : SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ (CellsAt 4 q (arrInt Y) Y.size ⋆ R)) ra t)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 len) (hl : len ≤ 1) :
    Eventually (step1 sortindirectProg.toExecutable) (Done t p X start len q Y R ra)
      ⟨t, sortindirectProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 len - 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  simp only [ofNat32_toNat, hrdx]
  have h01 : len = 0 ∨ len = 1 := by omega
  rw [if_pos (by rcases h01 with rfl | rfl <;> decide)]
  sym => kstep 0; kstep 1; tactic =>
  refine .done _ ?_
  unfold Done
  rw [indirect_small X Y start len hl]
  refine ⟨?_, ?_, hdf, ?_, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Owned.intro hm (Int.toBytes_length _ _)

/-- The `n ≥ 2` path: the work-stack loop of partitions and insertion sorts. -/
theorem big_spec (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (q : BitVec 64) (Y : Array Nat) (R : Mem 64 → Prop) (ra : Int64)
    (hcall : SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ (CellsAt 4 q (arrInt Y) Y.size ⋆ R)) ra t)
    (hrdi : t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start))
    (hrsi : t.regs.rsi.toBitVec = q) (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 len)
    (hb : start + len ≤ X.size) (hl31 : len < 2 ^ 31)
    (hx : ∀ i, start ≤ i → i < start + len → X[i]! < Y.size)
    (hY : Y.size ≤ 2 ^ 31) (hy : ∀ v < Y.size, Y[v]! < 2 ^ 31)
    (hp4 : 4 ≤ p.toNat) (hp : p.toNat + 4 * X.size ≤ 2 ^ 47) (hq : q.toNat + 4 * Y.size ≤ 2 ^ 47) (hl : 2 ≤ len) :
    Eventually (step1 sortindirectProg.toExecutable) (Done t p X start len q Y R ra)
      ⟨t, sortindirectProg.toExecutable.addrOf 0⟩ := by
  let P : Par := ⟨t, p, X, start, len, q, Y, R, ra⟩
  have hok : P.Ok := ⟨hb, hl31, hx, hY, hy, hp4, hp, hq⟩
  exact big_of_blocks P (entry_b P hok) (next_b P hok) (pop_b P hok) (ins_b P hok)
    (Part.part_b P hok) hcall hrdi hrsi hrdx hl

theorem prog_spec (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (q : BitVec 64) (Y : Array Nat) (R : Mem 64 → Prop) (ra : Int64)
    (hcall : SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ (CellsAt 4 q (arrInt Y) Y.size ⋆ R)) ra t)
    (hrdi : t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start))
    (hrsi : t.regs.rsi.toBitVec = q) (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 len)
    (hb : start + len ≤ X.size) (hl31 : len < 2 ^ 31)
    (hx : ∀ i, start ≤ i → i < start + len → X[i]! < Y.size)
    (hY : Y.size ≤ 2 ^ 31) (hy : ∀ v < Y.size, Y[v]! < 2 ^ 31)
    (hp4 : 4 ≤ p.toNat) (hp : p.toNat + 4 * X.size ≤ 2 ^ 47) (hq : q.toNat + 4 * Y.size ≤ 2 ^ 47) :
    Eventually (step1 sortindirectProg.toExecutable) (Done t p X start len q Y R ra)
      ⟨t, sortindirectProg.toExecutable.addrOf 0⟩ := by
  by_cases hl : len ≤ 1
  · exact small_spec t p X start len q Y R ra hcall hrdx hl
  · exact big_spec t p X start len q Y R ra hcall hrdi hrsi hrdx hb hl31 hx hY hy hp4 hp hq (by omega)

end Blocks

theorem prog_spec_of_eq : ∀ (P : Program), P = sortindirectProg → ∀ [WellFormedLayout P]
    (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (q : BitVec 64) (Y : Array Nat) (R : Mem 64 → Prop) (ra : Int64),
    SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ (CellsAt 4 q (arrInt Y) Y.size ⋆ R)) ra t →
    t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start) → t.regs.rsi.toBitVec = q →
    t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 len →
    start + len ≤ X.size → len < 2 ^ 31 →
    (∀ i, start ≤ i → i < start + len → X[i]! < Y.size) →
    Y.size ≤ 2 ^ 31 → (∀ v < Y.size, Y[v]! < 2 ^ 31) →
    4 ≤ p.toNat → p.toNat + 4 * X.size ≤ 2 ^ 47 → q.toNat + 4 * Y.size ≤ 2 ^ 47 →
    Eventually (step1 P.toExecutable) (Done t p X start len q Y R ra) ⟨t, P.toExecutable.addrOf 0⟩ := by
  intro P hP
  subst hP
  intro _ t p X start len q Y R ra h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact prog_spec t p X start len q Y R ra h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

theorem entry_eq : Int64.ofInt sortindirectA = sparseProg.toExecutable.addrOf 7286 := by
  rw [← chunk044_addrOf 0 (by omega), Kraken.Executable.addrOf_zero]
  show _ = chunk044_WF.start
  rw [chunk044_start]; decide

/-- **`sortindirect` meets `SortindirectC`**. -/
theorem sortindirect_spec (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (q : BitVec 64) (Y : Array Nat) (R : Mem 64 → Prop) (ra : Int64) :
    SortindirectC (Int64.ofInt sortindirectA) p X start len q Y R ra := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => ?_
  rw [sparseImage_exe, entry_eq, ← show (letI := chunk044_WF;
    chunk044.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 7286 from chunk044_addrOf 0
    (by omega)]
  exact chunk044_eventually
    (@prog_spec_of_eq chunk044 chunk044_eq chunk044_WF t p X start len q Y R ra h1 h2 h3 h4 h5 h6 h7 h8
      h9 h10 h11 h12)

end Track4.Sp.Fn.Sortindirect
