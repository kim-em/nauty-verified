import Track4.Sp.Fn.SortFrame
import Track4.Sp.Fn.Sortints.PartAll
import Track4.Sp.Fn.SortintsProg
import Track4.Sparse.All
import Track4.Fn.Nextelement
import NautyVerified.Spec.SparseInts
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `sortints` (top level)

`sortints(x, n)` (nausparse.c, sorttemplates.c `SORT_OF_SORT = 1`). The machine computes
HexGraphIso's `Sort.indirect X Yid start len` with the identity keys `Yid` (entries are
`int`-range naturals), and `NautyVerified.Spec.SortC.indirect_ident` turns that into
`SortintsC`'s `sortCells` post (`post_of_indirect`).

Proved here: the `n ≤ 1` path (`cmp $1, %esi; jle; ret`, `small_spec`), the `n ≥ 2` path
(`big_spec`, from the block contracts of `Sortints/*.lean` via `big_of_blocks`, then
`post_of_indirect`) and the wiring to `chunk045`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortints

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Hex.GraphIso.Nauty.Sparse (sortCells)

/-! ## The model -/

-- `Yid`, `yid_get` and the block contracts are in `Sortints/Inv.lean`.

/-- `SortintsC`'s post from the indirect sort with identity keys. -/
theorem post_of_indirect (X : Array Nat) (start len : Nat) (hb : start + len ≤ X.size)
    (hx : ∀ i, start ≤ i → i < start + len → X[i]! < 2 ^ 31) :
    let Z := Hex.GraphIso.Nauty.Sparse.Sort.indirect X Yid start len
    Z.size = X.size ∧ Z.extract start (start + len) = sortCells (X.extract start (start + len)) ∧
      ∀ q, q < start ∨ start + len ≤ q → Z[q]! = X[q]! :=
  ⟨Hex.GraphIso.Nauty.Sparse.Sort.indirect_size X Yid start len,
    NautyVerified.Spec.SortC.indirect_ident X Yid start len (2 ^ 31) hb (fun i hi => yid_get hi) hx,
    fun q hq => Hex.GraphIso.Nauty.Sparse.Sort.indirect_outside X Yid start len q hb hq⟩

/-- A segment of length at most one is already sorted. -/
theorem post_small (X : Array Nat) (start len : Nat) (hl : len ≤ 1) :
    X.extract start (start + len) = sortCells (X.extract start (start + len)) := by
  rw [Hex.GraphIso.Nauty.Sparse.sortCells_eq_fast]
  unfold Hex.GraphIso.Nauty.Sparse.sortCellsFast
  have : (X.extract start (start + len)).size ≤ 1 := by simp; omega
  split <;> simp_all <;> omega

/-! ## Executions -/

/-- Returned to `ra` with the post of `SortintsC` for `Z`. -/
def Done (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64) (st : MachineState) : Prop :=
  st.pc = ra ∧ ∃ Z : Array Nat, Z.size = X.size ∧
    Z.extract start (start + len) = sortCells (X.extract start (start + len)) ∧
    (∀ q, q < start ∨ start + len ≤ q → Z[q]! = X[q]!) ∧
    SysV.Ret sortD (CellsAt 4 p (arrInt Z) X.size ⋆ R) ra t st.data

section Blocks
variable [WellFormedLayout sortintsProg]

/-- `n ≤ 1`: `cmp $1, %esi; jle L40866a; … L40866a: ret`. -/
theorem small_spec (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64)
    (hcall : SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ R) ra t)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 len) (hl : len ≤ 1) :
    Eventually (step1 sortintsProg.toExecutable) (Done t p X start len R ra)
      ⟨t, sortintsProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 len - 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrsi]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  simp only [ofNat32_toNat, hrsi]
  have h01 : len = 0 ∨ len = 1 := by omega
  rw [if_pos (by rcases h01 with rfl | rfl <;> decide)]
  sym => kstep 0; kstep 1; tactic =>
  refine .done _ ⟨?_, X, rfl, post_small X start len hl, fun _ _ => rfl, ?_, hdf, ?_, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Owned.intro hm (Int.toBytes_length _ _)

/-- The `n ≥ 2` path: the work-stack loop of partitions and insertion sorts. -/
theorem big_spec (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64)
    (hcall : SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start))
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 len)
    (hb : start + len ≤ X.size) (hl31 : len < 2 ^ 31)
    (hx : ∀ i, start ≤ i → i < start + len → X[i]! < 2 ^ 31)
    (hp4 : 4 ≤ p.toNat) (hp : p.toNat + 4 * X.size ≤ 2 ^ 47) (hl : 2 ≤ len) :
    Eventually (step1 sortintsProg.toExecutable) (Done t p X start len R ra)
      ⟨t, sortintsProg.toExecutable.addrOf 0⟩ := by
  let P : Par := ⟨t, p, X, start, len, R, ra⟩
  have hok : P.Ok := ⟨hb, hl31, hx, hp4, hp⟩
  refine eventually_weaken _ _ _ _ ?_ (big_of_blocks P (entry_b P hok) (next_b P hok) (pop_b P hok)
    (ins_b P hok) (part_b P hok) hcall hrdi hrsi hl)
  rintro st ⟨hpc, hret⟩
  obtain ⟨h1, h2, h3⟩ := post_of_indirect X start len hb hx
  exact ⟨hpc, _, h1, h2, h3, hret⟩

theorem prog_spec (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64)
    (hcall : SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start))
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 len)
    (hb : start + len ≤ X.size) (hl31 : len < 2 ^ 31)
    (hx : ∀ i, start ≤ i → i < start + len → X[i]! < 2 ^ 31)
    (hp4 : 4 ≤ p.toNat) (hp : p.toNat + 4 * X.size ≤ 2 ^ 47) :
    Eventually (step1 sortintsProg.toExecutable) (Done t p X start len R ra)
      ⟨t, sortintsProg.toExecutable.addrOf 0⟩ := by
  by_cases hl : len ≤ 1
  · exact small_spec t p X start len R ra hcall hrsi hl
  · exact big_spec t p X start len R ra hcall hrdi hrsi hb hl31 hx hp4 hp (by omega)

end Blocks

theorem prog_spec_of_eq : ∀ (q : Program), q = sortintsProg → ∀ [WellFormedLayout q]
    (t : MachineData) (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64),
    SysV.Call sortD (CellsAt 4 p (arrInt X) X.size ⋆ R) ra t →
    t.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * start) →
    t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 len →
    start + len ≤ X.size → len < 2 ^ 31 →
    (∀ i, start ≤ i → i < start + len → X[i]! < 2 ^ 31) →
    4 ≤ p.toNat → p.toNat + 4 * X.size ≤ 2 ^ 47 →
    Eventually (step1 q.toExecutable) (Done t p X start len R ra) ⟨t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ t p X start len R ra h1 h2 h3 h4 h5 h6 h7 h8
  exact prog_spec t p X start len R ra h1 h2 h3 h4 h5 h6 h7 h8

theorem entry_eq : Int64.ofInt sortintsA = sparseProg.toExecutable.addrOf 7821 := by
  rw [← chunk045_addrOf 0 (by omega), Kraken.Executable.addrOf_zero]
  show _ = chunk045_WF.start
  rw [chunk045_start]; decide

/-- **`sortints` meets `SortintsC`**. -/
theorem sortints_spec (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64) :
    SortintsC (Int64.ofInt sortintsA) p X start len R ra := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  rw [sparseImage_exe, entry_eq, ← show (letI := chunk045_WF;
    chunk045.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 7821 from chunk045_addrOf 0
    (by omega)]
  exact chunk045_eventually
    (@prog_spec_of_eq chunk045 chunk045_eq chunk045_WF t p X start len R ra h1 h2 h3 h4 h5 h6 h7 h8)

end Track4.Sp.Fn.Sortints
