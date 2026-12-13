import NautyVerified.Proofs.Refine.Arr
import NautyVerified.Proofs.Refine.CellList
import NautyVerified.Proofs.Alloc.Global
import NautyVerified.Logic.PtrArith

/-!
# Each cell's end, kept in `bucket`'s upper half

`refine` allocates `bucket` with `2n + 2` ints and keeps, at `posp = bucket + (n + 2)`,
the last position `posp[c]` of the cell starting at `c` (`PospOk`). The count part of
`bucket` is `[0, n + 2)`, so the two halves are disjoint.
-/

namespace NautyVerified.Proofs.Refine

variable {ge : CompCert4Lean.Cfrontend.Clight.genv} [E : NautyVerified.Program.NautyEnv ge]
set_option linter.unusedSectionVars false

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc

/-- `posp`'s offset in `bucket`'s block: element `n + 2`. -/
abbrev pospOfs (n : Nat) : ptrofs := ptrTo 0 4 (n + 2)

theorem pospOfs_base {n : Nat} (hn : n < 1073741824) :
    intOfZ (Ptrofs.unsigned (pospOfs n)) = 4 * ((n + 2 : Nat) : Int) := by
  rw [unsigned_ptrTo (by omega) (by omega)]; omega

/-- Every cell start `c < n` of `ptn` has its end at `e c`. -/
def PospOk (e : Nat → Nat) (ptn : Array Nat) (level n : Nat) : Prop :=
  ∀ c < n, CellList.Start ptn level c → CellList.IsEnd ptn level c (e c)

/-- The upper part of an `int` array from element `k`, as an array of its own. -/
theorem _root_.NautyVerified.Logic.ArrayAt.upper {m : mem} {b : block} {bv : Nat → val} {cap k n : Nat}
    (h : ArrayAt m .Mint32 b 0 bv cap) (hk : k + n ≤ cap) :
    ArrayAt m .Mint32 b (4 * (k : Int)) (fun j => bv (k + j)) n := by
  have hel : ∀ j : Nat, elemOfs .Mint32 (4 * (k : Int)) j = elemOfs .Mint32 0 (k + j) := fun j => by
    have h4 : csize .Mint32 = 4 := rfl
    simp only [elemOfs, h4]; congr 1; push_cast; omega
  have h4 : csize .Mint32 = 4 := rfl
  refine ⟨by omega, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := h.fits; rw [h4] at this ⊢; omega
  · rw [hel]; exact h.load _ (by omega)
  · rw [hel]; exact h.writable _ (by omega)

/-- Two descriptions of the same upper part agree. -/
theorem _root_.NautyVerified.Logic.ArrayAt.upper_eq {m : mem} {b : block} {bv pv : Nat → val} {cap k n j : Nat}
    (h : ArrayAt m .Mint32 b 0 bv cap) (hp : ArrayAt m .Mint32 b (4 * (k : Int)) pv n)
    (hj : j < n) (hk : k + n ≤ cap) : bv (k + j) = pv j := by
  have h1 := (h.upper hk).load j hj
  have h2 := hp.load j hj
  rw [h1] at h2
  exact Option.some.inj h2

/-- `bucket + (n + 2)`. -/
theorem eval_pospE {e : env} {le : temp_env} {m : mem} {b : block} {n : Nat}
    (hge : PTree.get dense.id.«naugraph:bucket» e = none) {bg : block}
    (hg : Genv.find_symbol ge.genv_genv dense.id.«naugraph:bucket» = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr b Ptrofs.zero))
    (hn : PTree.get dense.id.n le = some (.Vint (ir n))) (hnl : n < 1073741824) :
    Exec.evalExpr ge e le m pospE = some (.Vptr b (pospOfs n)) := by
  simp only [pospE, tv, Exec.evalExpr, Exec.lvalOfVar, hge, hg, hn]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, Mptr_eq,
    show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp, ir_add]
  have := add_ptrTo Ptrofs.zero (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) (n + 2) (by omega)
  rw [show ((n : Int) + 2) = ((n + 2 : Nat) : Int) by push_cast; rfl, this]
  rfl

end NautyVerified.Proofs.Refine
