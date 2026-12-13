import Track4.Fn.Harness.MainA
import Track4.Fn.NvRead

/-!
# `main` (chunk 0): callee addresses, the two hypotheses, and short call glue

* `c0_*`: each `call` of chunk 0 lands on its callee's entry in `denseProg`.
* `NvWriteContract`: the statement of `dense_nv_write_spec` (Fn/NvWrite.lean), with
  `denseNvWrite` unfolded; `NautyHyp`: `nautyContract` for every argument.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top

/-- `dense_nv_write_spec`'s statement (Fn/NvWrite.lean), `denseNvWrite` unfolded. -/
def NvWriteContract : Prop :=
  ∀ (x : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64),
    ProcSpec denseImage (denseProg.toExecutable.addrOf 258) ra
      (fun os t => SysV.Call 40 (OutState os.out O ⋆ R) ra t ∧ RomOk t ∧
        t.regs.rdi.toBitVec = BitVec.ofInt 64 x ∧ -2 ^ 63 ≤ x ∧ x < 2 ^ 63)
      (fun os t os' s => os'.stdin = os.stdin ∧
        SysV.Ret 40 (OutState os'.out (O ++ decimal x ++ [10]) ⋆ R) ra t s ∧ s.rom = t.rom ∧
        SameKeys t.dmem s.dmem)

/-- `nauty()`'s contract for every argument (`densenauty`'s `hnauty`). -/
def NautyHyp : Prop :=
  ∀ {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp po sb pc ws : BitVec 64) (capD M : Nat) (outf : Int) (O : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64), nautyContract G g gw pl pp po sb pc ws capD M outf O R ra

section Addr
attribute [local instance] chunk000_layout

set_option maxRecDepth 100000

theorem c0_read8 : chunk000.toExecutable.addrOf 8 + 1626 = denseNvRead := by
  rw [denseNvRead, ← chunk003_addrOf' 0 (by decide)]; decide
theorem c0_read55 : chunk000.toExecutable.addrOf 55 + 1435 = denseNvRead := by
  rw [denseNvRead, ← chunk003_addrOf' 0 (by decide)]; decide
theorem c0_read65 : chunk000.toExecutable.addrOf 65 + 1399 = denseNvRead := by
  rw [denseNvRead, ← chunk003_addrOf' 0 (by decide)]; decide
theorem c0_read92 : chunk000.toExecutable.addrOf 92 + 1299 = denseNvRead := by
  rw [denseNvRead, ← chunk003_addrOf' 0 (by decide)]; decide
theorem c0_read95 : chunk000.toExecutable.addrOf 95 + 1288 = denseNvRead := by
  rw [denseNvRead, ← chunk003_addrOf' 0 (by decide)]; decide

theorem c0_z22 : chunk000.toExecutable.addrOf 22 + 4050 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide
theorem c0_z25 : chunk000.toExecutable.addrOf 25 + 4039 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide
theorem c0_z28 : chunk000.toExecutable.addrOf 28 + 4028 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide
theorem c0_z31 : chunk000.toExecutable.addrOf 31 + 4017 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide
theorem c0_z39 : chunk000.toExecutable.addrOf 39 + 3977 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide
theorem c0_z43 : chunk000.toExecutable.addrOf 43 + 3963 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

theorem c0_memset76 : chunk000.toExecutable.addrOf 76 + 2013 = denseMemset := by
  rw [denseMemset, ← chunk004_addrOf' 0 (by decide)]; decide

theorem c0_dn184 : chunk000.toExecutable.addrOf 184 + 33834 = denseDensenauty := by
  rw [denseDensenauty, ← chunk053_addrOf' 0 (by decide)]; decide

theorem w258 : (letI := chunk002_layout; chunk002.toExecutable.addrOf 0) =
    denseProg.toExecutable.addrOf 258 := chunk002_addrOf' 0 (by decide)

theorem c0_w187 : chunk000.toExecutable.addrOf 187 + 268 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w194 : chunk000.toExecutable.addrOf 194 + 244 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w198 : chunk000.toExecutable.addrOf 198 + 229 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w206 : chunk000.toExecutable.addrOf 206 + 196 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w210 : chunk000.toExecutable.addrOf 210 + 181 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w219 : chunk000.toExecutable.addrOf 219 + 148 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w223 : chunk000.toExecutable.addrOf 223 + 133 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w225 : chunk000.toExecutable.addrOf 225 + 123 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w227 : chunk000.toExecutable.addrOf 227 + 113 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w229 : chunk000.toExecutable.addrOf 229 + 103 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w231 : chunk000.toExecutable.addrOf 231 + 93 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w233 : chunk000.toExecutable.addrOf 233 + 83 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w235 : chunk000.toExecutable.addrOf 235 + 70 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w237 : chunk000.toExecutable.addrOf 237 + 57 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide
theorem c0_w239 : chunk000.toExecutable.addrOf 239 + 47 = denseProg.toExecutable.addrOf 258 := by
  rw [← w258]; decide

theorem c0_main : chunk000.toExecutable.addrOf 0 = denseMain := by
  rw [denseMain]; exact chunk000_addrOf' 0 (by decide)

theorem c0_k (k : Nat) (hk : k ≤ 253) :
    chunk000.toExecutable.addrOf k = denseProg.toExecutable.addrOf k := by
  rw [chunk000_addrOf' k hk, Nat.zero_add]

end Addr

end Track4.Fn.Harness.Main
