import Track4.Fn.Nextelement
import Track4.Dense.All
import Track4.Contract

/-!
# `nextelement` in the dense image

The chunk proof `chunk027_spec`, transferred to the whole dense program and lifted to the
process: a `ProcSpec` at `nextelement`'s address in `denseImage`.
-/

namespace Track4.Fn

open Kraken (WellFormedLayout)
open Kraken.X64
open Std.ExtHashMap
open NautyVerified.Proofs.Nextelement Track4.Dense

/-- `nextelement`'s entry in the dense image. -/
noncomputable def denseNextelement : Int64 := denseProg.toExecutable.addrOf 4832

/-- `nextelement` in the dense image. It makes no system call and leaves the operating system
alone. -/
theorem dense_nextelement_spec (ws : Nat → BitVec 64) (m : Nat) (pos : Int) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseNextelement ra
      (fun _ t => SysV.Call 0 (WordsAt p ws m ⋆ R) ra t ∧ t.regs.rdi.toBitVec = p ∧
        t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m ∧
        t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos ∧
        1 ≤ m ∧ 64 * m < 2 ^ 31 ∧ -1 ≤ pos ∧ pos < 64 * m)
      (fun os t os' s => os' = os ∧ SysV.Ret 0 (WordsAt p ws m ⋆ R) ra t s ∧
        NextSpec ws m pos (s.regs.rax.toBitVec.setWidth 32).toInt ∧ s.dmem = t.dmem) := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  rw [denseImage_exe, denseNextelement, ← show (letI := chunk027_WF;
    chunk027.toExecutable.addrOf 0) = denseProg.toExecutable.addrOf 4832 from chunk027_addrOf 0
    (by omega)]
  exact chunk027_eventually (@chunk027_spec chunk027_WF ws m pos p R ra t h1 h2 h3 h4 h5 h6 h7 h8)

end Track4.Fn
