import Track4.Sparse.Program
import Track4.Sparse.All
import Track4.Contract
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `free`

`free(p)` (`freestanding.c`) does nothing: gcc compiles it to `ret` (chunk 8, `0x401e70`). Its
contract keeps every memory byte, read-only memory, and the caller's frame `R`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

namespace Free

/-- `free` for any layout of its chunk: `ret`. -/
theorem free_spec [WellFormedLayout chunk008] (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (hcall : SysV.Call 0 R ra t) :
    Eventually (step1 chunk008.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 R ra t st.data ∧ st.data.dmem = t.dmem ∧
        st.data.rom = t.rom)
      ⟨t, chunk008.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  sym =>
  kstep
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl, rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hm (Int.toBytes_length _ _)

end Free

/-- `free`'s entry in the sparse image. -/
noncomputable def sparseFree : Int64 := sparseProg.toExecutable.addrOf 993

/-- **`free` in the sparse image.** It makes no system call, leaves the operating system alone,
and changes no memory byte. -/
theorem sparse_free_spec (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseFree ra
      (fun _ t => SysV.Call 0 R ra t)
      (fun os t os' s => os' = os ∧ SysV.Ret 0 R ra t s ∧ s.dmem = t.dmem ∧ s.rom = t.rom) := by
  refine ProcSpec.of_step1 fun t h => ?_
  rw [sparseImage_exe, sparseFree, ← show (letI := chunk008_WF;
    chunk008.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 993 from chunk008_addrOf 0
    (by omega)]
  exact chunk008_eventually (@Free.free_spec chunk008_WF R ra t h)

end Track4.Sp.Fn
