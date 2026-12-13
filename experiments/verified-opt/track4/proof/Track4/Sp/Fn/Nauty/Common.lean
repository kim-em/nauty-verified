import Track4.Sp.Fn.Nauty.Freedyn

/-!
# Shared lemmas for the `nauty()` family (`DYNFREE`, `free` calls)

`free` is `ret` (`Free.free_spec`): a `call free` returns at once, popping its return address
and leaving every byte of memory alone. `free_call` states this once for any return address and
frame, in the sparse program, in the form the `DYNFREE` segments use.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

namespace NautyCommon

/-- `free`'s entry, as the chunk-008 layout names it. -/
noncomputable abbrev freeEntry : Int64 := (letI := chunk008_layout; chunk008.toExecutable.addrOf 0)

/-- **A `call free`**, from `free`'s entry with the return address `r` pushed at `sp`: it returns to
`r` with `sp + 8`, the callee-saved registers and the frame `F` intact (the return-address cell
becomes `Owned`). -/
theorem free_call (r : Int64) (sp : BitVec 64) (F : Mem 64 → Prop) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = sp) (hal : sp.toNat % 16 = 8) (hdf : s.df = false)
    (hm : s.dmem =⋆ RetCell r sp ⋆ F) :
    Eventually (step1 sparseProg.toExecutable)
      (fun st => st.pc = r ∧ st.data.regs.rsp.toBitVec = sp + 8 ∧ st.data.df = false ∧
        SavedRegs s st.data ∧ (st.data.dmem =⋆ Owned 8 sp ⋆ F))
      ⟨s, freeEntry⟩ := by
  have hc : SysV.Call 0 F r s := by
    refine ⟨?_, hdf, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hrsp]; exact hal
    · simp only [Reserve, Owned.zero, emp_sep]; rw [hrsp]; exact hm
  refine eventually_weaken _ _ _ _ ?_ (chunk008_eventually'
    (@Free.free_spec chunk008_layout F r s hc))
  rintro st ⟨hpc, ⟨hrsp', hdf', hsv', hm'⟩, -, -⟩
  refine ⟨hpc, by rw [hrsp', hrsp], hdf', hsv', ?_⟩
  simp only [Reserve, Owned.zero, emp_sep] at hm'
  rw [hrsp] at hm'; exact hm'

/-- `SavedRegs` composes. -/
theorem savedRegs_trans {t s u : MachineData} (h1 : SavedRegs t s) (h2 : SavedRegs s u) :
    SavedRegs t u := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-- Sixteen owned bytes are two adjacent eight-byte halves. -/
theorem owned16 (a : BitVec 64) : Owned 16 a = Owned 8 a ⋆ Owned 8 (a + 8#64) :=
  Owned.split 8 8 a (by decide)

end NautyCommon

end Track4.Sp.Fn
