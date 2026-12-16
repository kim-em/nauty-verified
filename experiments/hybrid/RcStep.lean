import CellsStep
import RcPrograms

/-!
# Stepping `refine_core`

The program `rcProgram` (`refine_core` with its callees, `RcCompose`) is decoded from the linked ELF. Every theorem holds for every
well-formed layout of it. The `kstep` set-up and the normalization tactics `knorm`, `kfin`
and `khide` are those of `CellsStep`; this module only fixes the program.
-/

namespace NautyVerified.Hybrid.RcAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

abbrev rc := rcProgram

/-- Execution of the routine from instruction `pc`. -/
abbrev At [Kraken.WellFormedLayout rc] (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 rc.toExecutable) P ⟨s, rc.toExecutable.addrOf pc⟩

/-- The state after a block: the next instruction and the exact machine data. -/
def Post [Kraken.WellFormedLayout rc] (K : Nat) (r : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (st : MachineState) : Prop :=
  st.pc = rc.toExecutable.addrOf K ∧ st.data.regs = r ∧ st.data.zmms = z ∧ st.data.dmem = m ∧
    st.data.df = df

/-! The 32-byte zeroing stores `vmovdqu %ymm0, (base,index)`: the operand reads and the
store (`storeAvxMapped`, the counterpart of `CellsAsm.storeMapped`). -/

attribute [kstep] AvxRegOrMem.interp MachineData.setAvx

@[kspec] theorem storeAvxMapped (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (v : w.type) (ret : MachineData → Effects) (mapped : (Mem.loadInt s.dmem addr w.bytes).isSome) :
    s.storeAvx addr v ret false = Kraken.require_access .require_write_access addr (UInt64.ofNat w.bytes)
      (fun _ => ret {s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt}) := by
  obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp mapped
  simp only [MachineData.storeAvx, read, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

variable [Kraken.WellFormedLayout rc]

/-- Sequencing a block with what follows it. -/
theorem At.seq {pc K : Nat} {s : MachineData} {r : Reg64s} {z : RegZmms} {m : DataMem} {df : Bool}
    {P : MachineState → Prop} (h1 : At pc s (Post K r z m df))
    (h2 : ∀ d : MachineData, d.regs = r → d.zmms = z → d.dmem = m → d.df = df → At K d P) :
    At pc s P := by
  unfold At at *
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc'⟩ ⟨hpc, hr, hz, hm, hdf⟩
  simp only at hpc hr hz hm hdf
  subst hpc
  exact h2 d hr hz hm hdf

end NautyVerified.Hybrid.RcAsm
