import CellsStep
import BcPrograms

/-!
# Stepping `bestcell_core`

The program `bcProgram` is decoded from the linked ELF. Every theorem holds for every
well-formed layout of it. The `kstep` set-up and the normalization tactics `knorm`, `kfin`
and `khide` are those of `CellsStep`; this module only fixes the program.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

abbrev bc := bcProgram

/-- Execution of the routine from instruction `pc`. -/
abbrev At [Kraken.WellFormedLayout bc] (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 bc.toExecutable) P ⟨s, bc.toExecutable.addrOf pc⟩

/-- The state after a block: the next instruction and the exact machine data. -/
def Post [Kraken.WellFormedLayout bc] (K : Nat) (r : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (st : MachineState) : Prop :=
  st.pc = bc.toExecutable.addrOf K ∧ st.data.regs = r ∧ st.data.zmms = z ∧ st.data.dmem = m ∧
    st.data.df = df

variable [Kraken.WellFormedLayout bc]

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

/-- Hide the status flags behind a variable, so that `kstep` does not evaluate them. -/
theorem hide_flags {P : MachineState → Prop} {r : Reg64s} {z : RegZmms}
    {st : StatusFlags} {df : Bool} {m : DataMem} {pc : _root_.Int64}
    (h : ∀ S : StatusFlags, S = st → Eventually (step1 bc.toExecutable) P
      ⟨{regs := r, zmms := z, status := S, df := df, dmem := m}, pc⟩) :
    Eventually (step1 bc.toExecutable) P ⟨{regs := r, zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  h st rfl

end NautyVerified.Hybrid.BcAsm
