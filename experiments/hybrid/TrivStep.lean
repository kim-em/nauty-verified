import CellsStep
import TrivPrograms

/-!
# Stepping `refine_trivial`

The program `trivProgram` is decoded from the linked ELF (see `check.sh`). Every
theorem holds for every well-formed layout of it. The `kstep` set-up (AVX moves,
loads of known values, mapped stores) and the normalization tactics `knorm`,
`kfin` and `khide` are those of `CellsStep`; this module only fixes the program.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

abbrev triv := trivProgram

/-- Execution of the routine from instruction `pc`. -/
abbrev At [Kraken.WellFormedLayout triv] (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 triv.toExecutable) P ⟨s, triv.toExecutable.addrOf pc⟩

/-- The state after a block: the next instruction and the exact machine data. -/
def Post [Kraken.WellFormedLayout triv] (K : Nat) (r : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (st : MachineState) : Prop :=
  st.pc = triv.toExecutable.addrOf K ∧ st.data.regs = r ∧ st.data.zmms = z ∧ st.data.dmem = m ∧
    st.data.df = df

variable [Kraken.WellFormedLayout triv]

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

end NautyVerified.Hybrid.TrivAsm
