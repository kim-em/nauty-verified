import CellsStep
import BsPrograms

/-!
# Stepping `bestcell_sg_core`

The program `bsProgram` is decoded from the linked ELF. Every theorem holds for every
well-formed layout of it. The `kstep` set-up and the normalization tactics `knorm`, `kfin`
and `khide` are those of `CellsStep`; this module only fixes the program.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

abbrev bs := bsProgram

/-- Execution of the routine from instruction `pc`. -/
abbrev At [Kraken.WellFormedLayout bs] (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 bs.toExecutable) P ⟨s, bs.toExecutable.addrOf pc⟩

/-- The state after a block: the next instruction and the exact machine data. -/
def Post [Kraken.WellFormedLayout bs] (K : Nat) (r : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (st : MachineState) : Prop :=
  st.pc = bs.toExecutable.addrOf K ∧ st.data.regs = r ∧ st.data.zmms = z ∧ st.data.dmem = m ∧
    st.data.df = df

variable [Kraken.WellFormedLayout bs]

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

end NautyVerified.Hybrid.BsAsm
