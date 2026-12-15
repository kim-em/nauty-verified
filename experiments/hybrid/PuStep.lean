import CellsStep
import PuPrograms

/-!
# Stepping `nv_put_core`

The program `puProgram` is decoded from the linked ELF. Every theorem holds for every
well-formed layout of it. The `kstep` set-up and the normalization tactics `knorm`, `kfin`
and `khide` are those of `CellsStep`; this module only fixes the program (as `IaStep`).
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

abbrev pu := puProgram

/-- Execution of the routine from instruction `pc`. -/
abbrev At [Kraken.WellFormedLayout pu] (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 pu.toExecutable) P ⟨s, pu.toExecutable.addrOf pc⟩

/-- The state after a block: the next instruction and the exact machine data. -/
def Post [Kraken.WellFormedLayout pu] (K : Nat) (r : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (st : MachineState) : Prop :=
  st.pc = pu.toExecutable.addrOf K ∧ st.data.regs = r ∧ st.data.zmms = z ∧ st.data.dmem = m ∧
    st.data.df = df

variable [Kraken.WellFormedLayout pu]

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
    (h : ∀ S : StatusFlags, S = st → Eventually (step1 pu.toExecutable) P
      ⟨{regs := r, zmms := z, status := S, df := df, dmem := m}, pc⟩) :
    Eventually (step1 pu.toExecutable) P ⟨{regs := r, zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  h st rfl

/-- Close a block at a literal state: only the pc and the registers are left to show. Stated
    for variables, so that the kernel never compares the literal state with the entry state
    (`rfl` on `st.data.df = s.df` can make it unfold `Nat.add`/`Nat.mul` on a large literal in
    a register value, for `lea 0x1000000` or `k * 2^32`, into deep recursion). -/
theorem done_post {K : Nat} {r r' : Reg64s} {z : RegZmms} {m : DataMem} {df : Bool} {st : StatusFlags}
    {pc : _root_.Int64} (hpc : pc = pu.toExecutable.addrOf K) (hr : r' = r) :
    Eventually (step1 pu.toExecutable) (Post K r z m df)
      ⟨{regs := r', zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  Eventually.done _ ⟨hpc, hr, rfl, rfl, rfl⟩

/-- `done_post` for the return. -/
theorem done_ret {ra : _root_.Int64} {r r' : Reg64s} {z : RegZmms} {m : DataMem} {df : Bool}
    {st : StatusFlags} {pc : _root_.Int64} (hpc : pc = ra) (hr : r' = r) :
    Eventually (step1 pu.toExecutable)
      (fun u => u.pc = ra ∧ u.data.regs = r ∧ u.data.dmem = m ∧ u.data.df = df)
      ⟨{regs := r', zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  Eventually.done _ ⟨hpc, hr, rfl, rfl⟩

/-- `kfin` through `done_post`. -/
macro "kfin'" : tactic => `(tactic| (
  refine done_post rfl ?_ <;>
  (try simp only [Reg64s.mk.injEq, RegZmms.mk.injEq, true_and, and_true]) <;>
  (try and_intros) <;> (try apply uint64_ext) <;> (try simp only [UInt64.toBitVec_ofBitVec]) <;>
  (try rw [BitVec.ofNat_add]) <;> (try bv_omega)))

end NautyVerified.Hybrid.PuAsm
