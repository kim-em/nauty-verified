import Track4.Lift

/-!
# Procedure contracts in the process

`ProcSpec img entry ra Pre Post`: a procedure at `entry`, started under `Pre` (which includes
Kraken's `SysV.Call`, so the return address `ra` is on top of the stack), returns to `ra` in every
execution, without exiting, with `Post` relating the operating system and machine before and
after. Procedures that make no system call are proved in Kraken (`step1`) and lifted
(`ProcSpec.of_step1`); procedures that call `malloc`, `read` or `write` are proved at the process
level, composing their callees' contracts with `ProcSpec.call`.
-/

namespace Track4

/-- A procedure contract in the process. -/
def ProcSpec (img : Image) (entry ra : Int64) (Pre : OS → MachineData → Prop)
    (Post : OS → MachineData → OS → MachineData → Prop) : Prop :=
  ∀ os t, Pre os t →
    Eventually (Proc.step img) (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧ Post os t σ.os σ.m.data)
      ⟨⟨t, entry⟩, os, none⟩

/-- A Kraken contract of a procedure that makes no system call is a process contract that leaves
the operating system alone. -/
theorem ProcSpec.of_step1 {img : Image} {entry ra : Int64} {Pre : MachineData → Prop}
    {Post : MachineData → MachineData → Prop}
    (h : ∀ t, Pre t →
      Eventually (step1 img.exe) (fun st => st.pc = ra ∧ Post t st.data) ⟨t, entry⟩) :
    ProcSpec img entry ra (fun _ t => Pre t) (fun os t os' s => os' = os ∧ Post t s) :=
  fun _ t ht => lift (h t ht) fun _ ⟨hpc, hpost⟩ => .done _ ⟨rfl, hpc, rfl, hpost⟩

/-- Use a callee's contract: from its entry, every execution reaches its return address with its
postcondition, and the caller continues from there. -/
theorem ProcSpec.call {img : Image} {entry ra : Int64} {Pre : OS → MachineData → Prop}
    {Post : OS → MachineData → OS → MachineData → Prop} {P : Proc → Prop} {os : OS}
    {t : MachineData} (hspec : ProcSpec img entry ra Pre Post) (hpre : Pre os t)
    (k : ∀ os' s, Post os t os' s → Eventually (Proc.step img) P ⟨⟨s, ra⟩, os', none⟩) :
    Eventually (Proc.step img) P ⟨⟨t, entry⟩, os, none⟩ :=
  eventually_trans _ _ _ _ (hspec os t hpre) fun ⟨⟨s, pc⟩, os', exit⟩ ⟨hexit, hpc, hpost⟩ => by
    simp only at hexit hpc hpost
    subst hexit hpc
    exact k os' s hpost

end Track4
