import Track4.Sp.Fn.Doref.Frame

/-!
# `doref`: call targets and `RomInv` composition

* `dorefFree_target`, `dorefZalloc_target`: the `call`s at `0x4077e7` and `0x4074c0` reach `free`
  and `nauty_zalloc`.
* `lift_romInv`: run a Kraken segment in the process, keeping `RomInv` for the continuation.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.Doref

open Track4.Sparse

/-- The return address of `call free` (index 241). -/
noncomputable abbrev freeRet : Int64 := (letI := chunk042_layout; chunk042.toExecutable.addrOf 241)

/-- The return address of `call nauty_zalloc` (index 29). -/
noncomputable abbrev zallocRet : Int64 := (letI := chunk042_layout; chunk042.toExecutable.addrOf 29)

/-- The return address of `call *refproc` (index 76). -/
noncomputable abbrev refRet : Int64 := (letI := chunk042_layout; chunk042.toExecutable.addrOf 76)

theorem dorefFree_target : freeRet + -22908 = sparseFree := by
  rw [sparseFree, ← chunk008_addrOf' 0 (by decide)]
  decide +kernel

theorem dorefZalloc_target : zallocRet + -21589 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]
  decide +kernel

/-- **A Kraken segment in the process, keeping `RomInv`.** -/
theorem lift_romInv {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat} (hb : InRom r b n)
    {Q : MachineState → Prop} {P : Proc → Prop} {m : MachineState} {os : OS}
    (h : Eventually (step1 img.exe) Q m) (hs : RomInv r b n m.data)
    (hQ : ∀ m', Q m' → RomInv r b n m'.data → Eventually (Proc.step img) P ⟨m', os, none⟩) :
    Eventually (Proc.step img) P ⟨m, os, none⟩ := by
  have h1 := eventually_romInv hb
    (lift (P := fun σ => σ.exit = none ∧ σ.os = os ∧ Q σ.m) h fun m' hm' => .done _ ⟨rfl, rfl, hm'⟩)
    hs
  refine eventually_trans _ _ _ _ h1 fun ⟨m', os', e⟩ ⟨⟨he, hos, hq⟩, hr⟩ => ?_
  simp only at he hos hq hr
  subst he hos
  exact hQ m' hq hr

/-- **A call in the process, keeping `RomInv`.** -/
theorem call_romInv {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat} (hb : InRom r b n)
    {entry ra : Int64} {Pre : OS → MachineData → Prop}
    {Post : OS → MachineData → OS → MachineData → Prop} {P : Proc → Prop} {os : OS}
    {t : MachineData} (hspec : ProcSpec img entry ra Pre Post) (hpre : Pre os t)
    (hs : RomInv r b n t)
    (k : ∀ os' s, Post os t os' s → RomInv r b n s →
      Eventually (Proc.step img) P ⟨⟨s, ra⟩, os', none⟩) :
    Eventually (Proc.step img) P ⟨⟨t, entry⟩, os, none⟩ :=
  ProcSpec.call (ProcSpec.romInv hspec hb) ⟨hpre, hs⟩ fun os' s ⟨hp, hr⟩ => k os' s hp hr

end Track4.Sp.Fn.Doref
