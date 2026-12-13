import Track4.Sp.Fn.Search.Firstpath.Alloc

/-!
# `firstpathnode0`: segments and calls in the process

* `run020`: a `chunk020` segment (its own layout) in the sparse process, keeping `Tabs`.
* `zalloc1_target`, `zalloc2_target`: the `call`s at `0x403578` and `0x403596` reach
  `nauty_zalloc`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse

/-- **A `chunk020` segment in the process, keeping `Tabs`.** -/
theorem run020 {Q : MachineState → Prop} {G : Proc → Prop} {m : MachineState} {os : OS}
    (h : letI := chunk020_layout; Eventually (step1 chunk020.toExecutable) Q m)
    (hs : Tabs m.data)
    (hQ : ∀ m', Q m' → Tabs m'.data → Eventually (Proc.step sparseImage) G ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨m, os, none⟩ := by
  have h0 := lift (img := sparseImage) (P := fun σ => σ.exit = none ∧ σ.os = os ∧ Q σ.m)
    (by rw [sparseImage_exe]; exact chunk020_eventually' h) fun m' hm' => .done _ ⟨rfl, rfl, hm'⟩
  obtain ⟨t1, t2, t3, t4⟩ := hs
  have h1 := eventually_romInv sparse_revMask_inRom (eventually_romInv sparse_sparseBit_inRom
    (eventually_romInv sparse_nautilBit_inRom (eventually_romInv sparse_nautyBit_inRom h0 t1) t2)
      t3) t4
  refine eventually_trans _ _ _ _ h1 fun ⟨m', os', e⟩ ⟨⟨⟨⟨⟨he, hos, hq⟩, r1⟩, r2⟩, r3⟩, r4⟩ => ?_
  simp only at he hos hq r1 r2 r3 r4
  subst he hos
  exact hQ m' hq ⟨r1, r2, r3, r4⟩

section targets
set_option maxRecDepth 100000

/-- The return address of the first `call nauty_zalloc` (index 360). -/
noncomputable abbrev zret1 : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 360)

/-- The return address of the second `call nauty_zalloc` (index 366). -/
noncomputable abbrev zret2 : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 366)

theorem zalloc1_target : zret1 + -5389 = Fn.sparseNautyZalloc := by
  rw [Fn.sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]
  decide +kernel

theorem zalloc2_target : zret2 + -5419 = Fn.sparseNautyZalloc := by
  rw [Fn.sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Sp.Search.Firstpath
