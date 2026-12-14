import Track4.Sp.Fn.T3Targetcell.Body

/-!
# The fast path (composition, agent SC)

`SegFast'`: `SegFast` with the model's inputs (`Inputs`, see `Body.lean`). `segFast'_of`
composes SegH, SegHno, SegF, SegPro and `SegBody'`.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

section
variable [WellFormedLayout t3sProg]

/-- **The fast path** (`kH` to the `ret`), with the model's inputs. -/
def SegFast' : Prop :=
  ∀ {n : Nat} (G : Hex.SparseGraph n) (labv ptnv : Array Nat) (level : Nat)
    (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (res : Int) (s' : St),
    Inputs G labv ptnv level P.par →
    Fx P → AtE t P s fr d → MapE P d → run P.par s = some (res, s') →
    Eventually (step1 t3sProg.toExecutable) (Done t P res s') ⟨d, tA kH⟩

theorem segFast'_of (hH : SegH) (hHno : SegHno) (hF : SegF) (hPro : SegPro)
    (hBody : SegBody') : SegFast' := by
  intro n G labv ptnv level t P s fr d res s' hIn hfx hat hmap hrun
  refine eventually_trans _ _ _ _ (hH t P s fr d hfx hat hmap) ?_
  rintro ⟨d1, pc1⟩ (⟨hok, hdone⟩ | ⟨hok, hpc, hat1, hmap1⟩)
  · simp only [run, hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact .done _ hdone
  obtain rfl : pc1 = tA kHno := hpc
  refine eventually_trans _ _ _ _ (hHno t P s fr d1 hfx hat1 hmap1) ?_
  rintro ⟨d2, pc2⟩ (⟨hlt, hpc, hat2, hmap2, hr9⟩ | ⟨hle, hpc, hat2, hmap2⟩)
  · obtain rfl : pc2 = tA kF := hpc
    have hgt : P.par.level > P.par.tcLevel := by
      simp only [TP.par_level, TP.par_tcLevel]; omega
    simp only [run, hok, hgt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, TP.par_n] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact hF t P s fr d2 P.n 0 hfx hat2 hmap2 (by rw [hr9]) (Nat.zero_le _) (by omega)
  obtain rfl : pc2 = tA kB := hpc
  refine eventually_trans _ _ _ _ (hPro t P s fr d2 hfx hat2 hmap2) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc, fr3, hat3, hmap3⟩
  obtain rfl : pc3 = tA kS := hpc
  exact hBody G labv ptnv level t P s fr3 d3 res s' hIn hfx hat3 hmap3 hok hle hrun

end

end Track3.SpTargetcell
