import Track4.Sp.Fn.RefineSg.StartC
import Track4.Sp.Fn.T3Cs.Glue

/-!
# `refine_sg`'s start (directives 116-195, 1210-1238): `SegStart`

The active scan and `CELLSTART` (since sparse iteration 9's filler CS, in `t3s_cs`:
`T3Cs.Glue.cs_run`, entered by the retargeted `call` at 136), then either the empty-queue exit
(`StartA.sc_clean`, to the epilogue at 705) or the distance guard (`StartC.g_175`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)

theorem segStart : SegStart := by
  intro t P lab ptn active numcells V s os Q hF hO hR hS st kE kH kD
  have hnc : numcells < 2 ^ 31 := by have := hR.ncle; have := hR.nlt; omega
  refine Track4.Sp.Fn.T3Cs.cs_run hF hO hnc hR ?_ ?_
  · intro V1 s1 hCl hrom hq
    refine pro_lift (xfer (fun A m => m.pc = A 705 ∧
        EpiIn t P V1 (Hex.GraphIso.Nauty.cleanup numcells) m.data) 1210 (by omega) s1
      fun {_} _ => sc_clean t P lab ptn active numcells V1 s1 hCl hnc) hrom ?_
    rintro ⟨s2, pc⟩ ⟨hpc, hE⟩ _
    obtain rfl : pc = _ := hpc
    refine kE V1 s2 (by simp only [st]; rw [sti_queue, hq]; rfl) hE ?_
    exact ⟨by simp only [st]; rw [sti_lab]; exact hCl.sv.lab,
      by simp only [st]; rw [sti_ptn]; exact hCl.sv.ptn,
      by simp only [st]; rw [sti_numcells]; exact hCl.sv.nc,
      by simp only [st]; rw [sti_active]; exact hCl.sv.act, hCl.sv.marks⟩
  · intro V2 s1 q h175 hrom hq hq0 hqn
    refine pro_lift (xfer (GOut t P ptn numcells st) 175 (by omega) s1
      fun {_} hA => g_175 t P lab ptn active numcells V2 q s1 hA hF hR hS hq hq0 hqn h175)
      hrom ?_
    rintro ⟨s2, pc⟩ hG _
    rcases hG with ⟨hpc, hg, V2, hH⟩ | ⟨hpc, hg, V2, hD⟩
    · obtain rfl : pc = _ := hpc
      exact kH V2 s2 hg hH
    · obtain rfl : pc = _ := hpc
      exact kD V2 s2 hg hD

end Track4.Sp.Fn.RefineSg
