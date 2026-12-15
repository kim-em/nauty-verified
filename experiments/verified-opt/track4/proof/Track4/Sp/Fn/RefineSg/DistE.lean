import Track4.Sp.Fn.RefineSg.DistEC
import Track4.Sp.Fn.RefineSg.DistLoop

/-!
# `EntrySeg`: the distance split's entry (196-223) in the process

`de_196` (196-211, `DELELEMENT(active, ACTIVE[0])`, `distvals`' arguments), `de_dv` (the
`distvals` call, `DistvalsSpec`), `de_212` (212-223: `nactive = 0`, the loop's registers) to
`L40adf0` (229) with `LH (distanceStart g st) 0`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)

/-- **`EntrySeg`**. -/
theorem entrySeg : EntrySeg := by
  intro hDV t P st V s os Q hF hD k
  have hlq : st.lab[st.queue[0]!]! < P.n :=
    Hex.GraphIso.Nauty.Sparse.perm_bound hD.sti.valid.lab
      (pk_queue_lt hD.sti (by rw [hD.q1]; omega))
  refine pro_lift (xfer (fun A m => m.pc = A 212 + 17114 ∧
      EK t P st V s.regs.r11.toBitVec.toInt (A 212) m.data) 196 (by omega) s
    fun {_} hA => de_196 t P st V s hA hF hD) hD.at_.mach.rom ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hK⟩ hrom1
  obtain rfl : pc1 = _ := hpc1
  rw [show ((fun j => sA (min j 1555)) 212 + 17114 : Int64) = Int64.ofInt Track4.Sp.Fn.t3sDistvalsA
    from tD211]
  refine de_dv hDV hF hK hlq hrom1 fun w4 s2 hR => ?_
  refine pro_lift (xfer (fun A m => m.pc = A 229 ∧ ∃ V',
      LH t P (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st) 0 V' m.data) 212
    (by omega) s2 fun {_} _ => de_212 t P st V _ w4 s s2 hF hD hR) hR.rom ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, V3, hL⟩ _
  obtain rfl : pc3 = _ := hpc3
  exact k V3 s3 hL

/-- **`SegDist`** from the entry and the cell split. -/
theorem segDist_of_cell (hC : CellSeg) : SegDist DistvalsSpec SortindirectSpec :=
  segDist_of entrySeg hC

end Track4.Sp.Fn.RefineSg

