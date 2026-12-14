import Track4.Sp.Fn.Sortints.Part
import Track4.Sp.Fn.Sortints.PartRunLV
import Track4.Sp.Fn.Sortints.PartRunR

/-!
# `sortints`'s partition block `PartB`

`Part.part_of_regions` from the pivot (`PartPiv.piv_b`), the left and right block copies
(`PartRunLV.runl_b`, `PartRunR.runr_b`) and the pushes (`PartPush.push_b`).
-/

open Kraken (Layout WellFormedLayout)

namespace Track4.Sp.Fn.Sortints

variable [WellFormedLayout sortintsProg]

theorem part_b (P : Par) (hok : P.Ok) : PartB P :=
  Part.part_of_regions P hok (Part.piv_b P hok) (Part.runl_b P hok) (Part.runr_b P hok) (Part.push_b P hok)

end Track4.Sp.Fn.Sortints
