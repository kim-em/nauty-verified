import Track4.Sp.Fn.Sortindirect.Part
import Track4.Sp.Fn.Sortindirect.PartPiv
import Track4.Sp.Fn.Sortindirect.PartPush
import Track4.Sp.Fn.Sortindirect.PartRunL
import Track4.Sp.Fn.Sortindirect.PartRunR

/-!
# `sortindirect`'s partition block `PartB`, from its four regions
(`piv_b`, `runl_b`, `runr_b`, `push_b`) and the partition loop (`part_of_regions`).
-/

open Kraken (Layout WellFormedLayout)

namespace Track4.Sp.Fn.Sortindirect.Part

open Track4.Sp.Fn.Sortindirect

variable [WellFormedLayout sortindirectProg]

theorem part_b (P : Par) (hok : P.Ok) : PartB P :=
  part_of_regions P hok (piv_b P hok) (runl_b P hok) (runr_b P hok) (push_b P hok)

end Track4.Sp.Fn.Sortindirect.Part
