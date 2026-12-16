import Track4.Fn.T3Refine.NcSplitGrp
import Track4.Fn.T3Refine.Rb2Prog

/-!
# DN-B2 (`t3_rb2`): directive addresses

`bA k`: directive `k` of `t3rb2Prog` under any layout (the dense image's is `L78`, B2Layout).
Kept apart from B2Layout so that the B2 proofs do not depend on the dense chunk numbering.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)

/-- Directive `k` of `t3_rb2`. -/
noncomputable abbrev bA [WellFormedLayout t3rb2Prog] (k : Nat) : Int64 :=
  t3rb2Prog.toExecutable.addrOf k

end Track3.Refine
