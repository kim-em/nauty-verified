import Track4.Sp.Fn.IsautomSg
import Track4.Sp.Fn.TestcanlabSg
import Track4.Sp.Fn.UpdatecanSg
import Track4.Sp.Fn.CheapautomSg
import Track4.Sp.Fn.TargetcellSg
import Track4.Sp.Fn.InitSg
import Track4.Sp.Fn.NausparseFreedyn
import Track4.Sp.Fn.NausparseCheck
import Track4.Sp.Fn.T3Targetcell.Spec
import Track4.Sp.Fn.T3Cheapautom2.Spec
import Track4.Sp.Fn.T3Isautom.Spec

/-!
# The sparse dispatch bundle

`sparseDispatchFull` builds `SparseDispatchBundle UA` (Lib/SparseDispatch.lean) from the proved
sparse callee contracts: `isautom_sg`, `testcanlab_sg`, `updatecan_sg`, `cheapautom_sg`,
`targetcell_sg`, `init_sg`, `nausparse_freedyn` and `nausparse_check`. `refine_sg`'s contract
(the `refine` field, the same binders) and the user hook's contract `UA` are the parameters
(dense `Fn/DenseDispatch.lean`'s `denseDispatchFull`, which has only `UA` left).

The `targetcell` slot holds track 3's `t3s_targetcell` (`0x40d730`). Its contract is
`Track3.SpTargetcell.sparse_t3s_targetcell_spec : T3sTargetcellSpec` applied to gcc's
`targetcell_sg`'s (`sparse_targetcell_sg_spec`, at `0x409610`, the guard's fallback).

The `cheapautom` slot holds track 3's `t3s_cheapautom2` (`0x40ef80`, sparse iteration 9):
`Track3.SpCheapautom2.t3s_cheapautom2_spec`, which falls back to gcc's `cheapautom_sg` at
`0x409530` through `sparse_cheapautom_sg_spec`.
-/

namespace Track4.Sp.Dispatch

open Track4.SparseDispatch

/-- The sparse dispatch bundle from the proved callee contracts, given `refine_sg`'s contract
(at every argument, as `SparseDispatchBundle.refine` has it) and the user hook's. -/
theorem sparseDispatchFull {UA : Prop}
    (hrefine : ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn
      active numcells snSz sn R ra,
      RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
        numcells snSz sn R ra)
    (hua : UA) : SparseDispatchBundle UA where
  isautom := Track3.SpIsautom.t3s_isautom_spec
  testcanlab := Track4.Sp.Fn.TestcanlabSg.sparse_testcanlab_sg_spec
  updatecan := Track4.Sp.Fn.UpdatecanSg.sparse_updatecan_sg_spec
  refine := hrefine
  cheapautom := Track3.SpCheapautom2.t3s_cheapautom2_spec
  targetcell G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra :=
    Track3.SpTargetcell.sparse_t3s_targetcell_spec G sg L lab ptn labv ptnv level tcLevel hint M
      snSz sn R ra
      (Track4.Sp.Fn.sparse_targetcell_sg_spec G sg L lab ptn labv ptnv level tcLevel hint M snSz
        sn R ra)
  init := Track4.Sp.Fn.InitSg.sparse_init_sg_spec
  freedyn := Track4.Sp.Fn.sparse_nausparse_freedyn_spec
  check := Track4.Sp.Fn.sparse_nausparse_check_disp_spec
  userautom := hua

end Track4.Sp.Dispatch
