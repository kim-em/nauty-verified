import Track4.Lib.Dispatch
import Track4.Fn.Refine
import Track4.Fn.Refine1
import Track4.Fn.Targetcell
import Track4.Fn.T3Refine.Contract
import Track4.Fn.T3Isautom.Contract
import Track4.Fn.T3Refa.Grow

/-!
# The dense dispatch bundle

`denseDispatch` (Lib/Dispatch.lean) builds the bundle from the dense theorems for `isautom`,
`testcanlab`, `updatecan` and `cheapautom`. Here its remaining hypotheses are discharged:
`refine` from track 3's `dense_t3_refa_spec` (`t3_refa` at 0x40a500, which
grows the blocks and jumps to `t3_refine` at 0x4098c0, falling back to the old refine) and `refine1` from `dense_refine1_spec` at the stack depth
`dispatchDepth = 280`, which both satisfy (`280 ≤ d` and `248 ≤ d`), and `targetcell` from
`dense_targetcellA_spec` (`Fn/Targetcell.lean`, the routine at the slot `targetcellA`). The only
parameter left is the user hook's contract `UA`.
-/

namespace Track4.Dispatch

open Track4.Dense Track4.NautyState

/-- The stack depth at which the bundle holds `refine` and `refine1`. -/
abbrev dispatchDepth : Nat := 280

section entries
set_option maxRecDepth 100000

/-- The old `refine` (gcc's, 0x407d10): track 3's `t3_refine` falls back to it. -/
theorem entry_refine : Track4.Fn.RefineP.denseRefine = Int64.ofInt Track3.Refine.oldRefineA := by
  rw [Track4.Fn.RefineP.denseRefine, ← chunk048_addrOf' 0 (by decide)]
  letI := chunk048_layout; decide

theorem entry_refine1 : Track4.Fn.Refine1.denseRefine1 = Int64.ofInt refine1A := by
  rw [Track4.Fn.Refine1.denseRefine1, ← chunk049_addrOf' 0 (by decide)]
  letI := chunk049_layout; decide

end entries

/-- The dense dispatch bundle, with every callee proved except the user hook. -/
theorem denseDispatchFull {UA : Prop} (hua : UA) :
    DispatchBundle UA dispatchDepth dispatchDepth :=
  denseDispatch
    (fun rows g gw pp perm M R ra =>
      Track3.Isautom.dense_t3_isautom_spec rows g gw pp perm M R ra)
    (fun ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra =>
      Track3.Refa.dense_t3_refa_spec _ (by decide) ctx g gw M pl pp level pnc pcnt pact pcode
        lab ptn active numcells dnSz dn R ra
        (Track3.Refine.dense_t3_refine_spec _ (by decide) ctx g gw M pl pp level pnc pcnt pact
          pcode lab ptn active numcells dnSz dn R ra
          (by rw [← entry_refine]
              exact Track4.Fn.RefineP.dense_refine_spec _ (by decide) ctx g gw M pl pp level pnc
                pcnt pact pcode lab ptn active numcells dnSz dn R ra)))
    (fun ctx g gw pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra => by
      rw [← entry_refine1]
      exact Track4.Fn.Refine1.dense_refine1_spec _ (by decide) ctx g gw 1 rfl pl pp level pnc
        pcnt pact pcode lab ptn active numcells dnSz dn R ra)
    (fun rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra =>
      Track4.Targetcell.dense_targetcellA_spec rows g gw lab ptn labv ptnv level tcLevel hint M
        dnSz dn R ra)
    hua

end Track4.Dispatch
