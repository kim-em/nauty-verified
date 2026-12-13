import Track4.Fn.Search.Firstpath.LeafM
import Track4.Fn.Search.Othernode.BodyOther

/-!
# Both search nodes at every level

`nodes_all_of`: `nodes_spec` with its `hbody` split on `first`, `body_first_full` for
`firstpathnode0` and `body_other_at` for `othernode0`. The two leaf-side statements of
`othernode0` (`OLeafFirst`, `OLeafSecond`) are still premises.
-/

namespace Track4.Search

open Track4.Search.Othernode (OLeafFirst OLeafSecond body_other_at)
open Track4.Search.Firstpath (body_first_full)
open Track4.NautyState Track4.Dense

/-- **Both node contracts at every level**, given `othernode0`'s two leaf-side statements. -/
theorem nodes_all_of {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Colored n k)
    (S : SLoc) (hLF : OLeafFirst) (hLS : OLeafSecond) :
    ∀ level, NodesAt dR G S level :=
  nodes_spec dR G S fun level hl hN first st nc chain O R ra =>
    match first with
    | true => body_first_full dR hdR hDB G S level hl hN st nc chain O R ra
    | false => body_other_at dR hdR hDB G S hLF hLS level hl hN st nc chain O R ra

end Track4.Search
