import Track4.Sp.Fn.Search.Firstpath.LeafM
import Track4.Sp.Fn.Search.Othernode.LeafFull2

/-!
# Both search nodes at every level (sparse)

`nodes_all`: `nodes_spec` with its `hbody` split on `first`: `body_first_full` for
`firstpathnode0` and `body_other_full` for `othernode0` (its leaf side discharged, so unlike
the first dense version there are no premises left).
-/

namespace Track4.Sp.Search

open Track4.Sp.Search.Othernode (body_other_full)
open Track4.Sp.Search.Firstpath (body_first_full)
open Track4.Sp.NautyState Track4.Sparse

/-- **Both node contracts at every level** of the sparse search. -/
theorem nodes_all {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k)
    (S : SLoc) :
    ∀ level, NodesAt dR G S level :=
  nodes_spec dR G S fun level hl hN first st nc chain O R ra =>
    match first with
    | true => body_first_full dR hdR hDB G S level hl hN st nc chain O R ra
    | false => body_other_full dR hdR hDB G S level hl hN st nc chain O R ra

end Track4.Sp.Search
