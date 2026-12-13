import Track4.Sparse.Chunks

/-!
# `othernode0`: zero-size labels of the `autoFirst` leaf

* `c19a666_667`: the label `L402c85` (666) has size 0.
-/

namespace Track4.Sp.Search.Othernode

open Track4.Sparse

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a666_667 : chunk019.toExecutable.addrOf 666 = chunk019.toExecutable.addrOf 667 := by
  decide +kernel

end C

end Track4.Sp.Search.Othernode
