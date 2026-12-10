import NautyVerified.Proofs.Nextelement.Spec

namespace KrakenPilot

open NautyVerified.Proofs.Nextelement

/-- The dense undirected check only visits neighbours strictly above the current vertex. -/
def RowSpec (row : Nat → Nat → BitVec 64) (m : Nat) (perm : Nat → Nat) (i pos : Nat) : Prop :=
  ∀ j, pos < j → InSet (row i) m j → InSet (row (perm i)) m (perm j)

end KrakenPilot
