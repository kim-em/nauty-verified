import NautyVerified.Build.AllocationCertificateData

namespace NautyVerified.Build.RefineAllocation

open CompCert4Lean Allocator

theorem coloring_of_passes (f : XFunction) (l : Liveness) (g : Interference) (s : ColoringState) (out : Coloring)
    (hg : buildInterference config f l = g)
    (hw : let i := initialColoring .empty f g
          colorWorklists .empty f (colorFuel f i) i = .ok s)
    (ha : assignColors .empty f s = .ok out) : findColoring config .empty f l = .ok out := by
  unfold findColoring
  rw [hg]
  change (colorWorklists .empty f _ (initialColoring .empty f g) >>= assignColors .empty f) = _
  change colorWorklists .empty f _ (initialColoring .empty f g) = .ok s at hw
  dsimp only [colorFuel] at hw
  rw [hw]
  exact ha

end NautyVerified.Build.RefineAllocation
