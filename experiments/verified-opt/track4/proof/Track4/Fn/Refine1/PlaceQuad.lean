import Track4.Fn.Refine1.PlaceFix
import Track4.Shared.Fn.Refine1.PlaceQuad

/-!
# Four `lab`/`workperm` cells as one 16-byte block

For the vectorised copy `L408ce0` (`movdqu (%rcx,%rax), %xmm0; movups %xmm0, (%r8,%rax)`).
-/

open Kraken (Layout WellFormedLayout require_access)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Fn.Refine1.Place

theorem absent_quad {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {N i : Nat}
    {R : Mem 64 → Prop} (habs : Absent bitTbl 512 m) (h : m =⋆ CellsAt 4 a vs N ⋆ R)
    (hi : i + 4 ≤ N) {addr : BitVec 64} (e : addr = cellAddr 4 a i) {k : Nat} (hk : k = 16)
    (v : Int) : Absent bitTbl 512 (m.storeInt addr k v) := by
  subst e hk
  rw [cells_quad a vs hi, sep_assoc] at h
  exact habs.store h (quadB_length vs i) v

end Track4.Fn.Refine1.Place
