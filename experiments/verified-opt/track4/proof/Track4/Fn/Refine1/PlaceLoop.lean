import Track4.Fn.Refine1.PlaceHead

/-!
# The window scan as a loop (`L408bb0`–`L408c2b`)

Induction on the values left, `bmax - (bmin + j)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

section Blocks
variable [WellFormedLayout refine1Prog]

theorem scan_loop (C : PC n) (hC : C.Ok)
    (hK : ∀ W b w bk s, SDone C W b w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 271⟩) :
    ∀ k j, C.B - (C.A + j) = k → C.A + j ≤ C.B → ∀ x w bk s, SInv C j (C.A + j) x w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 234⟩ := by
  intro k
  induction k with
  | zero =>
    intro j hk hj x w bk s h
    have ctl := fun x w bk s => ctl_spec C hC j hj (fun h' => absurd h' (by omega)) hK x w bk s
    exact head_spec C hC j hj ctl
      (fun x w bk s h => act_spec C hC j hj (fun x w bk s h => ptn_spec C hC j hj ctl x w bk s h)
        x w bk s h) x w bk s h
  | succ k ih =>
    intro j hk hj x w bk s h
    have ctl := fun x w bk s => ctl_spec C hC j hj (fun h' x w bk s h => by
      exact ih (j + 1) (by omega) (by omega) x w bk s
        (by rw [show C.A + (j + 1) = C.A + j + 1 by omega]; exact h)) hK x w bk s
    exact head_spec C hC j hj ctl
      (fun x w bk s h => act_spec C hC j hj (fun x w bk s h => ptn_spec C hC j hj ctl x w bk s h)
        x w bk s h) x w bk s h

end Blocks

end Track4.Fn.Refine1.Place
