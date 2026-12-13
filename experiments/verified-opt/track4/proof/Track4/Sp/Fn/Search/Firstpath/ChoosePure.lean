import Track4.Sp.Fn.Search.SInv

/-!
# `Track4.Sp.Hx.chooseTarget true` in `firstpathnode0`'s order

`firstpathnode0` stores `tc = -1`, calls `maketargetcell` when `numcells != n` (adding the size
to `tctotal`), then stores `firsttc[level] = tc`. `chooseTarget_true_ne`,
`chooseTarget_true_eq` give HexGraphIso's `Track4.Sp.Hx.chooseTarget true` in that shape.
-/

namespace Track4.Sp.Search.Firstpath

open Hex.GraphIso.Nauty hiding Search
open Track4.Sp.NautyState (Search)

variable {n : Nat}

theorem chooseTarget_true_ne (ctx : Hex.SparseGraph n) (tl level nc : Nat) (st : Search n) (h : nc ≠ n) :
    Track4.Sp.Hx.chooseTarget true ctx tl level nc st =
      (((Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tl (-1)).1 : Int),
        (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tl (-1)).2.1,
        (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tl (-1)).2.2,
        { st with tctotal := st.tctotal + (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tl (-1)).2.2,
                  firsttc := st.firsttc.set! level
                    ((Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tl (-1)).1 : Int) }) := by
  unfold Track4.Sp.Hx.chooseTarget
  simp [h, Id.run]
  try rfl

theorem chooseTarget_true_eq (ctx : Hex.SparseGraph n) (tl level : Nat) (st : Search n) :
    Track4.Sp.Hx.chooseTarget true ctx tl level n st =
      (-1, VSet.empty, 0, { st with firsttc := st.firsttc.set! level (-1) }) := by
  unfold Track4.Sp.Hx.chooseTarget
  simp [Id.run]
  try rfl

end Track4.Sp.Search.Firstpath
