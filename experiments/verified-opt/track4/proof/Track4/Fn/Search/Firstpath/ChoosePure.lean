import Track4.Fn.Search.SInv

/-!
# `chooseTarget true` in `firstpathnode0`'s order

`firstpathnode0` stores `tc = -1`, calls `maketargetcell` when `numcells != n` (adding the size
to `tctotal`), then stores `firsttc[level] = tc`. `chooseTarget_true_ne`,
`chooseTarget_true_eq` give HexGraphIso's `chooseTarget true` in that shape.
-/

namespace Track4.Search.Firstpath

open Hex.GraphIso.Nauty

variable {n : Nat}

theorem chooseTarget_true_ne (ctx : Hex.GraphIso.Nauty.Ctx n) (tl level nc : Nat) (st : Search n) (h : nc ≠ n) :
    chooseTarget true ctx tl level nc st =
      (((maketargetcell ctx st.lab st.ptn level tl (-1)).1 : Int),
        (maketargetcell ctx st.lab st.ptn level tl (-1)).2.1,
        (maketargetcell ctx st.lab st.ptn level tl (-1)).2.2,
        { st with tctotal := st.tctotal + (maketargetcell ctx st.lab st.ptn level tl (-1)).2.2,
                  firsttc := st.firsttc.set! level
                    ((maketargetcell ctx st.lab st.ptn level tl (-1)).1 : Int) }) := by
  unfold chooseTarget
  simp [h, Id.run]
  try rfl

theorem chooseTarget_true_eq (ctx : Hex.GraphIso.Nauty.Ctx n) (tl level : Nat) (st : Search n) :
    chooseTarget true ctx tl level n st =
      (-1, VSet.empty, 0, { st with firsttc := st.firsttc.set! level (-1) }) := by
  unfold chooseTarget
  simp [Id.run]
  try rfl

end Track4.Search.Firstpath
