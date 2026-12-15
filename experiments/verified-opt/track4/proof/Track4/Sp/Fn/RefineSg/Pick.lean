import Track4.Sp.Fn.RefineSg.PickA

/-!
# `refine_sg`'s splitter choice in `refineSgProg`

Sparse iteration 7: the pick's eleven jccs go to sparse F, so gcc's `SegPick` (trivial exit at
770) no longer holds. The `refineSgProg` runs (`pk_head` …, to the traps, `PickWS.PkStop`) are
here; the whole-program pick `segPickTP : SegPickAt 0x40deda` is in `PickW.lean` (which imports
`T3Triv`, so it must not be imported by this file: `TrivA` and `NtReset` import it).
-/
