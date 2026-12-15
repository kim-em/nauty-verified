import Track4.Sp.Fn.T3Triv.Pick
import Track4.Sp.Fn.T3Triv.Shadow
import Track4.Sp.Fn.T3Triv.WSegs

/-!
# TPMC: the pick prefixes in the whole sparse program

`seg_pick963W`, `seg_pick887W`: half A's `seg_pick963` / `seg_pick887` at `tpLayout`, moved to
`sparseProg` by `tp_whole`, with `tpLayout`'s addresses `tp_addr0` / `tp_addr2` / `tp_addr22`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)

theorem seg_pick963W : SegPick963W := by
  intro t P st V s hF hS hp hrbx hrdx hrax hrbp
  have h := @seg_pick963 tpLayout t P st V s hF hS hp hrbx hrdx hrax hrbp
  rw [tp_addr22, tp_addr0] at h
  exact tp_whole h

theorem seg_pick887W : SegPick887W := by
  intro t P st V s hF hS i hi hp hj hrcx hrdx hrax hrbp
  have h := @seg_pick887 tpLayout t P st V s hF hS i hi hp hj hrcx hrdx hrax hrbp
  rw [tp_addr22, tp_addr2] at h
  exact tp_whole h

end Track4.Sp.Fn.T3Triv
