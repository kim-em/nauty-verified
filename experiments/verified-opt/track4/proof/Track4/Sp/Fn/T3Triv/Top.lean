import Track4.Sp.Fn.T3Triv.Body
import Track4.Sp.Fn.T3Triv.GlueW
import Track4.Sp.Fn.T3Triv.Shadow

/-!
# TPMC's trivial pass in the sparse program: the top statement

`seg_trivial_tp : SegTrivialTP SortintsSpec tpA` with `tpA k = (placedExe 0x40de80 tpSized).addrOf k`
(`tpA 22 = 0x40deda`, `tpA_22`): `seg_trivial_tp_of` at `tpGlue` (`tp_shadow`, `tpLayout_exe`
and the exits of piece 084) and gcc's cell loop `cellLoopOk`.
-/

namespace Track4.Sp.Fn.T3Triv
open Track4.Sp.Fn.RefineSg

/-- The whole-program facts of the composition. -/
theorem tpGlue : TPGlue := tpGlue_of tp_shadow tpLayout_exe

/-- **TPMC's trivial pass**, from `PassIn` at `t3s_tp950` (`tpA 22 = 0x40deda`) to `refine_sg`'s
683 / 686 continuations. -/
theorem seg_trivial_tp : SegTrivialTP SortintsSpec tpA := seg_trivial_tp_of tpGlue cellLoopOk

end Track4.Sp.Fn.T3Triv
