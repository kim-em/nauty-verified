import Track4.Sp.Fn.RefineSg.TrivZ
import Track4.Sp.Fn.RefineSg.TrivLZ

/-!
# `refine_sg`'s trivial pass (directives 770-981, 1140-1146, 1165-1194)

`segTrivial`: `SegTrivial SortintsSpec`, from the assembly `segTrivial_of` (`TrivZ`) and the
touched-cell loop `cellLoopOk` (`TrivLZ`).
-/

namespace Track4.Sp.Fn.RefineSg

theorem segTrivial : SegTrivial SortintsSpec := segTrivial_of cellLoopOk

end Track4.Sp.Fn.RefineSg
