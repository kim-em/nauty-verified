import Track4.Fn.Harness.MainW3
import Track4.Fn.Nauty.FrontH

/-!
# The dense end-to-end theorem, from the search contracts

`dense_correct_of_nodes` reduces `DenseCorrect denseImage denseStackNeed` to the search
contracts `NodesAt dispatchDepth G S 1` (both search functions, every level, by
`nodes_spec`); `main` and `nauty()` are discharged by `dense_main_spec` and
`dense_nauty_spec`.
-/

namespace Track4.Final
open Track4.Dense NautyVerified.Statement Track4.Search Track4.Dispatch

theorem dense_correct_of_nodes
    (hN : ∀ {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : Track4.NautyState.SLoc),
      NodesAt dispatchDepth G S 1) :
    DenseCorrect denseImage Track4.Fn.Harness.Top.denseStackNeed :=
  Track4.Fn.Harness.Top.dense_correct_of_nauty
    (fun G g gw pl pp po sb pc ws capD M outf O R ra =>
      Track4.Fn.NautyBody.dense_nauty_spec G g gw pl pp po sb pc ws capD M outf O R ra
        (fun S => hN G S))

end Track4.Final
