import Track4.Sp.Fn.RefineSg.Main
import Track4.Sp.Fn.RefineSg.NtLIZ
import Track4.Sp.Fn.RefineSg.NtLT
import Track4.Sp.Fn.RefineSg.DistCIZ
import Track4.Sp.Fn.RefineSg.DistCTZ
import Track4.Sp.Fn.RefineSg.DistE
import Track4.Sp.Fn.RefineSg.TrivZ
import Track4.Sp.Fn.RefineSg.TrivLZ
import Track4.Sp.Fn.Distvals
import Track4.Sp.Fn.Sortints
import Track4.Sp.Fn.T3Sortints.Spec
import Track4.Sp.Fn.Sortindirect

/-!
# `refine_sg`'s contract

`sparse_refine_sg_spec`: the sparse ELF's `refine_sg` meets `RefineSgC` at every argument.
It is `RefineSg.refine_of_segs` applied to its six segment proofs (the trivial pass
`segTrivial_of cellLoopOk`, the nontrivial pass's insertion and tail `ntInsSeg`/`ntTailSeg`,
the distvals pass's entry, per-cell instance and tail `entrySeg`/`instSeg`/`tailSeg_of`) and to
the committed contracts of its callees `distvals`, `sortints` and `sortindirect`. Both
`sortints` calls go to track 3's `t3s_sortints` (`Track3.SpSortints.t3s_sortints_spec`, sparse
iteration 2), which falls back to gcc's `sortints`.
-/

namespace Track4.Sp.Fn
open Track4.Sp.Fn.RefineSg
open Track4.SparseDispatch (RefineSgC refineSgA)

theorem sparse_refine_sg_spec :
    ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn active
      numcells snSz sn R ra,
      RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
        numcells snSz sn R ra :=
  refine_of_segs (segTrivial_of cellLoopOk) ntInsSeg ntTailSeg entrySeg instSeg tailSeg_of
    (fun G sg L v0 pd D dcap qSz q R ra => sparse_distvals_spec G sg L v0 pd D dcap qSz q R ra)
    (fun p X s l R ra => Track3.SpSortints.t3s_sortints_spec p X s l R ra)
    (fun p X s l q Y R ra => Sortindirect.sortindirect_spec p X s l q Y R ra)

end Track4.Sp.Fn
