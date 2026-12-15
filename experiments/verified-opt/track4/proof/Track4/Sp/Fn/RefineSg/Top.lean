import Track4.Sp.Fn.RefineSg.Main
import Track4.Sp.Fn.RefineSg.NtLIZ
import Track4.Sp.Fn.RefineSg.NtLT
import Track4.Sp.Fn.RefineSg.DistCIZ
import Track4.Sp.Fn.RefineSg.DistCTZ
import Track4.Sp.Fn.RefineSg.DistE
import Track4.Sp.Fn.T3Distvals.Spec
import Track4.Sp.Fn.Sortints
import Track4.Sp.Fn.T3Sortints.Spec
import Track4.Sp.Fn.Sortindirect

/-!
# `refine_sg`'s contract in the sparse ELF of iteration 7, given the trivial pass in F

`sparse_refine_sg_spec_of`: `RefineSg.refine_of_segs` with the pick of iteration 7
(`segPickTP h963 h887`) and the trivial pass entered at `t3s_tp950` (`hTriv`), the other
segment proofs and the callees' committed contracts (as in `RefineSg.lean`).
-/

namespace Track4.Sp.Fn
open Track4.Sp.Fn.RefineSg
open Track4.SparseDispatch (RefineSgC refineSgA)

theorem sparse_refine_sg_spec_of (hTriv : SegTrivialAt SortintsSpec 0x40deda)
    (h963 : T3Triv.SegPick963W) (h887 : T3Triv.SegPick887W) :
    ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn active
      numcells snSz sn R ra,
      RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
        numcells snSz sn R ra :=
  refine_of_segs hTriv h963 h887 ntInsSeg ntTailSeg entrySeg instSeg tailSeg_of
    (fun G sg L v0 pd D dcap qSz q R ra =>
      Distvals.T3.t3s_distvals_spec G sg L v0 pd D dcap qSz q R ra)
    (fun p X s l R ra => Track3.SpSortints.t3s_sortints_spec p X s l R ra)
    (fun p X s l q Y R ra => Sortindirect.sortindirect_spec p X s l q Y R ra)

end Track4.Sp.Fn
