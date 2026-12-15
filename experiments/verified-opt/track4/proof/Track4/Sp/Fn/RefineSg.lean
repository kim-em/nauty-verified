import Track4.Sp.Fn.RefineSg.Top
import Track4.Sp.Fn.T3Triv.Top
import Track4.Sp.Fn.T3Triv.Whole0

/-!
# `refine_sg`'s contract

`sparse_refine_sg_spec`: the sparse ELF's `refine_sg` meets `RefineSgC` at every argument.
Since sparse iteration 7 (TPMC) refine_sg's splitter choice jumps into F for the trivial pass:
`sparse_refine_sg_spec_of` (`RefineSg/Top.lean`: `RefineSg.refine_of_segs` with its segment proofs
and the committed contracts of `distvals`, `t3s_sortints` and `sortindirect`) applied to TPMC's
trivial pass `T3Triv.seg_trivial_tp` entered at `t3s_tp950` (`tpA 22 = 0x40deda`) and its pick
prefixes `T3Triv.seg_pick963W`/`seg_pick887W` (`t3s_tp963`, `t3s_tp887`).
-/

namespace Track4.Sp.Fn
open Track4.Sp.Fn.RefineSg
open Track4.SparseDispatch (RefineSgC refineSgA)

theorem sparse_refine_sg_spec :
    ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn active
      numcells snSz sn R ra,
      RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
        numcells snSz sn R ra :=
  sparse_refine_sg_spec_of (T3Triv.tpA_22 ▸ T3Triv.seg_trivial_tp) T3Triv.seg_pick963W
    T3Triv.seg_pick887W

end Track4.Sp.Fn
