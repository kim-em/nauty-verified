import NautyVerified.Proofs.Sparse.Refine.DistPass
import NautyVerified.Proofs.Sparse.Refine.Code
import NautyVerified.Proofs.Sparse.RefineSg.FunSpec
import NautyVerified.Proofs.Sparse.RefineSg.Corr

/-!
# The call of `refine_sg_pure`

`wp_tail`: from the main loop's entry state `t` (memory holding it as `Mem`
and `RepD` say, `nv_sg_arg.init` set by the distance pass), `tail` (the stores
of the arguments into `nv_sg_arg`, the call of `refine_sg_pure`, the copy back
of `*numcells` and the two mark stamps, and the final code) leaves HexGraphIso's
main-loop result `iterF (loopStep g level) n t` in memory with the code
`CLEANUP(MASH(longcode, numcells))`.

It takes `refine_sg_pure`'s contract (`funSpecB`, C2) and the model's
correspondence with HexGraphIso's loop (`RunHex`, H2) as hypotheses.

The proof is not done (`sorry`). Besides the work, it is blocked on three points of
nausparse.c's wrapper, against `funSpecB`'s precondition:
1. `nv_sg_arg.elen = ((sparsegraph*)g)->elen`: the harness's graph has `elen = 0`
   (`SG_INIT`, only `nde` set), so the model's `Dom.rows` (`v[x] + d[x] <= elen`)
   fails, `run` is `none` and `Pre` cannot hold; `SparseGraphAt` pins `nde`, not
   `elen`. Storing `g->nde` would fix it.
2. `active` is a wide written region, whose bytes `WrittenBytes` needs plain; `Mem`
   gives only `Mint64` loads. naugraph.c's `refine` copies `active[i] = active[i]`
   before its call; nausparse.c does not.
3. The struct tail region (offsets 148..480) is read as plain bytes; the wrapper
   never stores `stk` (160..480), so it needs an invariant across calls (or the
   region made write-only / `stk` local to `refine_sg_pure`).
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse
open NautyVerified.Spec.SortC (iterF)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat} {L : Loc} {G : Hex.SparseGraph n}

/-- `refine_sg_pure` meets `funSpecB`. -/
abbrev PureOk (xi : ExternalCalls) : Prop :=
  Satisfies xi sge (.Internal sparse.fn.refine_sg_pure) (NautyVerified.Sparse.RefineSg.funSpecB sge)

/-- The main loop's result from `t`. -/
abbrev loopRes (G : Hex.SparseGraph n) (level : Nat) (t : RefineSt n) : RefineSt n :=
  iterF (loopStep (.ofGraph G) level) n t

theorem wp_tail (hP : PureOk xi) (hR : NautyVerified.Sparse.RefineSg.RunHex) {Q : Post}
    {le : temp_env} {m : mem} {t : RefineSt n} {S : Scr} {d : Bool}
    (hok : Ok n L) (hm : Mem m L G t S) (hr : RepD d L t S) (ht : Tmp le L t)
    (hv : t.Valid L.level) (hb : Budget L.level t) (hc : t.longcode < 2 ^ 31)
    (hsat : (loopRes G L.level t).queue.isEmpty = true ∨ n ≤ (loopRes G L.level t).numcells)
    (hsg : SgArgOk m)
    (hinit : Mem.load .Mint32 m Block.nvSgArg (zOfInt 144) = some (.Vint (ir (if d then 0 else 1))))
    (hQ : ∀ le' m' S', Mem m' L G (loopRes G L.level t) S' → (∀ i < n, S'.w3[i]! < 2147483648) →
      ArrayAt m' .Mint32 L.bk L.kb (fun _ => .Vint (ir (Hex.GraphIso.Nauty.cleanup
        (Hex.GraphIso.Nauty.mash (loopRes G L.level t).longcode (loopRes G L.level t).numcells)))) 1 →
      WFrame L m m' → SgArgOk m' → Q.normal E0 empty_env le' m') :
    Wp xi sge F tail Q empty_env le m := by
  -- blocked on nausparse.c's wrapper (see the module docstring); C2's `funSpecB` and
  -- H2's `RunHex` are the hypotheses `hP`, `hR`
  sorry

end NautyVerified.Proofs.Sparse.Refine
