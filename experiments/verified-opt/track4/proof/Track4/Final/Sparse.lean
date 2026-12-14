import Track4.Sp.Fn.SparseDispatch
import Track4.Sp.Fn.Search.Nodes
import Track4.Sp.Fn.Nauty.FrontH
import Track4.Sp.Fn.EmitGenerator
import Track4.Sp.Fn.Distvals
import Track4.Sp.Fn.SortStmt
import Track4.Sp.Fn.Harness.Top
import Track4.Sparse.Load
import Track4.Sp.Fn.Harness.MainZ
import Track4.Sp.Fn.Harness.Sparsenauty
import Track4.Sp.Fn.Sortints
import Track4.Sp.Fn.Sortindirect
import Track4.Sp.Fn.RefineSg

/-!
# The sparse end-to-end theorem

`sparse_correct_of_components` reduces `SparseCorrect sparseImage sparseStackNeed` to the
contracts of five functions, each stated as its proof produces it:

* `main` (`MainContract`, given `sparsenauty`'s contract at every argument, `SparsenautyHyp`);
* `sparsenauty` (`SparsenautyC`, given `nauty()`'s `nautyContract` at `M = setwords n`);
* `refine_sg` (`RefineSgSpec`, given the contracts of `distvals`, `sortints` and
  `sortindirect` it calls);
* `sortints` and `sortindirect` (`SortintsSpec`, `SortindirectSpec`).

Everything else is plugged in: the dispatch bundle (`sparseDispatchFull`: `isautom_sg`,
`testcanlab_sg`, `updatecan_sg`, `cheapautom_sg`, `targetcell_sg`, `init_sg`,
`nausparse_freedyn`, `nausparse_check`), `distvals` (`sparse_distvals_spec`), the user hook
(`Emit.sparse_userautom`), `nauty()` (`Track4.Sp.Fn.NautyBody.sparse_nauty_spec`), both
search nodes at every level (`Track4.Sp.Search.nodes_all`), and the harness's outer layer
(`sparse_correct_of_main`).

The five are proved (`Track4.Sp.Fn.Harness.Main.sparse_main_spec`,
`Track4.Sp.Fn.Harness.SN.sparse_sparsenauty_spec`, `Track4.Sp.Fn.sparse_refine_sg_spec`,
`Track4.Sp.Fn.Sortints.sortints_spec`, `Track4.Sp.Fn.Sortindirect.sortindirect_spec`), which gives
`sparse_correct` and `sparse_elf_correct` at the end of this file, with no hypotheses.
-/

namespace Track4.Final
open Track4.Sparse NautyVerified.Statement
open Track4.SparseDispatch (SgLoc SparseDispatchBundle RefineSgC refineSgA)
open Track4.Sp.NautyTop (nautyContract)
open Track4.Sp.Fn.Harness.SN (SparsenautyC setwords)
open Track4.Sp.Fn.Harness.Top (MainContract sparseStackNeed sparse_correct_of_main)
open Track4.Sp.Search (NodesAt)
open Track4.Sp.Dispatch (dispatchDepth sparseDispatchFull)
open Track4.Sp.Fn.SortStmt (SortintsC SortindirectC sortintsA sortindirectA)

/-- `sparsenauty`'s contract at every argument (the hypothesis of `sparse_main_spec`). -/
def SparsenautyHyp : Prop :=
  ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64),
    SparsenautyC G sg L pl pp po sb pc outf O R ra

/-- `distvals`' contract at every argument (`RefineSg.DistvalsSpec`). -/
def DistvalsSpec : Prop :=
  ∀ {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (R : Mem 64 → Prop) (ra : Int64),
    Track4.Sp.Fn.DistvalsC (Int64.ofInt Track4.Sp.Fn.distvalsA) G sg L v0 pd D dcap qSz q R ra

/-- `sortints`' contract at every argument (`RefineSg.SortintsSpec`). -/
def SortintsSpec : Prop :=
  ∀ (p : BitVec 64) (X : Array Nat) (start len : Nat) (R : Mem 64 → Prop) (ra : Int64),
    SortintsC (Int64.ofInt sortintsA) p X start len R ra

/-- `sortindirect`'s contract at every argument (`RefineSg.SortindirectSpec`). -/
def SortindirectSpec : Prop :=
  ∀ (p : BitVec 64) (X : Array Nat) (start len : Nat) (q : BitVec 64) (Y : Array Nat)
    (R : Mem 64 → Prop) (ra : Int64),
    SortindirectC (Int64.ofInt sortindirectA) p X start len q Y R ra

/-- `refine_sg`'s contract at every argument, with the binders of
`SparseDispatchBundle.refine`. -/
def RefineSgSpec : Prop :=
  ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn active
    numcells snSz sn R ra,
    RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
      numcells snSz sn R ra

theorem distvals_spec : DistvalsSpec := fun G sg L v0 pd D dcap qSz q R ra =>
  Track4.Sp.Fn.sparse_distvals_spec G sg L v0 pd D dcap qSz q R ra

/-- The sparse dispatch bundle, given `refine_sg`'s contract; the user hook is
`emit_generator` (`Emit.sparse_userautom`). -/
theorem sparse_bundle (hrefine : RefineSgSpec) :
    SparseDispatchBundle Track4.Sp.Search.UserautomC :=
  sparseDispatchFull hrefine Track4.Sp.Fn.Emit.sparse_userautom

/-- `nauty()`'s contract at every argument, given `refine_sg`'s: `sparse_nauty_spec`, with the
root node's contracts from `nodes_all`. -/
theorem nauty_all (hrefine : RefineSgSpec) {n k : Nat}
    (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po sb pc ws : BitVec 64) (capD M : Nat) (outf : Int) (O : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64) :
    nautyContract G sg L pl pp po sb pc ws capD M outf O R ra :=
  Track4.Sp.Fn.NautyBody.sparse_nauty_spec (sparse_bundle hrefine) G sg L pl pp po sb pc ws capD
    M outf O R ra fun S =>
    Track4.Sp.Search.nodes_all dispatchDepth (by decide)
      (Track4.Sp.Dispatch.DispatchBundle.of (sparse_bundle hrefine)) G S 1

/-- **Sparse nauty, end to end, from its components.** The hypotheses are
exactly the statements of `sparse_main_spec`, `sparse_sparsenauty_spec`,
`sparse_refine_sg_spec` (as a function of its callees' contracts), `sortints_spec` and
`sortindirect_spec`. -/
theorem sparse_correct_of_components
    (hmain : SparsenautyHyp → MainContract)
    (hsn : ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
      (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
      (ra : Int64),
      (∀ (ws : BitVec 64) (capD : Nat) (R' : Mem 64 → Prop) (ra' : Int64),
        nautyContract G sg L pl pp po sb pc ws capD (setwords n) outf O R' ra') →
      SparsenautyC G sg L pl pp po sb pc outf O R ra)
    (hrefine : DistvalsSpec → SortintsSpec → SortindirectSpec → RefineSgSpec)
    (hsints : SortintsSpec) (hsind : SortindirectSpec) :
    SparseCorrect sparseImage sparseStackNeed :=
  sparse_correct_of_main <| hmain fun G sg L pl pp po sb pc outf O R ra =>
    hsn G sg L pl pp po sb pc outf O R ra fun ws capD R' ra' =>
      nauty_all (hrefine distvals_spec hsints hsind) G sg L pl pp po sb pc ws capD _ outf
        O R' ra'

/-- **Sparse nauty, end to end, given `refine_sg`'s contract.** Every other component is
proved: `sparse_main_spec`, `sparse_sparsenauty_spec`, `sortints_spec`, `sortindirect_spec`. -/
theorem sparse_correct_of_refine
    (hrefine : DistvalsSpec → SortintsSpec → SortindirectSpec → RefineSgSpec) :
    SparseCorrect sparseImage sparseStackNeed :=
  sparse_correct_of_components
    Track4.Sp.Fn.Harness.Main.sparse_main_spec
    (fun G sg L pl pp po sb pc outf O R ra h =>
      Track4.Sp.Fn.Harness.SN.sparse_sparsenauty_spec G sg L pl pp po sb pc outf O R ra h)
    hrefine
    Track4.Sp.Fn.Sortints.sortints_spec
    Track4.Sp.Fn.Sortindirect.sortindirect_spec

/-- **Sparse nauty, end to end.** The gcc-compiled sparse ELF (`sparseImage`, loaded from the
exact bytes recorded in `receipt.json`), started with any input encoding a valid coloured sparse
graph `G` and a stack of at least `sparseStackNeed n` bytes, always exits 0 having written
exactly `expectedSparse G`. -/
theorem sparse_correct : SparseCorrect sparseImage sparseStackNeed :=
  sparse_correct_of_components
    Track4.Sp.Fn.Harness.Main.sparse_main_spec
    (fun G sg L pl pp po sb pc outf O R ra h =>
      Track4.Sp.Fn.Harness.SN.sparse_sparsenauty_spec G sg L pl pp po sb pc outf O R ra h)
    (fun _ _ _ => Track4.Sp.Fn.sparse_refine_sg_spec)
    Track4.Sp.Fn.Sortints.sortints_spec
    Track4.Sp.Fn.Sortindirect.sortindirect_spec

/-- The same theorem stated about the ELF's bytes: `load` (the trusted ELF loader model) accepts
`sparseElf`, the exact bytes of the measured binary, and the image it produces is correct. -/
theorem sparse_elf_correct : ∃ img, load sparseElf sparseSplits = .ok img ∧
    SparseCorrect img sparseStackNeed :=
  ⟨sparseImage, sparse_load, sparse_correct⟩

end Track4.Final
