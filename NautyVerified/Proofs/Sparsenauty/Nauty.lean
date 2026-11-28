import NautyVerified.Proofs.Top.NautyG
import NautyVerified.Proofs.Top.Nauty
import NautyVerified.Proofs.Sparsenauty.Satisfies
import NautyVerified.Proofs.Search.Node.SparseLaws
import NautyVerified.Proofs.Dispatch.Sparse.Classifier
import NautyVerified.Proofs.Search.EmitSparse
import HexGraphIso.Nauty.Sparse.StoreResult
import HexGraphIso.Nauty.Sparse.Result
import HexGraphIso.Nauty.Sparse.Initial
import HexGraphIso.Nauty.Sparse.GeneratedRoot
import NautyVerified.Proofs.Search.Node.Emitted

/-!
# `nauty()` on a sparse graph, and `sparsenauty`

`sparse_nauty_satisfies`: `nauty_satisfiesG` at `sparseDispatch`,
`sparseClassifier`, `sparseLink` and `sparseLaws`, for HexGraphIso's sparse
policy, from the root state `sparseRoot G` (`sparseInitialC`: the blank
store, `NAUTY_INFINITY` in `ptn`, the zero-filled `firsttc`). The root
hypotheses are HexGraphIso's: the initial partition's cell ends, the root
partition facts (`sparse_partFacts` of `Sparse.NodeInv.initial`), the root node
precondition (`sparseNodeOk_init`). The final state is `Sparse.runState`'s up
to the infinity map and `firsttc` (`sparse_run_twG`, from `sparse_node_inf`),
so its canonical labelling is `runColored G`'s, a permutation, and its store
is installed (`Sparse.runState_store`, hence `sparseOps.Fits`).

`sparsenauty_ok`: `sparsenauty_satisfies` with `nauty()` discharged and
`SameResult` from `sameResult_run`, for an `Em` with the emission laws and
its words at the root. `sparse_emWords_root`: the emitted words `emWordsG`
(which have the laws, `sparseSteps`) at the root are the words of
`runColored G`'s `emitted`; `sparse_gensWords_emitted`: those are
`expectedSparse`'s first block.
-/

namespace NautyVerified.Proofs.Sparsenauty

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Memory
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search
open NautyVerified.Proofs.Dispatch (sparseRep sparseOps sparseDispatch sparseClassifier sparseLink Arrs)
open NautyVerified.Proofs.Top (nautySpecG rootG TopLawsG)
open NautyVerified.Spec.SearchInf (sparseInitialC sparseInitialC_eq sparse_node_inf twG phi nautyInfinity)
open Hex.GraphIso Hex.GraphIso.Nauty

attribute [local instance] NautyEnv.sparse Top.TopEnv.sparse

/-- The store laws of nausparse.c's `sparsegraph` store. -/
theorem topLaws_sparse : TopLawsG sparseRep where
  pre_unch h hu hb := ⟨SgInit.unch h.1 hu hb, h.2.1, h.2.2.unch hu hb⟩
  null_blocks h := absurd h Dispatch.init_ne

variable {n k : Nat}

/-- The store `nauty()` starts from: the blank rows and fresh scratch. -/
abbrev sparseBlank (G : Sparse.Colored n k) : Nauty.Sparse.Storage n :=
  (Nauty.Sparse.initial (graphOf G) (partOf G).1 (partOf G).2).canong

/-- The root search state of `nauty()` on `G`. -/
abbrev sparseRoot (G : Sparse.Colored n k) : Nauty.Sparse.State n :=
  rootG (partOf G).1 (partOf G).2 (sparseBlank G)

theorem sparseRoot_eq (G : Sparse.Colored n k) :
    sparseRoot G = sparseInitialC (graphOf G) (partOf G).1 (partOf G).2 := rfl

/-- `nauty()`'s run on `G`. -/
abbrev sparseRun (G : Sparse.Colored n k) : Generic.Exit × Nauty.Sparse.State n :=
  hexNodeG (O := sparseOps) true (graphOf G) 1 (partOf G).2.length (sparseRoot G)

/-- `nauty()`'s final state is `Sparse.runState`'s up to the infinity map and
`firsttc`. -/
theorem sparse_run_twG (G : Sparse.Colored n k) (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) :
    ∃ t', (sparseRun G).2 = twG (phi (n + 2) nautyInfinity) t'
      (Nauty.Sparse.runState (graphOf G) (partOf G).1 (partOf G).2).2 := by
  obtain ⟨t', heq⟩ := sparse_node_inf G hn0 hn
  refine ⟨t', ?_⟩
  unfold Nauty.Sparse.runState
  rw [ite_eq_right (by simp; omega)]
  exact congrArg Prod.snd heq

theorem sparse_run_canonlab (G : Sparse.Colored n k) (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) :
    (sparseRun G).2.canonlab = (Nauty.Sparse.runColored G).canonlab := by
  obtain ⟨t', h⟩ := sparse_run_twG G hn0 hn
  rw [h]; rfl

/-- `SInvG` at the root. -/
theorem sparse_root_inv (G : Sparse.Colored n k) (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) :
    SInvG sparseOps (graphOf G) (sparseRoot G) := by
  have hpf := sparse_partFacts hn0 hn (Nauty.Sparse.NodeInv.initial G hn0).ok
    (.replicate (n + 2) 0)
  rw [← sparseInitialC_eq, ← sparseRoot_eq] at hpf
  have hr := SRest.initialC hn0 (partOf G).1 (partOf G).2
  have hc : sparseOps.StoreOk (graphOf G) (sparseOps.rows (sparseRoot G).canong) := by
    show (Array.replicate (n + 1) 0).size = n + 1 ∧
      (Array.replicate (graphOf G).neighbors.size 0).size = (graphOf G).neighbors.size
    simp
  exact SInvG.of hpf { hr with canong := hc }

variable {xi : ExternalCalls}

/-- `nauty()` on the sparse graph `G` meets `nautySpecG` at `sparseRep`, for an
`Em` with the emission laws whose words at the root are those of `gens`. -/
theorem sparse_nauty_satisfies (G : Sparse.Colored n k) (hn0 : 0 < n) (hnmax : n ≤ 65536)
    (Em : Bool → Nat → Nat → Nauty.Sparse.State n → List Int)
    (hOff : EmLawOffG Em (graphOf G)) (hFirst : EmLawFirstG Em (graphOf G))
    (gens : List (Array Nat))
    (hEm : Em true 1 (partOf G).2.length (sparseRoot G) = gensWords gens n)
    (hAut : AutomCb xi Block.emitGenerator)
    (gl : Arrs) (bg bl bp bo bst bc : block) (capD : Nat) (bD : block) :
    Satisfies xi sparseGe (.Internal dense.fn.nauty)
      (nautySpecG sparseRep (graphOf G) gl (partOf G).1 (partOf G).2 (sparseBlank G) gens
        (Harness.wordsOf n) Block.options Block.dummyfile Block.emitGenerator Block.dispatchSparse
        bg bl bp bo bst bc capD bD) := by
  have hn : n + 2 < nautyInfinity := by simp only [nautyInfinity]; omega
  obtain ⟨hsort, hlt, hlast, hlen⟩ := Top.part_facts G.toDense hn0
  rw [← Nauty.Sparse.initialPartition_eq] at hsort hlt hlast hlen
  have hcl0 := sparse_run_canonlab G hn0 hn
  have hsz := Nauty.Sparse.canonlab_size G
  obtain ⟨t', htw⟩ := sparse_run_twG G hn0 hn
  refine Top.nauty_satisfiesG sparseDispatch sparseClassifier sparseLink (sparseLaws G hn0 hn) Em
    hOff hFirst topLaws_sparse gl (partOf G).1 (partOf G).2 (sparseBlank G) gens hsort hlt hlast hlen
    rfl (sparse_root_inv G hn0 hn) (sparseNodeOk_init G hn0) hEm ?_ ?_ ?_ (Harness.wordsOf n)
    Block.options Block.dummyfile Block.emitGenerator Block.dispatchSparse hAut bg bl bp bo bst bc
    capD bD
  · intro i hi
    show (sparseRun G).2.canonlab[i]! < n
    rw [hcl0]
    have hm : (Nauty.Sparse.runColored G).canonlab[i]! ∈ List.range n := by
      refine (Nauty.Sparse.canonlab_perm G).mem_iff.1 ?_
      rw [getElem!_pos _ i (by rw [hsz]; exact hi)]
      exact Array.getElem_mem_toList _
    exact List.mem_range.1 hm
  · intro u hu
    show ∃ i < n, (sparseRun G).2.canonlab[i]! = u
    rw [hcl0]
    have hm : u ∈ (Nauty.Sparse.runColored G).canonlab.toList :=
      (Nauty.Sparse.canonlab_perm G).mem_iff.2 (List.mem_range.2 hu)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
    have hi' : i < n := by simpa [hsz] using hi
    refine ⟨i, hi', ?_⟩
    rw [getElem!_pos _ i (by rw [hsz]; exact hi')]
    simpa using he
  · show sparseOps.Fits (graphOf G) (sparseRun G).2.canong.toRows (sparseRun G).2.canonlab
      (sparseRun G).2.samerows
    rw [htw]
    exact sparse_store_fits ((Nauty.Sparse.runState_store G).congr rfl rfl rfl)

/-- `sparsenauty` meets `sparsenautySpec`, for an `Em` with the emission laws
whose words at the root are those of `gens`. -/
theorem sparsenauty_ok (G : Sparse.Colored n k) (hn0 : 0 < n) (hnmax : n ≤ 65536)
    (Em : Bool → Nat → Nat → Nauty.Sparse.State n → List Int)
    (hOff : EmLawOffG Em (graphOf G)) (hFirst : EmLawFirstG Em (graphOf G))
    (gens : List (Array Nat))
    (hEm : Em true 1 (partOf G).2.length (sparseRoot G) = gensWords gens n)
    (gl : Arrs) (bg bl bp bo bst bc : block) :
    Satisfies Statement.xi sparseGe (.Internal sparse.fn.sparsenauty)
      (sparsenautySpec G gens gl bg bl bp bo bst bc) := by
  have hn : n + 2 < nautyInfinity := by simp only [nautyInfinity]; omega
  obtain ⟨t', htw⟩ := sparse_run_twG G hn0 hn
  refine sparsenauty_satisfies G (sparseBlank G) gens gl bg bl bp bo bst bc ?_
    (fun capD bD => sparse_nauty_satisfies G hn0 hnmax Em hOff hFirst gens hEm
      automCb_emit_sparse gl bg bl bp bo bst bc capD bD)
  show SameResult G (sparseRun G).2
  rw [htw]
  have h := sameResult_run G
  exact ⟨h.canonlab, h.orbits, h.rows, h.numorbits, h.numgenerators, h.numnodes, h.numbadleaves,
    h.maxlevel, h.tctotal, h.canupdates⟩

theorem sparse_run_emitted (G : Sparse.Colored n k) (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) :
    (sparseRun G).2.emitted = (Nauty.Sparse.runColored G).emitted := by
  obtain ⟨t', h⟩ := sparse_run_twG G hn0 hn
  rw [h]; rfl

/-- At the root, `emWordsG` is the words of HexGraphIso's emitted generators. -/
theorem sparse_emWords_root (G : Sparse.Colored n k) (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) :
    emWordsG (graphOf G) true 1 (partOf G).2.length (sparseRoot G) =
      gensWords (Nauty.Sparse.runColored G).emitted.toList n := by
  rw [emWordsG_empty _ _ _ _ _ rfl]
  exact congrArg (fun e => gensWords (Array.toList e) n) (sparse_run_emitted G hn0 hn)

end NautyVerified.Proofs.Sparsenauty
