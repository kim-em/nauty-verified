import NautyVerified.Statement.DenseOf
import NautyVerified.Proofs.SparseHarness.Spec
import NautyVerified.Proofs.SparseHarness.Main
import NautyVerified.Proofs.Sparsenauty.Nauty

/-!
# The end-to-end theorem for sparse nauty, from `main`'s specification

The sparse counterparts of `Statement/DenseOf.lean`:

- `init_mem_some_sparse`: the linked sparse program has an initial memory
  (`initOk` evaluated by the kernel on it, `initOk_sparse`).
- `exec_of_main_sparse`: a specification `main` satisfies from the initial
  memory gives an execution of the sparse program from its initial state to
  `main`'s return.
- `sparse_binary_of_main`: `sparsenauty_binary_correct`'s statement from
  `main` meeting `sparseMainSpec G ins`.
- `sparsenauty_binary_correct_of`: `sparsenauty_binary_correct`'s statement
  through `sparse_main_satisfies` and `sparsenauty_ok`, for generators `gens`
  whose words are `expectedSparse G`'s first block and an emission `Em` with
  the emission laws whose words at the root are those of `gens`.
- `sparse_gensWords_emitted`: the words of `runColored G`'s emitted generators
  are `expectedSparse G`'s first block.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.Common.Smallstep CompCert4Lean.Common.Values CompCert4Lean.Common.AST
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Memory
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Proofs
open Hex.GraphIso

/-! ## The initial memory exists -/

kernel_rfl initOk_sparse : initOk Top.sparseProg = true

/-- The linked sparse program has an initial memory. -/
theorem init_mem_some_sparse : ∃ m, Genv.init_mem Top.sparseProg = some m := init_mem_of initOk_sparse

/-! ## An execution from a specification of `main` -/

kernel_rfl prog_main_sparse : Source.sparse.locals.prog_main = Source.sparse.id.main

theorem type_main_sparse :
    type_of_fundef (.Internal Source.sparse.fn.main : fundef) =
      .Tfunction [] Cfrontend.Ctypes.type_int32s cc_default := rfl

theorem star_of_steps_sparse {s s' : state} {t : trace} (h : Steps xi Program.sparseGe s t s') :
    LPStar Source.sparse.locals s t s' := by
  exact h.toStar

/-- The initial state of the linked sparse program: a call of `main` in the initial memory. -/
theorem initial_main_sparse {m₀ : mem} (hm : Genv.init_mem Top.sparseProg = some m₀) :
    (LP Source.sparse.locals).initial_state (.Callstate (.Internal Source.sparse.fn.main) [] .Kstop m₀) := by
  refine .intro Sparsenauty.Block.main _ m₀ hm ?_ ?_ type_main_sparse
  · rw [prog_main_sparse, ← Top.sparse_ge_eq]; exact Sparsenauty.find_main
  · rw [← Top.sparse_ge_eq]; exact Sparsenauty.funct_main

/-- A specification that the sparse `main` satisfies from the initial memory
describes an execution of the program from its initial state to `main`'s
return. -/
theorem exec_of_main_sparse {S : FunSpec}
    (h : Satisfies xi Program.sparseGe (.Internal Source.sparse.fn.main) S)
    (hpre : ∀ m, Genv.init_mem Top.sparseProg = some m → S.pre [] m) :
    ∃ m₀ t v m', (LP Source.sparse.locals).initial_state
        (.Callstate (.Internal Source.sparse.fn.main) [] .Kstop m₀) ∧
      LPStar Source.sparse.locals (.Callstate (.Internal Source.sparse.fn.main) [] .Kstop m₀) t
        (.Returnstate v .Kstop m') ∧
      S.post [] m₀ t v m' := by
  obtain ⟨m₀, hm⟩ := init_mem_some_sparse
  obtain ⟨t, v, m', hs, hq⟩ := h [] m₀ (hpre m₀ hm) .Kstop trivial
  exact ⟨m₀, t, v, m', initial_main_sparse hm, star_of_steps_sparse hs, hq⟩

/-! ## The end-to-end theorem -/

/-- `sparsenauty_binary_correct`, given that `main` meets `sparseMainSpec G ins W`
for the segments `W` of every input text of `ins`. -/
theorem sparse_binary_of_main {n k : Nat} (G : Sparse.Colored n k) {ins : List Int}
    {tp : X86.Asm.program} (hc : SparseCompiled tp)
    (hmain : ∀ W, Proofs.IO.SegsFor W 0 ins →
      Satisfies xi Program.sparseGe (.Internal Source.sparse.fn.main)
        (SparseHarness.sparseMainSpec G ins W)) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) := by
  refine binary_of_backward (sparse_backward tp hc xi) ?_
  intro s hs
  obtain ⟨W, hW, hpre⟩ := Proofs.IO.segs_of_input hs
  obtain ⟨m₀, t, v, m', hinit, hstar, hv, hr, hw, hz⟩ :=
    exec_of_main_sparse (hmain W hW) fun _ hm => ⟨rfl, hm⟩
  subst hv
  exact ⟨_, _, t, hinit, hstar, .intro _ m', by rw [hr]; exact hpre, hz, hw⟩

/-- `sparsenauty_binary_correct`, given generators `gens` whose words are
`expectedSparse G`'s first block and an `Em` with the emission laws whose words
at the root are those of `gens` (`sparsenauty_ok`). -/
theorem sparsenauty_binary_correct_of {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {tp : X86.Asm.program} (hc : SparseCompiled tp)
    (gens : List (Array Nat)) (hgens : Search.gensWords gens n = SparseHarness.autosWordsS G)
    (Em : Bool → Nat → Nat → Hex.GraphIso.Nauty.Sparse.State n → List Int)
    (hOff : Search.EmLawOffG Em (Sparsenauty.graphOf G))
    (hFirst : Search.EmLawFirstG Em (Sparsenauty.graphOf G))
    (hEm : Em true 1 (Sparsenauty.partOf G).2.length (Sparsenauty.sparseRoot G) =
      Search.gensWords gens n) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) :=
  sparse_binary_of_main G hc fun W hW => SparseHarness.sparse_main_satisfies G gens ins W hW hins hn
    hmax hk hgens (Sparsenauty.sparsenauty_ok G hn hmax Em hOff hFirst gens hEm)

/-- The words of the emitted generators are `expectedSparse`'s first block. -/
theorem sparse_gensWords_emitted {n k : Nat} (G : Sparse.Colored n k) :
    Search.gensWords (Nauty.Sparse.runColored G).emitted.toList n = SparseHarness.autosWordsS G := by
  refine Top.gensWords_sized _ fun γ hγ => ?_
  rw [← Nauty.Sparse.emittedGenerators_raw G] at hγ
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hγ
  simp

end NautyVerified.Statement
