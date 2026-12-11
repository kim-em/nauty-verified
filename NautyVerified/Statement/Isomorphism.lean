import NautyVerified.Statement.Final

/-!
# Isomorphism, decided by the compiled dense binary

`densenauty_compiled_binary_iso_iff` is HexGraphIso's correctness theorem for
canonical forms, stated about two runs of the x86-64 program compiled from
nauty's C: run it on `G` and on `H`; the two runs write the same canonical
graph, and `G` and `H` have the same number of vertices of each colour,
exactly when `G` and `H` are isomorphic.

`canonicalGraph n out` reads the canonical graph back out of the numbers the
harness writes for an `n`-vertex graph (`expected`): it skips the generators
(each the tag `1` and `n` images), the canonical labelling and the orbits
(the tags `2` and `3`, each followed by `n` numbers) and the tag `4`, and
keeps the `n * setwordsNeeded n` setwords of the canonical graph that follow.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Behaviors
open Hex.GraphIso

/-- The canonical graph in the numbers the harness writes for an `n`-vertex graph. -/
def canonicalGraph (n : Nat) (out : List Int) : List Int :=
  match out with
  | x :: rest => if x = 1 then canonicalGraph n (rest.drop n) else (out.drop (2 * n + 3)).take (n * setwordsNeeded n)
  | [] => []
termination_by out.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- `canonicalGraph` skips any number of generator blocks, each the tag `1`
and `n` images, up to the first number that is not `1`. -/
theorem canonicalGraph_gens {n : Nat} (gens : List (Array Nat)) (hg : ∀ p ∈ gens, p.size = n)
    (rest : List Int) (hr : rest.head? ≠ some 1) :
    canonicalGraph n (gens.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) ++ rest) =
      (rest.drop (2 * n + 3)).take (n * setwordsNeeded n) := by
  induction gens with
  | nil =>
    cases rest with
    | nil => simp [canonicalGraph]
    | cons x rest => rw [List.flatMap_nil, List.nil_append, canonicalGraph]; simp_all
  | cons p gens ih =>
    have hp : (p.toList.map (fun (i : Nat) => (i : Int))).length = n := by simp [hg p (by simp)]
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc]
    rw [canonicalGraph]
    simp only [↓reduceIte]
    rw [List.drop_left' hp]
    exact ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))

/-- Every generator the dense search emits has exactly `n` images: each one
passes `autom?`, which rejects arrays of any other size. -/
theorem emitted_size {n k : Nat} (G : Colored n k) :
    ∀ p ∈ (Nauty.runColoredTraced G).emitted.toList, p.size = n := by
  intro p hp
  obtain ⟨q, hq⟩ := Nauty.emitted_admitted G hp
  unfold autom? at hq
  split at hq
  · rename_i h
    unfold Perm.ofNatArray? at h
    split at h
    · rename_i hs; exact hs.1
    · simp at h
  · simp at hq

/-- The canonical graph is `n` rows of `setwordsNeeded n` setwords each. -/
theorem length_canonWords {n k : Nat} (G : Colored n k) :
    (canonWords G).length = n * setwordsNeeded n := by
  rw [canonWords, canong_toList, List.length_flatMap]
  simp [Nauty.rowsOf, length_rowWords, Function.comp_def, List.map_const']

/-- `canonicalGraph` reads back the canonical graph from `expected G`. -/
theorem canonicalGraph_expected {n k : Nat} (G : Colored n k) :
    canonicalGraph n (expected G) = canonWords G := by
  rw [expected]
  simp only [List.append_assoc]
  rw [canonicalGraph_gens _ (emitted_size G) _ (by simp)]
  simp only [List.cons_append]
  generalize hL : List.map _ (Nauty.runColoredTraced G).result.canonlab.toList = L
  generalize hO : List.map _ (finalState G).orbits.toList = O
  have hl : L.length = n := by
    simp [← hL, Nauty.runColoredTraced_result, Nauty.canonlab_size]
  have ho : O.length = n := by simp [← hO, finalState_orbits, Aut.size_orbits]
  rw [show 2 * n + 3 = (L.length + (O.length + 1 + 1)) + 1 by omega, List.drop_succ_cons,
    List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show L.length + (O.length + 1 + 1) - L.length = (O.length + 1) + 1 by omega,
    List.drop_succ_cons, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show O.length + 1 - O.length = 0 + 1 by omega, List.drop_succ_cons, List.drop_zero]
  exact List.take_left' (length_canonWords G)

/-- The x86-64 program compiled from the linked dense nauty sources decides
isomorphism. Run it on encodings of `G` and of `H`: both runs terminate, and
they write the same canonical graph, with `G` and `H` having the same number
of vertices of each colour, exactly when `G` and `H` are isomorphic. -/
theorem densenauty_compiled_binary_iso_iff {n k : Nat} (G H : Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {insG insH : List Int}
    (hG : Encodes G insG) (hH : Encodes H insH) {behG behH : program_behavior}
    (runG : program_behaves (X86.Asm.semantics Build.config xi Build.denseAsm.program) behG)
    (runH : program_behaves (X86.Asm.semantics Build.config xi Build.denseAsm.program) behH)
    (consG : Consistent insG behG) (consH : Consistent insH behH) :
    ∃ tG tH, behG = .Terminates tG Lib.Integers.Int.zero ∧
      behH = .Terminates tH Lib.Integers.Int.zero ∧
      (canonicalGraph n (writes tG) = canonicalGraph n (writes tH) ∧
          colorCounts G = colorCounts H ↔ Isomorphic G H) := by
  obtain ⟨tG, rfl, wG⟩ := densenauty_compiled_binary_correct G hn hmax hk hG behG runG consG
  obtain ⟨tH, rfl, wH⟩ := densenauty_compiled_binary_correct H hn hmax hk hH behH runH consH
  refine ⟨tG, tH, rfl, rfl, ?_⟩
  rw [wG, wH, canonicalGraph_expected, canonicalGraph_expected]
  exact canonWords_eq_iff G H

end NautyVerified.Statement
