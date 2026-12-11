import AutomStack
import LinkedSearch
import DenseRows
import HexGraphIso.Nauty.Spec.SpecIso

namespace NautyVerified.Standalone

open Autom Hex.GraphIso.Nauty

set_option maxRecDepth 100000
local instance : Kraken.WellFormedLayout automProgram := automLayout
local instance : Kraken.WellFormedLayout LinkedSearch.search := LinkedSearch.layout

/-- From the isautom symbol in the full linked search to its caller's return
    address, preserving the SysV callee-saved registers. -/
theorem search_isautom_hex (g : AutomGraph) (ra : Int64) (rows : Array (VSet g.n))
    (perm : Array Nat)
    (image : ∀ i < g.n, ∀ w, g.rows i w = denseRowWord rows[i]!.toNat w)
    (lookup : ∀ i < g.n, (g.perm i).toNat = perm[i]!)
    (symm : ∀ i < g.n, ∀ j < g.n, edge g.rows i j = edge g.rows j i)
    (loopless : ∀ i < g.n, edge g.rows i i = false) :
    CallSpec LinkedSearch.search "isautom" ra (PhysicalInput g ra)
      (fun s t => AutomReturn s t (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm))
      (by decide +kernel) := by
  have repr : ∀ i < g.n, ∀ j, rows[i]!.mem j = true ↔ edge g.rows i j = true := by
    intro i hi j
    rw [← denseRowWord_mem rows[i]! j, edge, image i hi]
    simp [BitVec.getMsbD_eq_getLsbD, Nat.mod_lt j (by decide : 0 < 64)]
  have run := linked_isautom_from_memory g ra rows perm repr lookup symm loopless
  intro s input
  apply LinkedSearch.autom_execution
  have inner := run s input
  have located (o : Option Int64) (h : o.isSome) : o.get h = o.getD 0 := by cases o <;> simp_all
  simp only [located] at inner ⊢
  have addr₁ := @Kraken.label?_eq_some_addrOf _ _ LinkedSearch.search LinkedSearch.layout.toLayout
      "isautom" LinkedSearch.isautom (by decide +kernel)
  have addr₂ := @Kraken.label?_eq_some_addrOf _ _ automProgram automLayout.toLayout "isautom" 0 rfl
  change Eventually (step1 (automLayout.apply automProgram)) _ ⟨s, (@Kraken.Labels.label? LinkedSearch.executable.labels "isautom").getD 0⟩
  change Eventually (step1 (automLayout.apply automProgram)) _ ⟨s, (@Kraken.Labels.label? (automLayout.apply automProgram).labels "isautom").getD 0⟩ at inner
  change (@Kraken.Labels.label? LinkedSearch.executable.labels "isautom") = some (LinkedSearch.executable.addrOf LinkedSearch.isautom) at addr₁
  change (@Kraken.Labels.label? (automLayout.apply automProgram).labels "isautom") = some ((automLayout.apply automProgram).addrOf 0) at addr₂
  rw [addr₁]
  rw [addr₂] at inner
  have start : LinkedSearch.executable.addrOf LinkedSearch.isautom =
      (automLayout.apply automProgram).addrOf 0 := by
    have loc : (LinkedSearch.executable.withAddresses.map (·.addr))[LinkedSearch.isautom]? =
        some ((automLayout.apply automProgram).addrOf 0) := by
      rw [LinkedSearch.instruction_addresses]
      decide +kernel
    rw [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq] at loc
    cases cell : LinkedSearch.executable.program[LinkedSearch.isautom]? <;> simp [cell] at loc
    exact loc
  simpa only [Option.getD_some, start] using inner

/-- For a coloured input graph the graph type supplies symmetry and the
    missing diagonal. The caller supplies its actual graph and permutation arrays. -/
theorem search_isautom_colored (g : AutomGraph) (ra : Int64) (G : Hex.GraphIso.Colored g.n k)
    (perm : Array Nat)
    (image : ∀ i < g.n, ∀ w, g.rows i w = denseRowWord (rowsOf G)[i]!.toNat w)
    (lookup : ∀ i < g.n, (g.perm i).toNat = perm[i]!) :
    CallSpec LinkedSearch.search "isautom" ra (PhysicalInput g ra)
      (fun s t => AutomReturn s t (Hex.GraphIso.Nauty.isautom ⟨rowsOf G⟩ perm))
      (by decide +kernel) := by
  have adjacency (i j : Nat) (hi : i < g.n) (hj : j < g.n) :
      edge g.rows i j = G.graph.adj ⟨i,hi⟩ ⟨j,hj⟩ := by
    rw [← mem_rowOf_lt G hi hj, ← getElem!_rowsOf G hi, ← denseRowWord_mem _ j, edge, image i hi]
    simp [BitVec.getMsbD_eq_getLsbD, Nat.mod_lt j (by decide : 0 < 64)]
  apply search_isautom_hex g ra _ perm image lookup
  · intro i hi j hj
    rw [adjacency i j hi hj, adjacency j i hj hi]
    exact G.graph.adj_symm _ _
  · intro i hi
    rw [adjacency i i hi hi]
    exact G.graph.adj_self _

end NautyVerified.Standalone
