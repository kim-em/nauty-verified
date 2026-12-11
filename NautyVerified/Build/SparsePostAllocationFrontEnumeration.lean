import CompCert4Lean.Prototype.Services
import Std.Data.HashSet.Lemmas
import Std.Data.TreeSet.Lemmas

/-! A kernel-reducible implementation of the production block enumeration. -/

namespace NautyVerified.Build.SparseBlockEnumeration

open CompCert4Lean Backend Prototype Foundation.Numbers.Rocq.Coq Lib.Maps

private abbrev Nodes := Std.TreeSet Nat

private def Related (hash : Std.HashSet Nat) (tree : Nodes) : Prop :=
  ∀ k, hash.contains k = tree.contains k

private theorem related_empty : Related ∅ ∅ := by
  intro k
  simp [Std.TreeSet.contains_emptyc]

private theorem Related.insert {hash : Std.HashSet Nat} {tree : Nodes}
    (h : Related hash tree) (key : Nat) : Related (hash.insert key) (tree.insert key) := by
  intro k
  rw [Std.HashSet.contains_insert, Std.TreeSet.contains_insert, h k]
  congr 1
  change (key == k) = (compare key k == .eq)
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, Nat.compare_eq_eq])

private def joinVisit (source : LTL.function) : Nat → List positive → Nodes → Nodes → Nodes
  | 0, _, _, joins => joins
  | _ + 1, [], _, joins => joins
  | fuel + 1, node :: pending, visited, joins =>
      let key := posToNat node
      if visited.contains key then joinVisit source fuel pending visited (joins.insert key)
      else
        let successors := (PTree.get node source.fn_code).map LTL.successors_block |>.getD []
        joinVisit source fuel (List.append successors pending) (visited.insert key) joins

private theorem joinVisit_related (source : LTL.function) (fuel : Nat) (pending : List positive)
    {visited joins : Std.HashSet Nat} {visited' joins' : Nodes}
    (hv : Related visited visited') (hj : Related joins joins') :
    Related (Prototype.joinPoints.visit source fuel pending visited joins)
      (joinVisit source fuel pending visited' joins') := by
  induction fuel generalizing pending visited joins visited' joins' with
  | zero => exact hj
  | succ fuel ih =>
    cases pending with
    | nil => exact hj
    | cons node pending =>
      simp only [Prototype.joinPoints.visit, joinVisit, hv (posToNat node)]
      split
      · exact ih _ hv (hj.insert _)
      · exact ih _ (hv.insert _) hj

private def joinPoints (source : LTL.function) : Nodes :=
  let edges := (PTree.elements (A := LTL.bblock) source.fn_code).foldl
    (fun count (_, block) => count + (LTL.successors_block block).length) 0
  joinVisit source (edges + 1) [source.fn_entrypoint] ∅ ∅

private theorem joinPoints_related (source : LTL.function) :
    Related (Prototype.joinPoints source) (joinPoints source) :=
  joinVisit_related source _ _ related_empty related_empty

private def layoutBlock (source : LTL.function) (joins : Nodes) :
    Nat → positive → Nodes → List positive → List positive × List positive × Nodes
  | 0, node, visited, block => (block.reverse, [node], visited)
  | fuel + 1, node, visited, block =>
      if visited.contains (posToNat node) then (block.reverse, [], visited)
      else
        let visited := visited.insert (posToNat node)
        let block := node :: block
        let instructions := (PTree.get node source.fn_code).getD []
        match branchTarget instructions with
        | some target =>
            if joins.contains (posToNat target) then (block.reverse, [target], visited)
            else layoutBlock source joins fuel target visited block
        | none => (block.reverse, LTL.successors_block instructions, visited)

private theorem layoutBlock_related (source : LTL.function) {joins : Std.HashSet Nat} {joins' : Nodes}
    (hj : Related joins joins') (fuel : Nat) (node : positive) (block : List positive)
    {visited : Std.HashSet Nat} {visited' : Nodes} (hv : Related visited visited') :
    let left := Prototype.layoutBlock source joins fuel node visited block
    let right := layoutBlock source joins' fuel node visited' block
    left.1 = right.1 ∧ left.2.1 = right.2.1 ∧ Related left.2.2 right.2.2 := by
  induction fuel generalizing node block visited visited' with
  | zero => exact ⟨rfl, rfl, hv⟩
  | succ fuel ih =>
    simp only [Prototype.layoutBlock, layoutBlock, hv (posToNat node)]
    split
    · exact ⟨rfl, rfl, hv⟩
    · cases branchTarget ((PTree.get (A := LTL.bblock) node source.fn_code).getD []) with
      | some target =>
        dsimp only
        rw [hj (posToNat target)]
        split
        · exact ⟨rfl, rfl, hv.insert _⟩
        · exact ih _ _ (hv.insert _)
      | none => exact ⟨rfl, rfl, hv.insert _⟩

private def visit (source : LTL.function) (bound : Nat) (joins : Nodes) :
    Nat → List positive → Nodes → List (Nat × List positive) → List (Nat × List positive)
  | 0, _, _, blocks => blocks
  | _ + 1, [], _, blocks => blocks
  | fuel + 1, node :: pending, visited, blocks =>
      if visited.contains (posToNat node) then visit source bound joins fuel pending visited blocks
      else
        let (block, successors, visited) := layoutBlock source joins bound node visited []
        let minimum := block.foldl (fun minimum node => min minimum (posToNat node)) (posToNat node)
        visit source bound joins fuel (successors ++ pending) visited ((minimum, block) :: blocks)

private theorem visit_eq (source : LTL.function) (bound : Nat) {joins : Std.HashSet Nat} {joins' : Nodes}
    (hj : Related joins joins') (fuel : Nat) (pending : List positive) (blocks : List (Nat × List positive))
    {visited : Std.HashSet Nat} {visited' : Nodes} (hv : Related visited visited') :
    Prototype.enumerateBlocks.visit source bound joins fuel pending visited blocks =
      visit source bound joins' fuel pending visited' blocks := by
  induction fuel generalizing pending blocks visited visited' with
  | zero => rfl
  | succ fuel ih =>
    cases pending with
    | nil => rfl
    | cons node pending =>
      simp only [Prototype.enumerateBlocks.visit, visit, hv (posToNat node)]
      split
      · exact ih _ _ hv
      · have h := layoutBlock_related source hj bound node [] hv
        generalize Prototype.layoutBlock source joins bound node visited [] = left at h ⊢
        generalize layoutBlock source joins' bound node visited' [] = right at h ⊢
        obtain ⟨block, successors, visited⟩ := left
        obtain ⟨block', successors', visited'⟩ := right
        obtain ⟨rfl, rfl, h⟩ := h
        exact ih _ _ h

/-- Enumerate blocks in production order with tree sets for visited and join nodes. -/
def enumerate (source : LTL.function) : List positive :=
  let bound := (PTree.elements (A := LTL.bblock) source.fn_code).length + 1
  let joins := joinPoints source
  let edges := (PTree.elements (A := LTL.bblock) source.fn_code).foldl
    (fun count (_, block) => count + (LTL.successors_block block).length) 0
  ((visit source bound joins (edges + 1) [source.fn_entrypoint] ∅ []).mergeSort
    (fun left right => left.1 ≥ right.1)).flatMap Prod.snd

theorem enumeration_eq : Prototype.enumeration = enumerate := by
  funext source
  unfold Prototype.enumeration Prototype.enumerateBlocks enumerate
  dsimp only
  rw [visit_eq source _ (joinPoints_related source) _ _ _ related_empty]

end NautyVerified.Build.SparseBlockEnumeration
