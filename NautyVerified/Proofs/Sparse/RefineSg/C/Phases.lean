import NautyVerified.Proofs.Sparse.RefineSg.C.Entry

/-!
# The splitter in phases, and the model facts the C proof needs

`step` is `selectSt` (the splitter off the queue), `delSt` (its bit, `MASH`),
`reset1St`/`reset2St` (`RESETMARKS`), `hitsSt` (the hit pass), `shellSt` (the shellsort
and `MASH(hitcells)`) and `divide` (`step_eq`, by `rfl`).

The `*_inv`/`*_facts` lemmas are facts about the model alone that the C proof uses: that
every phase keeps `Inv`, and the bounds the next phase indexes with.
-/

namespace NautyVerified.Proofs.RefineSg

open NautyVerified.Sparse.RefineSg

def selectSt (P : Par) (s : St) : Nat × Bool × St :=
  match firstTrivial P s with
  | some i => ((s.act i).toNat, true, { s with act := upd s.act i (s.act (s.nactive - 1)), nactive := s.nactive - 1 })
  | none =>
    let isplit := (s.act (s.nactive - 1)).toNat
    (isplit, decide (s.ptn isplit ≤ P.level), { s with nactive := s.nactive - 1 })

def delSt (isplit : Nat) (s : St) : St :=
  { s with active := delElt s.active isplit, longcode := mash s.longcode isplit }

def reset1St (P : Par) (s : St) : St :=
  { s with vm1 := (resetMarks P.vm1sz s.vm1 s.mv1).1, mv1 := (resetMarks P.vm1sz s.vm1 s.mv1).2 }

def reset2St (P : Par) (s : St) : St :=
  { s with vm2 := (resetMarks P.vm2sz s.vm2 s.mv2).1, mv2 := (resetMarks P.vm2sz s.vm2 s.mv2).2 }

def hitsSt (P : Par) (triv : Bool) (isplit : Nat) (s : St) : Option (St × Nat) :=
  if triv then
    let s := reset2St P s
    let x := (s.lab isplit).toNat
    trivHits P (P.d x).toNat (P.v x) (s, 0)
  else cellHits P (P.n - isplit) isplit (s, 0)

def shellSt (r : St × Nat) : St :=
  { r.1 with hcl := shellsort r.1.hcl r.2, longcode := mash r.1.longcode r.2 }

/-- The hit pass's input: the selected splitter, its bit cleared and the marks reset. -/
def preHits (P : Par) (s : St) : St := reset1St P (delSt (selectSt P s).1 (selectSt P s).2.2)

theorem step_eq (P : Par) (s : St) : step P s =
    match hitsSt P (selectSt P s).2.1 (selectSt P s).1 (preHits P s) with
    | none => none
    | some (s', hc) => divide P (selectSt P s).2.1 hc 0 hc (shellSt (s', hc)) := by
  unfold step hitsSt preHits selectSt delSt reset1St reset2St shellSt
  cases firstTrivial P s <;> dsimp only <;>
    (cases resetMarks P.vm1sz _ _; dsimp only) <;> (try cases resetMarks P.vm2sz _ _) <;> rfl

/-! ## Model facts -/

section
variable {P : Par} {s : St}

theorem select_facts (hD : Dims P) (hI : Inv P s) (hg : 0 < s.nactive) :
    (selectSt P s).1 < P.n ∧ Inv P (selectSt P s).2.2 ∧ (selectSt P s).2.2.numcells = s.numcells := by
  have hna := hI.nact
  have hl := hI.act (s.nactive - 1) (by omega)
  unfold selectSt
  cases h : firstTrivial P s with
  | some i =>
    have hi : i < s.nactive := by
      unfold firstTrivial at h
      have := List.mem_range.1 (List.mem_of_find?_eq_some h); omega
    have ha := hI.act i hi
    refine ⟨by simp only; omega, ?_, rfl⟩
    exact { hI with
      act := fun k hk => by
        simp only [upd] at hk ⊢
        split
        · exact hl
        · exact hI.act k (by omega)
      actI := fun k => by
        simp only [upd]; split
        · exact hI.actI _
        · exact hI.actI _
      nact := by simp only; omega }
  | none =>
    refine ⟨by simp only; omega, ?_, rfl⟩
    exact { hI with
      act := fun k hk => hI.act k (by simp only at hk; omega)
      nact := by simp only; omega }

theorem del_inv (hD : Dims P) (hI : Inv P s) (i : Nat) : Inv P (delSt i s) :=
  { hI with code := by have := mash_lt s.longcode i; simp only [delSt]; omega }

theorem reset1_inv (hD : Dims P) (hI : Inv P s) : Inv P (reset1St P s) := by
  have hm := hI.mv1
  unfold reset1St resetMarks
  by_cases h : s.mv1 ≥ 32000
  · rw [if_pos h]
    exact { hI with
      mv1 := by dsimp only; decide
      vm1 := fun i => by
        dsimp only; split
        · decide
        · exact hI.vm1 i }
  · rw [if_neg h]
    exact { hI with mv1 := by dsimp only; omega }

/-- After the hit pass: `Inv`, and `hitcells` cells, each a cell start below `n`. -/
theorem hits_facts (hD : Dims P) (hI : Inv P s) {triv : Bool} {isplit : Nat} (hi : isplit < P.n)
    {r : St × Nat} (hr : hitsSt P triv isplit s = some r) :
    Inv P r.1 ∧ r.2 ≤ P.n ∧ ∀ i < r.2, 0 ≤ r.1.hcl i ∧ r.1.hcl i < P.n := by
  sorry

theorem shell_facts (hD : Dims P) {r : St × Nat} (hI : Inv P r.1) (hc : r.2 ≤ P.n)
    (hcl : ∀ i < r.2, 0 ≤ r.1.hcl i ∧ r.1.hcl i < P.n) :
    Inv P (shellSt r) ∧ ∀ i < r.2, 0 ≤ (shellSt r).hcl i ∧ (shellSt r).hcl i < P.n := by
  sorry

theorem div_inv (hD : Dims P) (hI : Inv P s) {triv : Bool} {hc : Nat} (hcn : hc ≤ P.n)
    (hcl : ∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < P.n) {s' : St} (hd : divide P triv hc 0 hc s = some s') :
    Inv P s' := by
  sorry

end

end NautyVerified.Proofs.RefineSg
