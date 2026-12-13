import NautyVerified.Proofs.Sparse.RefineSg.HexNtCell
import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Model

/-!
# The nontrivial pass's division loop against the fold of `splitCounts`

`divide_nt`: `divide P false` over `hcl[i..hc-1]` computes the fold of
`splitCounts level · false` over the same touched cells, track 1's `Fold` invariant giving
each cell's facts (a nontrivial cell with counts at most the splitter cell's length), the
admissible result (so the queue has at most `n` entries) and the cell budget.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell bcount)
open Hex.GraphIso.Nauty.Sparse (RefineSt CellQueue perm_bound splitCounts)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial (Fold)

variable {n : Nat}

theorem queue_size_le {level : Nat} {b : RefineSt n} (hV : b.Valid level) : b.queue.size ≤ n := by
  have := length_le_of_nodup (n := n) hV.queue.set.nodup (fun v hv => hV.queue.set.bound hv)
  simpa using this

/-- A step from a state within the cell budget is within it. -/
theorem step_budget {level : Nat} {s0 b : RefineSt n} (hs : RefineSt.Step level s0 b)
    (hbud : s0.numcells + n ≤ 2 * n + bcount s0.ptn level n) :
    b.numcells + n ≤ 2 * n + bcount b.ptn level n ∧ b.numcells ≤ 2 * n := by
  have h1 := hs.cuts.count
  have h2 := Hex.GraphIso.Nauty.bcount_le b.ptn level n
  have h3 := Hex.GraphIso.Nauty.bcount_le s0.ptn level n
  omega

/-- `divide P false` over `hcl[i..hc-1]` is the fold of `splitCounts` over those touched cells. -/
theorem divide_nt {P : Par} {level len : Nat} {ends : Array Nat} {s0 : RefineSt n}
    (hn : P.n = n) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m) (hlev : P.level = (level : Int)) (hlen : len ≤ n)
    (hs0 : s0.Valid level) (hbud : s0.numcells + n ≤ 2 * n + bcount s0.ptn level n) :
    ∀ (l : List Nat) (f i hc : Nat) (s : St) (b : RefineSt n), NRep P s b → Fold level len ends s0 b l →
      (∀ j < l.length, s.hcl (i + j) = (l[j]! : Int)) → i + l.length = hc → l.length ≤ f →
      ∃ s', divide P false f i hc s = some s' ∧
        NRep P s' (l.foldl (fun t a => splitCounts level a false t) b) ∧ Keep s s'
  | [], f, i, hc, s, b, h, _, _, hl, _ => by
    simp only [List.length_nil, Nat.add_zero] at hl
    subst hl
    refine ⟨s, ?_, h, Keep.refl s⟩
    cases f <;> simp [divide]
  | a :: l, f, i, hc, s, b, h, hF, hhcl, hl, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have ha : (s.hcl i).toNat = a := by
      have := hhcl 0 (by simp); simp at this; rw [this]; simp
    obtain ⟨-, hcell, hlt, hb, hk⟩ := hF.head
    have hF' := hF.next hs0 hlen
    have hV := hF.valid
    obtain ⟨-, hnc⟩ := step_budget hF.step hbud
    obtain ⟨-, hN⟩ := step_budget hF'.step hbud
    obtain ⟨s1, e1, h1, k1⟩ := ntCell_rep (first := a) hn hn30 hM hlev h hV.lab hV.scratch.starts_size hV.size
      (fun i hi => (hV.queue_cell hi).1) hcell hlt hb (fun q h1 h2 => Nat.le_trans (hk q h1 h2) hlen) hnc
      (queue_size_le hF'.valid) hN
    obtain ⟨s2, e2, h2, k2⟩ := divide_nt hn hn30 hM hlev hlen hs0 hbud l f (i + 1) hc s1 _ h1 hF'
      (fun j hj => by rw [k1.hcl, show i + 1 + j = i + (j + 1) by omega]; simpa using hhcl (j + 1) (by simp; omega))
      (by simp at hl; omega) (by simp at hf; omega)
    refine ⟨s2, ?_, h2, k1.trans k2⟩
    simp only [divide]
    rw [if_pos (by simp at hl; omega), ha, e1]
    exact e2

end NautyVerified.Sparse.RefineSg
