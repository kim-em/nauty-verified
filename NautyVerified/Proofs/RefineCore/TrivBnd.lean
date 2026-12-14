import HexGraphIso.Nauty.Spec.Equivariance

/-!
# Bounds after a trivial-splitter pass

`refineTrivial_bnd`: HexGraphIso's `refineTrivial` keeps `ptn` and `hint` below their bounds
and `maxpos`, and adds at most `n` cells. (`RefineCells.BoundsHex` is the same for the
nontrivial pass.)
-/

namespace NautyVerified.RefineCore

open Hex.GraphIso.Nauty

theorem small_set {n B : Nat} {a : Array Nat} (hs : a.size = n) (h : ∀ i < n, a[i]! < B)
    (j : Nat) {v : Nat} (hv : v < B) : ∀ i < n, (a.set! j v)[i]! < B := fun i hi => by
  by_cases hij : j = i
  · subst hij; rw [Array.getElem!_set!_self _ _ _ (by omega)]; exact hv
  · rw [Array.getElem!_set!_ne _ _ _ _ hij]; exact h i hi

theorem trivialCell_bnd {n level : Nat} (gRow : VSet n) {c e : Nat} (hc : c ≤ e) (he : e < n)
    {st : RefineSt n} (hs : st.ptn.size = n) (hsm : ∀ i < n, st.ptn[i]! < 2 ^ 31)
    (hl : level < 2 ^ 31) (hh : st.hint < n) :
    (trivialCell level gRow c e st).ptn.size = n ∧
      (∀ i < n, (trivialCell level gRow c e st).ptn[i]! < 2 ^ 31) ∧
      (trivialCell level gRow c e st).hint < n ∧
      (trivialCell level gRow c e st).maxpos = st.maxpos ∧
      (trivialCell level gRow c e st).numcells ≤ st.numcells + 1 := by
  unfold trivialCell
  split
  · exact ⟨hs, hsm, hh, rfl, by omega⟩
  · unfold trivialSplit
    split
    · split
      · split
        · next h1 h2 h3 =>
          exact ⟨by simp [hs], small_set hs hsm _ hl, by simp at h3 ⊢; omega, rfl, by simp⟩
        · exact ⟨by simp [hs], small_set hs hsm _ hl, hh, rfl, by simp⟩
      · split
        · exact ⟨by simp [hs], small_set hs hsm _ hl, by simp; omega, rfl, by simp⟩
        · exact ⟨by simp [hs], small_set hs hsm _ hl, hh, rfl, by simp⟩
    · exact ⟨hs, hsm, hh, rfl, by simp⟩

theorem refineTrivial_go_bnd {n level : Nat} (gRow : VSet n) :
    ∀ (cs : List (Nat × Nat)) (st : RefineSt n), (∀ p ∈ cs, p.1 ≤ p.2 ∧ p.2 < n) →
      st.ptn.size = n → (∀ i < n, st.ptn[i]! < 2 ^ 31) → level < 2 ^ 31 → st.hint < n →
      (refineTrivial.go level gRow cs st).ptn.size = n ∧
        (∀ i < n, (refineTrivial.go level gRow cs st).ptn[i]! < 2 ^ 31) ∧
        (refineTrivial.go level gRow cs st).hint < n ∧
        (refineTrivial.go level gRow cs st).maxpos = st.maxpos ∧
        (refineTrivial.go level gRow cs st).numcells ≤ st.numcells + cs.length
  | [], st, _, hs, hsm, _, hh => ⟨hs, hsm, hh, rfl, by simp [refineTrivial.go]⟩
  | (c, e) :: rest, st, hcs, hs, hsm, hl, hh => by
    rw [refineTrivial.go]
    obtain ⟨hc1, hc2⟩ : c ≤ e ∧ e < n := hcs (c, e) (by simp)
    obtain ⟨a1, a2, a3, a4, a5⟩ := trivialCell_bnd gRow hc1 hc2 hs hsm hl hh
    obtain ⟨b1, b2, b3, b4, b5⟩ := refineTrivial_go_bnd gRow rest _
      (fun p hp => hcs p (List.mem_cons_of_mem _ hp)) a1 a2 hl a3
    exact ⟨b1, b2, b3, b4.trans a4, by simp only [List.length_cons]; omega⟩

theorem cells_go_length (ptn : Array Nat) (level n : Nat) :
    ∀ fuel c, (cells.go ptn level n fuel c).length ≤ fuel
  | 0, _ => by simp [cells.go]
  | fuel + 1, c => by
    rw [cells.go]
    split
    · simp only [List.length_cons]; have := cells_go_length ptn level n fuel (cellEnd ptn level c + 1); omega
    · simp

theorem refineTrivial_bnd {n : Nat} (ctx : Ctx n) {level split1 : Nat} {st : RefineSt n}
    (hok : StOk n level st) (hsm : ∀ i < n, st.ptn[i]! < 2 ^ 31) (hl : level < 2 ^ 31)
    (hh : st.hint < n) :
    (∀ i < n, (refineTrivial ctx level split1 st).ptn[i]! < 2 ^ 31) ∧
      (refineTrivial ctx level split1 st).hint < n ∧
      (refineTrivial ctx level split1 st).maxpos = st.maxpos ∧
      (refineTrivial ctx level split1 st).numcells ≤ st.numcells + n := by
  rw [refineTrivial]
  have hcs : ∀ p ∈ cells st.ptn level n, p.1 ≤ p.2 ∧ p.2 < n := fun p hp => by
    have hb := cells_bound (nn := n) (by have := hok.ptnSize; omega) hok.ptnEnd p hp
    have := hok.ptnSize
    exact ⟨cells_le p hp, by omega⟩
  obtain ⟨-, b2, b3, b4, b5⟩ := refineTrivial_go_bnd (level := level) ctx.g[st.lab[split1]!]! _ st hcs
    hok.ptnSize hsm hl hh
  have hlen : (cells st.ptn level n).length ≤ n := cells_go_length _ _ _ _ _
  exact ⟨b2, b3, b4, by omega⟩

end NautyVerified.RefineCore
