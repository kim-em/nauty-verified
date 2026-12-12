import Track4.Fn.Refine.TrivialInv
import NautyVerified.Spec.Bestcell

/-!
# The trivial pass: HexGraphIso's side

The steps of `splitCellLoop`, `trivialSplit` and `trivialCell` (after the Clight proof,
`NautyVerified/Proofs/Refine/Trivial.lean`), and `tr_next`: one cell of the pass keeps `TrS`.
-/

namespace Track4.Fn.RefineP

open Hex.GraphIso.Nauty (VSet RefineSt splitCellLoop trivialSplit trivialCell cellEnd)

/-! ## The two-pointer loop -/

theorem tr_split_stop {n : Nat} (gRow : VSet n) (F : Nat) (lab : Array Nat) {c1 c2 : Int}
    (h : c2 < c1) : splitCellLoop gRow F lab c1 c2 = (lab, c1, c2) := by
  cases F <;> simp [splitCellLoop, show ¬ c1 ≤ c2 by omega]

theorem tr_split_step {n : Nat} (gRow : VSet n) (F : Nat) (lab : Array Nat) {c1 c2 : Int}
    (h : c1 ≤ c2) :
    splitCellLoop gRow (F + 1) lab c1 c2 =
      if gRow.mem lab[c1.toNat]! then splitCellLoop gRow F lab (c1 + 1) c2
      else splitCellLoop gRow F ((lab.set! c1.toNat lab[c2.toNat]!).set! c2.toNat lab[c1.toNat]!)
        c1 (c2 - 1) := by
  rw [splitCellLoop, ite_eq_left h]

theorem tr_split_c2_le {n : Nat} (gRow : VSet n) :
    ∀ (F : Nat) (lab : Array Nat) (c1 c2 : Int), (splitCellLoop gRow F lab c1 c2).2.2 ≤ c2
  | 0, _, _, _ => by simp [splitCellLoop]
  | F + 1, lab, c1, c2 => by
    rw [splitCellLoop]
    split
    · split
      · exact tr_split_c2_le gRow F _ _ _
      · have := tr_split_c2_le gRow F ((lab.set! c1.toNat lab[c2.toNat]!).set! c2.toNat
          lab[c1.toNat]!) c1 (c2 - 1)
        omega
    · exact Int.le_refl _

/-! ## The bookkeeping -/

theorem tr_mash_lt (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 32768 := by
  unfold Hex.GraphIso.Nauty.mash
  have := Nat.and_le_right (n := (l ^^^ 27421) + i) (m := 32767)
  omega

/-- `trivialSplit`'s common part. -/
abbrev tr_mid {n : Nat} (level k : Nat) (st : RefineSt n) : RefineSt n :=
  { st with
    ptn := st.ptn.set! k level
    longcode := Hex.GraphIso.Nauty.mash st.longcode k
    numcells := st.numcells + 1 }

theorem tr_tsplit_eq {n : Nat} (level cell1 cell2 c1 : Nat) (c2 : Int) (st : RefineSt n)
    (hA : (cell1 : Int) ≤ c2) (hB : c1 ≤ cell2) :
    trivialSplit level cell1 cell2 (c1 : Int) c2 st =
      if st.active.mem cell1 = true ∨ cell2 - c1 ≤ c2.toNat - cell1 then
        { tr_mid level c2.toNat st with
          active := st.active.insert c1
          hint := if c1 = cell2 then c1 else st.hint }
      else
        { tr_mid level c2.toNat st with
          active := st.active.insert cell1
          hint := if c2.toNat = cell1 then cell1 else st.hint } := by
  unfold trivialSplit
  simp only [Int.ofNat_eq_natCast]
  rw [ite_eq_left ⟨hA, by omega⟩]
  by_cases h1 : st.active.mem cell1 = true ∨ cell2 - c1 ≤ c2.toNat - cell1
  · rw [ite_eq_left (by simpa using h1), ite_eq_left h1]
    by_cases h2 : c1 = cell2
    · rw [ite_eq_left (by simpa using h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (by simpa using h2), ite_eq_right h2]; rfl
  · rw [ite_eq_right (by simpa using h1), ite_eq_right h1]
    by_cases h2 : c2.toNat = cell1
    · rw [ite_eq_left (by simpa using h2), ite_eq_left h2]
    · rw [ite_eq_right (by simpa using h2), ite_eq_right h2]

theorem tr_tsplit_stop {n : Nat} (level cell1 cell2 c1 : Nat) (c2 : Int) (st : RefineSt n)
    (h : ¬ ((cell1 : Int) ≤ c2 ∧ c1 ≤ cell2)) :
    trivialSplit level cell1 cell2 (c1 : Int) c2 st = st := by
  unfold trivialSplit
  simp only [Int.ofNat_eq_natCast]
  rw [ite_eq_right (by intro h'; exact h ⟨h'.1, by omega⟩)]

/-- What `trivialSplit` changes. -/
theorem tr_tsplit_fields {n : Nat} (level cell1 cell2 : Nat) (c1 c2 : Int) (st : RefineSt n) :
    trivialSplit level cell1 cell2 c1 c2 st = st ∨
      ((cell1 : Int) ≤ c2 ∧ c1 ≤ cell2 ∧
        (trivialSplit level cell1 cell2 c1 c2 st).maxpos = st.maxpos ∧
        (trivialSplit level cell1 cell2 c1 c2 st).numcells = st.numcells + 1 ∧
        (trivialSplit level cell1 cell2 c1 c2 st).ptn = st.ptn.set! c2.toNat level ∧
        ((trivialSplit level cell1 cell2 c1 c2 st).hint = st.hint ∨
          (trivialSplit level cell1 cell2 c1 c2 st).hint = c1.toNat ∨
          (trivialSplit level cell1 cell2 c1 c2 st).hint = cell1) ∧
        (trivialSplit level cell1 cell2 c1 c2 st).longcode < 32768) := by
  have hm := tr_mash_lt st.longcode c2.toNat
  by_cases h : c2 ≥ (cell1 : Int) ∧ c1 ≤ (cell2 : Int)
  · refine .inr ⟨h.1, h.2, ?_⟩
    simp only [trivialSplit, Int.ofNat_eq_natCast]
    rw [ite_eq_left h]
    split
    · split
      · exact ⟨rfl, rfl, rfl, .inr (.inl rfl), hm⟩
      · exact ⟨rfl, rfl, rfl, .inl rfl, hm⟩
    · split
      · exact ⟨rfl, rfl, rfl, .inr (.inr rfl), hm⟩
      · exact ⟨rfl, rfl, rfl, .inl rfl, hm⟩
  · left
    simp only [trivialSplit, Int.ofNat_eq_natCast]
    rw [ite_eq_right h]

theorem tr_tcell_self {n : Nat} (level : Nat) (gRow : VSet n) (c : Nat) (st : RefineSt n) :
    trivialCell level gRow c c st = st := by
  simp [trivialCell]

theorem tr_tcell_ne {n : Nat} (level : Nat) (gRow : VSet n) {c e : Nat} (st : RefineSt n)
    (h : c ≠ e) :
    trivialCell level gRow c e st =
      trivialSplit level c e (splitCellLoop gRow (e - c + 2) st.lab c e).2.1
        (splitCellLoop gRow (e - c + 2) st.lab c e).2.2
        { st with lab := (splitCellLoop gRow (e - c + 2) st.lab c e).1 } := by
  simp [trivialCell, h]

/-! ## One cell keeps `TrS` -/

theorem tr_next {P : RP} {gRow : VSet P.n} {st0 R stc : RefineSt P.n} {c : Nat}
    (h : TrS P gRow st0 R c stc) (hc : c < P.n) (hs0 : st0.ptn.size = P.n)
    (hl0 : st0.ptn[P.n - 1]! ≤ P.level) (hlev : P.level < 2147483648) :
    TrS P gRow st0 R (cellEnd st0.ptn P.level c + 1)
      (trivialCell P.level gRow c (cellEnd st0.ptn P.level c) stc) := by
  have hspec := NautyVerified.Spec.cellEnd_spec hs0 hc hl0
  obtain ⟨F, hF, hR⟩ := h.fuel
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [tr_goT_succ _ _ _ _ _ _ hc] at hR
  generalize hen : cellEnd st0.ptn P.level c = en at hspec hR ⊢
  obtain ⟨hce, hen', -, -⟩ := hspec
  have hok := h.ok
  have hpsz := hok.ptnSize
  have hF : (∀ j, en < j → (trivialCell P.level gRow c en stc).ptn[j]! = stc.ptn[j]!) ∧
      (∀ i < P.n, (trivialCell P.level gRow c en stc).ptn[i]! < 2147483648) ∧
      (trivialCell P.level gRow c en stc).numcells ≤ stc.numcells + 1 ∧
      (trivialCell P.level gRow c en stc).hint < P.n ∧
      (trivialCell P.level gRow c en stc).maxpos = stc.maxpos ∧
      (trivialCell P.level gRow c en stc).longcode < 2147483648 := by
    by_cases hce' : c = en
    · subst hce'
      rw [tr_tcell_self]
      exact ⟨fun _ _ => rfl, h.small, Nat.le_succ _, h.hint, rfl, h.code⟩
    · rw [tr_tcell_ne _ _ _ hce']
      have hle := tr_split_c2_le gRow (en - c + 2) stc.lab c en
      rcases tr_tsplit_fields P.level c en (splitCellLoop gRow (en - c + 2) stc.lab c en).2.1
          (splitCellLoop gRow (en - c + 2) stc.lab c en).2.2
          { stc with lab := (splitCellLoop gRow (en - c + 2) stc.lab c en).1 } with
        heq | ⟨hA, hB, hmax, hnum, hptn, hhint, hcd⟩
      · rw [heq]
        exact ⟨fun _ _ => rfl, h.small, Nat.le_succ _, h.hint, rfl, h.code⟩
      · refine ⟨fun j hj => ?_, fun i hi => ?_, by rw [hnum]; exact Nat.le_refl _, ?_, hmax, by omega⟩
        · rw [hptn, Array.getElem!_set!_ne _ _ _ _ (by omega)]
        · rw [hptn]
          by_cases hi' : i = (splitCellLoop gRow (en - c + 2) stc.lab c en).2.2.toNat
          · rw [hi', Array.getElem!_set!_self _ _ _ (by simp only; omega)]; exact hlev
          · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi')]; exact h.small i hi
        · rcases hhint with h' | h' | h' <;> rw [h']
          · exact h.hint
          · omega
          · omega
  obtain ⟨hagr, hsm, hnum, hhint, hmax, hcd⟩ := hF
  exact { cn := hen'
          fuel := ⟨F', by omega, hR⟩
          agree := fun j h1 h2 => by rw [hagr j (by omega)]; exact h.agree j (by omega) h2
          ok := Hex.GraphIso.Nauty.trivialCell_stOk hok hen'
          small := hsm
          nc := by have := h.nc; omega
          hint := hhint
          maxpos := by rw [hmax]; exact h.maxpos
          code := hcd }

/-! ## Arrays as cells -/

theorem tr_upd_set {n : Nat} {f : Nat → Int} {a : Array Nat} (hsz : a.size = n)
    (h : ∀ i < n, f i = (a[i]! : Int)) {k : Nat} (hk : k < n) (x : Nat) :
    ∀ i < n, upd f k x i = ((a.set! k x)[i]! : Int) := by
  intro i hi
  by_cases hik : i = k
  · subst hik; rw [Array.getElem!_set!_self _ _ _ (by omega)]; simp [upd]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hik)]; simp [upd, hik, h i hi]

theorem tr_small_set {n : Nat} {a : Array Nat} (h : ∀ j < n, a[j]! < n) {k x : Nat}
    (hx : x < n) : ∀ j < n, (a.set! k x)[j]! < n := by
  intro j hj
  by_cases hjk : k = j
  · subst hjk
    by_cases hs : k < a.size
    · rw [Array.getElem!_set!_self _ _ _ hs]; exact hx
    · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right hs]; exact h k hj
  · rw [Array.getElem!_set!_ne _ _ _ _ hjk]; exact h j hj

end Track4.Fn.RefineP
