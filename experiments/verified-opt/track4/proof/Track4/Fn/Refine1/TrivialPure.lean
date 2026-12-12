import Track4.Fn.Refine1.Common
import NautyVerified.Spec.Fmptn

/-!
# The trivial pass's pure lemmas

The two-pointer loop (`splitCellLoop`) step by step from the machine's pointers, the cell walk
of `refineTrivialFast` with the live `ptn` (it agrees with the pass-start snapshot from the
current cell on), and the invariants a cell keeps.
-/

open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty

namespace Track4.Fn.Refine1.Triv

variable {n : Nat}

/-! ## The two-pointer loop -/

theorem scl_stop (gRow : VSet n) (F : Nat) (lab : Array Nat) {c1 c2 : Int} (h : c2 < c1) :
    splitCellLoop gRow F lab c1 c2 = (lab, c1, c2) := by
  cases F <;> simp [splitCellLoop, show ¬ c1 ≤ c2 by omega]

theorem scl_step (gRow : VSet n) (F : Nat) (lab : Array Nat) {c1 c2 : Int} (h : c1 ≤ c2) :
    splitCellLoop gRow (F + 1) lab c1 c2 =
      if gRow.mem lab[c1.toNat]! then splitCellLoop gRow F lab (c1 + 1) c2
      else splitCellLoop gRow F ((lab.set! c1.toNat lab[c2.toNat]!).set! c2.toNat lab[c1.toNat]!)
        c1 (c2 - 1) := by
  rw [splitCellLoop, ite_eq_left h]

theorem scl_c2_le (gRow : VSet n) :
    ∀ (F : Nat) (lab : Array Nat) (c1 c2 : Int), (splitCellLoop gRow F lab c1 c2).2.2 ≤ c2
  | 0, _, _, _ => by simp [splitCellLoop]
  | F + 1, lab, c1, c2 => by
    rw [splitCellLoop]
    split
    · split
      · exact scl_c2_le gRow F lab _ _
      · have := scl_c2_le gRow F ((lab.set! c1.toNat lab[c2.toNat]!).set! c2.toNat lab[c1.toNat]!)
          c1 (c2 - 1)
        omega
    · exact Int.le_refl _

/-- The two-pointer loop at its head (`L408e80`) with `c1 ≤ c2`: `lab` so far, and the rest of
the loop gives the loop's result from the cell `[cell, en]`. -/
structure SwI (gRow : VSet n) (lab0 : Array Nat) (cell en : Nat) (lab : Array Nat) (c1 c2 : Nat) :
    Prop where
  size : lab.size = n
  small : ∀ j < n, lab[j]! < n
  lo : cell ≤ c1
  c12 : c1 ≤ c2
  hi : c2 ≤ en
  enn : en < n
  fuel : ∃ F, c2 + 1 - c1 < F ∧
    splitCellLoop gRow (en - cell + 2) lab0 cell en = splitCellLoop gRow F lab c1 c2

/-- The loop's end: `c1 = c2 + 1`. -/
structure SwO (gRow : VSet n) (lab0 : Array Nat) (cell en : Nat) (lab : Array Nat) (c1 : Nat)
    (c2 : Int) : Prop where
  size : lab.size = n
  small : ∀ j < n, lab[j]! < n
  lo : cell ≤ c1
  le : (c1 : Int) = c2 + 1
  hi : c1 ≤ en + 1
  enn : en < n
  eq : splitCellLoop gRow (en - cell + 2) lab0 cell en = (lab, (c1 : Int), c2)

theorem swI_start (gRow : VSet n) {lab : Array Nat} {cell en : Nat} (hs : lab.size = n)
    (hsm : ∀ j < n, lab[j]! < n) (hce : cell ≤ en) (hen : en < n) :
    SwI gRow lab cell en lab cell en :=
  ⟨hs, hsm, Nat.le_refl _, hce, Nat.le_refl _, hen, ⟨en - cell + 2, by omega, rfl⟩⟩

/-- `lab[c1]` adjacent: `c1 + 1`. -/
theorem swI_mem {gRow : VSet n} {lab0 lab : Array Nat} {cell en c1 c2 : Nat}
    (h : SwI gRow lab0 cell en lab c1 c2) (hm : gRow.mem lab[c1]! = true) :
    (c1 + 1 ≤ c2 → SwI gRow lab0 cell en lab (c1 + 1) c2) ∧
      (c2 < c1 + 1 → SwO gRow lab0 cell en lab (c1 + 1) (c2 : Int)) := by
  obtain ⟨F, hF, hR⟩ := h.fuel
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [scl_step gRow F lab (show ((c1 : Nat) : Int) ≤ (c2 : Int) by exact_mod_cast h.c12)] at hR
  simp only [Int.toNat_natCast, hm, ↓reduceIte] at hR
  have e : (c1 : Int) + 1 = ((c1 + 1 : Nat) : Int) := by push_cast; rfl
  rw [e] at hR
  refine ⟨fun h2 => ⟨h.size, h.small, by have := h.lo; omega, h2, h.hi, h.enn, F, by omega, hR⟩,
    fun h2 => ⟨h.size, h.small, by have := h.lo; omega, by push_cast; have := h.c12; omega,
      by have := h.hi; have := h.c12; omega, h.enn, ?_⟩⟩
  rw [hR, scl_stop _ _ _ (by push_cast; omega)]

/-- The swap of `lab[c1]` and `lab[c2]`. -/
abbrev swapLab (lab : Array Nat) (c1 c2 : Nat) : Array Nat :=
  (lab.set! c1 lab[c2]!).set! c2 lab[c1]!

/-- `lab[c1]` not adjacent: swap with `lab[c2]`, `c2 - 1`. -/
theorem swI_non {gRow : VSet n} {lab0 lab : Array Nat} {cell en c1 c2 : Nat}
    (h : SwI gRow lab0 cell en lab c1 c2) (hm : gRow.mem lab[c1]! = false) :
    (c1 + 1 ≤ c2 → SwI gRow lab0 cell en (swapLab lab c1 c2) c1 (c2 - 1)) ∧
      (c2 = c1 → SwO gRow lab0 cell en (swapLab lab c1 c2) c1 ((c2 : Int) - 1)) := by
  obtain ⟨F, hF, hR⟩ := h.fuel
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [scl_step gRow F lab (show ((c1 : Nat) : Int) ≤ (c2 : Int) by exact_mod_cast h.c12)] at hR
  simp only [Int.toNat_natCast, hm, Bool.false_eq_true, ↓reduceIte] at hR
  have hc2 := h.hi; have hen := h.enn; have hc12 := h.c12
  have hsz : (swapLab lab c1 c2).size = n := by simp [swapLab, h.size]
  have hsm : ∀ j < n, (swapLab lab c1 c2)[j]! < n := by
    intro j hj
    simp only [swapLab]
    by_cases hj2 : j = c2
    · subst hj2; rw [Array.getElem!_set!_self _ _ _ (by simp [h.size]; omega)]
      exact h.small _ (by omega)
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj2)]
      by_cases hj1 : j = c1
      · subst hj1; rw [Array.getElem!_set!_self _ _ _ (by rw [h.size]; omega)]
        exact h.small _ (by omega)
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj1)]; exact h.small j hj
  refine ⟨fun h2 => ⟨hsz, hsm, h.lo, by omega, by omega, h.enn, F, by omega, ?_⟩,
    fun h2 => ⟨hsz, hsm, h.lo, by omega, by omega, h.enn, ?_⟩⟩
  · rw [hR]; congr 1; push_cast [show 1 ≤ c2 by omega]; rfl
  · rw [hR, scl_stop _ _ _ (by omega)]

/-! ## The cell walk -/

theorem goT_succ (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) (hc : c < n) :
    refineTrivialFast.go level gRow ptn0 (F + 1) c st =
      refineTrivialFast.go level gRow ptn0 F (cellEnd ptn0 level c + 1)
        (trivialCell level gRow c (cellEnd ptn0 level c) st) := by
  rw [refineTrivialFast.go, ite_eq_left hc]

theorem goT_ge (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) (hc : ¬ c < n) :
    refineTrivialFast.go level gRow ptn0 F c st = st := by
  cases F <;> simp [refineTrivialFast.go, hc]

theorem trivialCell_self (level : Nat) (gRow : VSet n) (c : Nat) (st : RefineSt n) :
    trivialCell level gRow c c st = st := by
  simp [trivialCell]

theorem trivialCell_ne (level : Nat) (gRow : VSet n) {c e : Nat} (st : RefineSt n)
    (h : c ≠ e) :
    trivialCell level gRow c e st =
      trivialSplit level c e (splitCellLoop gRow (e - c + 2) st.lab c e).2.1
        (splitCellLoop gRow (e - c + 2) st.lab c e).2.2
        { st with lab := (splitCellLoop gRow (e - c + 2) st.lab c e).1 } := by
  simp [trivialCell, h]

theorem mash_lt (l i : Nat) : mash l i < 32768 := by
  unfold mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The pass's state when the next cell starts at `c`: finishing the pass from `c` gives `R`,
and the live `ptn` agrees with the snapshot `st0.ptn` from `c` on. -/
structure CI (level : Nat) (gRow : VSet n) (st0 R stc : RefineSt n) (c : Nat) : Prop where
  fuel : ∃ F, n - c ≤ F ∧ R = refineTrivialFast.go level gRow st0.ptn F c stc
  agree : ∀ j, c ≤ j → j < n → stc.ptn[j]! = st0.ptn[j]!
  ok : StOk n level stc
  small : ∀ i < n, stc.ptn[i]! < 2147483648
  nc : stc.numcells ≤ st0.numcells + c
  hint : stc.hint < n
  maxpos : stc.maxpos < n
  code : stc.longcode < 2 ^ 31

/-- What `trivialSplit` changes. -/
theorem trivialSplit_fields (level cell1 cell2 : Nat) (c1 c2 : Int) (st : RefineSt n) :
    trivialSplit level cell1 cell2 c1 c2 st = st ∨
      ((cell1 : Int) ≤ c2 ∧ c1 ≤ cell2 ∧
        (trivialSplit level cell1 cell2 c1 c2 st).maxpos = st.maxpos ∧
        (trivialSplit level cell1 cell2 c1 c2 st).numcells = st.numcells + 1 ∧
        (trivialSplit level cell1 cell2 c1 c2 st).ptn = st.ptn.set! c2.toNat level ∧
        ((trivialSplit level cell1 cell2 c1 c2 st).hint = st.hint ∨
          (trivialSplit level cell1 cell2 c1 c2 st).hint = c1.toNat ∨
          (trivialSplit level cell1 cell2 c1 c2 st).hint = cell1) ∧
        (trivialSplit level cell1 cell2 c1 c2 st).longcode < 32768) := by
  have hm := mash_lt st.longcode c2.toNat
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

/-- The facts of a cell `[c, en]` from the snapshot, for the live `ptn`. -/
theorem ci_cell {level : Nat} {gRow : VSet n} {st0 R stc : RefineSt n} {c : Nat}
    (h : CI level gRow st0 R stc c) (hc : c < n) (h0 : StOk n level st0) :
    c ≤ cellEnd st0.ptn level c ∧ cellEnd st0.ptn level c < n ∧
      stc.ptn[cellEnd st0.ptn level c]! ≤ level ∧
      ∀ i, c ≤ i → i < cellEnd st0.ptn level c → level < stc.ptn[i]! := by
  have hsz := h0.ptnSize
  have hend : st0.ptn[n - 1]! ≤ level := by have := h0.ptnEnd; rwa [hsz] at this
  obtain ⟨h1, h2, h3, h4⟩ := NautyVerified.Spec.cellEnd_spec hsz hc hend
  refine ⟨h1, h2, by rw [h.agree _ h1 h2]; exact h3, fun i hi1 hi2 => ?_⟩
  rw [h.agree i hi1 (by omega)]; exact h4 i hi1 hi2

/-- The invariant after the cell `[c, en]`. -/
theorem ci_next {level : Nat} {gRow : VSet n} {st0 R stc : RefineSt n} {c : Nat}
    (h : CI level gRow st0 R stc c) (hc : c < n) (h0 : StOk n level st0)
    (hlev : level < 2147483648) :
    CI level gRow st0 R (trivialCell level gRow c (cellEnd st0.ptn level c) stc)
      (cellEnd st0.ptn level c + 1) := by
  obtain ⟨hce, hen, -, -⟩ := ci_cell h hc h0
  generalize hE : cellEnd st0.ptn level c = en at hce hen
  obtain ⟨F, hF, hR⟩ := h.fuel
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [goT_succ _ _ _ _ _ _ hc, hE] at hR
  have hok := h.ok
  have hpsz := hok.ptnSize
  have hF' : (∀ j, en < j → (trivialCell level gRow c en stc).ptn[j]! = stc.ptn[j]!) ∧
      (∀ i < n, (trivialCell level gRow c en stc).ptn[i]! < 2147483648) ∧
      (trivialCell level gRow c en stc).numcells ≤ stc.numcells + 1 ∧
      (trivialCell level gRow c en stc).hint < n ∧
      (trivialCell level gRow c en stc).maxpos = stc.maxpos ∧
      (trivialCell level gRow c en stc).longcode < 2 ^ 31 := by
    by_cases hce' : c = en
    · subst hce'; rw [trivialCell_self]
      exact ⟨fun _ _ => rfl, h.small, Nat.le_succ _, h.hint, rfl, h.code⟩
    rw [trivialCell_ne _ _ _ hce']
    have hle := scl_c2_le gRow (en - c + 2) stc.lab c en
    generalize splitCellLoop gRow (en - c + 2) stc.lab c en = q at hle
    obtain ⟨lab', c1, c2⟩ := q
    dsimp only at hle ⊢
    rcases trivialSplit_fields level c en c1 c2 { stc with lab := lab' } with
      heq | ⟨hA, hB, hmax, hnum, hptn, hhint, hcd⟩
    · rw [heq]
      exact ⟨fun _ _ => rfl, h.small, Nat.le_succ _, h.hint, rfl, h.code⟩
    · refine ⟨fun j hj => ?_, fun i hi => ?_, by rw [hnum]; exact Nat.le_refl _, ?_, hmax,
        Nat.lt_of_lt_of_le hcd (by decide)⟩
      · rw [hptn, Array.getElem!_set!_ne _ _ _ _ (by omega)]
      · rw [hptn]
        by_cases hi' : i = c2.toNat
        · subst hi'; rw [Array.getElem!_set!_self _ _ _ (by simp; omega)]; exact hlev
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi')]; exact h.small i hi
      · rcases hhint with e | e | e <;> rw [e]
        · exact h.hint
        · omega
        · omega
  obtain ⟨hagr, hsm, hnum, hhint, hmax, hcd⟩ := hF'
  exact ⟨⟨F, by omega, hR⟩, fun j h1 h2 => by rw [hagr j (by omega)]; exact h.agree j (by omega) h2,
    Hex.GraphIso.Nauty.trivialCell_stOk hok hen, hsm, by have := h.nc; omega, hhint,
    by rw [hmax]; exact h.maxpos, hcd⟩

end Track4.Fn.Refine1.Triv
