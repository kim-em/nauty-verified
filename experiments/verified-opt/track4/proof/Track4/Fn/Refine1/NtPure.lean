import Track4.Fn.Refine1.PlacePure
import Track4.Fn.Refine1.Inv
import Track4.Fn.Refine1.HeadBase
import NautyVerified.Spec.Fmptn

/-!
# The nontrivial pass's cell walk, purely

`NI`: the pass's state when the next cell starts at `c` (Clight `PassInvN`, its pure part):
finishing the pass from `c` (`refineNontrivialFast.go` over the snapshot `st0.ptn`) gives `R`,
and the live `ptn` agrees with the snapshot from `c` on. `ni_next`: one cell keeps it.
-/

namespace Track4.Fn.Refine1.Nt

open Hex.GraphIso.Nauty
open Track4.Fn.Refine1

variable {n : Nat}

theorem goN_succ (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) (hc : c < n) :
    refineNontrivialFast.go ctx level ws ptn0 (F + 1) c st =
      refineNontrivialFast.go ctx level ws ptn0 F (cellEnd ptn0 level c + 1)
        (nontrivialCell ctx level ws c (cellEnd ptn0 level c) st) := by
  rw [refineNontrivialFast.go, ite_eq_left hc]

theorem goN_ge (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) (hc : ¬ c < n) :
    refineNontrivialFast.go ctx level ws ptn0 F c st = st := by
  cases F <;> simp [refineNontrivialFast.go, hc]

theorem nontrivialCell_self (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) (c : Nat)
    (st : RefineSt n) : nontrivialCell ctx level ws c c st = st := by
  simp [nontrivialCell]

theorem windowScan_ptn_out (level cell1 cell2 : Nat) (counts : List Nat) {j : Nat}
    (hj : cell2 < j) :
    ∀ (vs : List Nat) (c1 : Nat) (mc : Int) (s : RefineSt n),
      (windowScan level cell1 cell2 counts vs c1 mc s).ptn[j]! = s.ptn[j]!
  | [], _, _, _ => rfl
  | v :: vs, c1, mc, s => by
    rw [windowScan]
    split
    · rw [windowScan_ptn_out level cell1 cell2 counts hj vs]
      obtain ⟨-, -, -, -, -, -, e7⟩ :=
        Place.windowStep_eq (level := level) (cell1 := cell1) (cell2 := cell2) v c1
          (multOf counts v) mc s
      rw [e7]; split
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
      · rfl
    · exact windowScan_ptn_out level cell1 cell2 counts hj vs c1 mc s

theorem nontrivialCell_ptn_out (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) {c e j : Nat}
    (st : RefineSt n) (hce : c < e) (hj : e < j) :
    (nontrivialCell ctx level ws c e st).ptn[j]! = st.ptn[j]! := by
  by_cases hE : Place.cmin (countsOf ctx st.lab ws c e) = Place.cmax (countsOf ctx st.lab ws c e)
  · rw [Place.nontrivialCell_eqc ctx level ws st hce hE]
  · rw [Place.nontrivialCell_nec ctx level ws st hce hE]
    have : ∀ s : RefineSt n, (nontrivialFix c s).ptn = s.ptn := fun s => by
      simp only [nontrivialFix]; split <;> rfl
    rw [this]
    exact windowScan_ptn_out level c e _ hj _ _ _ _

/-- The pass's state when the next cell starts at `c`. -/
structure NI (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) (st0 R stc : RefineSt n) (c : Nat) :
    Prop where
  fuel : ∃ F, n - c ≤ F ∧ R = refineNontrivialFast.go ctx level ws st0.ptn F c stc
  agree : ∀ j, c ≤ j → j < n → stc.ptn[j]! = st0.ptn[j]!
  ok : StOk n level stc
  small : ∀ i < n, stc.ptn[i]! < 2147483648
  nc : stc.numcells ≤ st0.numcells + c
  hint : stc.hint < n
  maxpos : stc.maxpos < n
  code : stc.longcode < 2 ^ 31

/-- The facts of a cell `[c, en]` from the snapshot, for the live `ptn`. -/
theorem ni_cell {ctx : Hex.GraphIso.Nauty.Ctx n} {level : Nat} {ws : VSet n} {st0 R stc : RefineSt n} {c : Nat}
    (h : NI ctx level ws st0 R stc c) (hc : c < n) (h0 : StOk n level st0) :
    c ≤ cellEnd st0.ptn level c ∧ cellEnd st0.ptn level c < n ∧
      stc.ptn[cellEnd st0.ptn level c]! ≤ level ∧
      ∀ i, c ≤ i → i < cellEnd st0.ptn level c → level < stc.ptn[i]! := by
  have hsz := h0.ptnSize
  have hend : st0.ptn[n - 1]! ≤ level := by have := h0.ptnEnd; rwa [hsz] at this
  obtain ⟨h1, h2, h3, h4⟩ := NautyVerified.Spec.cellEnd_spec hsz hc hend
  refine ⟨h1, h2, by rw [h.agree _ h1 h2]; exact h3, fun i hi1 hi2 => ?_⟩
  rw [h.agree i hi1 (by omega)]; exact h4 i hi1 hi2

/-- The live `cellEnd` from `c` is the snapshot's. -/
theorem ni_cellEnd {ctx : Hex.GraphIso.Nauty.Ctx n} {level : Nat} {ws : VSet n} {st0 R stc : RefineSt n} {c : Nat}
    (h : NI ctx level ws st0 R stc c) (hc : c < n) (h0 : StOk n level st0) :
    cellEnd stc.ptn level c = cellEnd st0.ptn level c := by
  obtain ⟨h1, h2, h3, h4⟩ := ni_cell h hc h0
  have hsz : stc.ptn.size = n := h.ok.ptnSize
  exact cellEnd_eq h1 (by omega) h3 h4

/-- `StInv` at a cell start. -/
theorem ni_inv {ctx : Hex.GraphIso.Nauty.Ctx n} {level : Nat} {ws : VSet n} {st0 R stc : RefineSt n} {c : Nat}
    (h : NI ctx level ws st0 R stc c) (hc : c < n) (hn0 : st0.numcells < n) :
    StInv n level stc :=
  ⟨h.ok, h.small, by have := h.nc; omega, h.hint, h.maxpos, h.code⟩

/-- The invariant after the cell `[c, cellEnd c]`. -/
theorem ni_next {ctx : Hex.GraphIso.Nauty.Ctx n} {level : Nat} {ws : VSet n} {st0 R stc : RefineSt n} {c : Nat}
    (h : NI ctx level ws st0 R stc c) (hc : c < n) (h0 : StOk n level st0)
    (hlev : level < 2147483648) :
    NI ctx level ws st0 R (nontrivialCell ctx level ws c (cellEnd st0.ptn level c) stc)
      (cellEnd st0.ptn level c + 1) := by
  obtain ⟨hce, hen, -, -⟩ := ni_cell h hc h0
  generalize hE : cellEnd st0.ptn level c = en at hce hen
  obtain ⟨F, hF, hR⟩ := h.fuel
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [goN_succ _ _ _ _ _ _ _ hc, hE] at hR
  have hW := Inv.nontrivialCell_W hlev (ctx := ctx) (ws := ws) (st := stc) hce hen
    ⟨h.small, h.hint, h.maxpos, h.code⟩
  have hagr : ∀ j, en < j → (nontrivialCell ctx level ws c en stc).ptn[j]! = stc.ptn[j]! := by
    intro j hj
    rcases Nat.lt_or_ge c en with hlt | hge
    · exact nontrivialCell_ptn_out ctx level ws stc hlt hj
    · have : c = en := by omega
      subst this; rw [nontrivialCell_self]
  exact ⟨⟨F, by omega, hR⟩, fun j h1 h2 => by rw [hagr j (by omega)]; exact h.agree j (by omega) h2,
    nontrivialCell_stOk h.ok hen, hW.1.ptn, by have := hW.2; have := h.nc; omega, hW.1.hint,
    hW.1.maxpos, hW.1.code⟩

/-- The pass's start: `refineNontrivial` is the walk from cell 0. -/
theorem ni_start (ctx : Hex.GraphIso.Nauty.Ctx n) (level split1 split2 : Nat) (st : RefineSt n)
    (hinv : StInv n level st) :
    NI ctx level (worksetOf n st.lab split1 split2)
      { st with longcode := mash st.longcode (split2 - split1 + 1) }
      (refineNontrivial ctx level split1 split2 st)
      { st with longcode := mash st.longcode (split2 - split1 + 1) } 0 :=
  ⟨⟨n, by omega, by rw [refineNontrivial_eq_fast]; rfl⟩, fun _ _ _ => rfl,
    ⟨hinv.ok.labSize, hinv.ok.labOk, hinv.ok.ptnSize, hinv.ok.ptnEnd⟩,
    hinv.ptnSmall, by simp, hinv.hint, hinv.maxpos, Inv.mash_lt31 _ _⟩

/-- The pass's end. -/
theorem ni_end {ctx : Hex.GraphIso.Nauty.Ctx n} {level : Nat} {ws : VSet n} {st0 R stc : RefineSt n} {c : Nat}
    (h : NI ctx level ws st0 R stc c) (hc : ¬ c < n) : R = stc := by
  obtain ⟨F, -, hR⟩ := h.fuel
  rw [goN_ge _ _ _ _ _ _ _ hc] at hR
  exact hR

end Track4.Fn.Refine1.Nt
