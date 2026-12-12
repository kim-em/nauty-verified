import Track4.Fn.Refine1.Common

/-!
# One `refineStep` keeps `StInv`

`stepInv : StepInvSpec`. `StOk` is HexGraphIso's `refineStep_stOk`. The rest is the weak
invariant `W` (ptn entries below `2^31`, `hint` and `maxpos` positions, `longcode < 2^31`),
kept by every pass function, and the count bound: one pass adds at most `n` cells, at most
`cell2 + 1 - cell1` per cell, and the cells of `cells ptn level n` tile `[0, n)`.
-/

namespace Track4.Fn.Refine1.Inv

open Hex.GraphIso.Nauty

theorem mash_lt (l i : Nat) : mash l i < 32768 := by
  unfold mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem mash_lt31 (l i : Nat) : mash l i < 2 ^ 31 :=
  Nat.lt_of_lt_of_le (mash_lt l i) (by decide)

/-- The parts of `StInv` other than `StOk` and the cell count. -/
structure W (n : Nat) (st : RefineSt n) : Prop where
  ptn : ∀ i < n, st.ptn[i]! < 2147483648
  hint : st.hint < n
  maxpos : st.maxpos < n
  code : st.longcode < 2 ^ 31

theorem getElem!_set!_cases (a : Array Nat) (j x i : Nat) :
    (a.set! j x)[i]! = x ∨ (a.set! j x)[i]! = a[i]! := by
  by_cases hij : j = i
  · subst hij
    by_cases hj : j < a.size
    · left
      rw [getElem!_pos (a.set! j x) j (by rw [Array.size_set!]; exact hj)]
      simp [Array.set!, Array.setIfInBounds, hj]
    · right
      simp [Array.set!, Array.setIfInBounds, hj]
  · right; exact Array.getElem!_set!_ne _ _ _ _ hij

theorem ptn_set! {n level : Nat} (hL : level < 2147483648) {a : Array Nat}
    (h : ∀ i < n, a[i]! < 2147483648) (j : Nat) : ∀ i < n, (a.set! j level)[i]! < 2147483648 := by
  intro i hi
  rcases getElem!_set!_cases a j level i with e | e <;> rw [e]
  · exact hL
  · exact h i hi

set_option hygiene false in
/-- Close a `W ∧ numcells` goal for a record update of `st` under `h : W n st`. -/
macro "wclose" : tactic => `(tactic| (
    try dsimp only
    have := h.hint
    have := h.maxpos
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    first
      | exact ptn_set! hL h.ptn _ | exact h.ptn | exact mash_lt31 _ _ | exact h.code
      | exact h.hint | exact h.maxpos | omega | (simp only [beq_iff_eq] at *; omega)))

section
variable {n level : Nat} (hL : level < 2147483648)
include hL

theorem trivialSplit_W {cell1 cell2 : Nat} {c1 c2 : Int} {st : RefineSt n}
    (h12 : cell1 ≤ cell2) (h2 : cell2 < n) (h : W n st) :
    W n (trivialSplit level cell1 cell2 c1 c2 st) ∧
      (trivialSplit level cell1 cell2 c1 c2 st).numcells ≤ st.numcells + (cell2 + 1 - cell1) := by
  unfold trivialSplit
  repeat' split
  all_goals wclose

theorem trivialCell_W {gRow : VSet n} {cell1 cell2 : Nat} {st : RefineSt n}
    (h12 : cell1 ≤ cell2) (h2 : cell2 < n) (h : W n st) :
    W n (trivialCell level gRow cell1 cell2 st) ∧
      (trivialCell level gRow cell1 cell2 st).numcells ≤ st.numcells + (cell2 + 1 - cell1) := by
  unfold trivialCell
  split
  · exact ⟨h, by omega⟩
  · exact trivialSplit_W hL h12 h2 ⟨h.ptn, h.hint, h.maxpos, h.code⟩

theorem windowStep_W {cell1 cell2 v c1 c2 : Nat} {maxcell : Int} {st : RefineSt n}
    (hc : c1 < c2) (h2 : c2 ≤ cell2 + 1) (hn : cell2 < n) (h : W n st) :
    W n (windowStep level cell1 cell2 v c1 c2 maxcell st) ∧
      (windowStep level cell1 cell2 v c1 c2 maxcell st).numcells ≤ st.numcells + 1 := by
  unfold windowStep
  by_cases h1 : Int.ofNat (c2 - c1) > maxcell <;> by_cases h2' : (c1 != cell1) = true <;>
    by_cases h3 : (c2 - c1 == 1) = true <;> by_cases h4 : c2 ≤ cell2 <;>
    simp only [h1, h2', h3, h4, ↓reduceIte, Bool.false_eq_true] <;> wclose

/-- The scan's pointer stays inside the cell: `c1` plus the multiplicities still to come is at
most `cell2 + 1`. Each step adds at most one cell and its multiplicity is positive. -/
theorem windowScan_W {cell1 cell2 : Nat} (counts : List Nat) (hn : cell2 < n) :
    ∀ (vs : List Nat) (c1 : Nat) (maxcell : Int) (st : RefineSt n),
      c1 + (vs.map (multOf counts)).sum ≤ cell2 + 1 → W n st →
      W n (windowScan level cell1 cell2 counts vs c1 maxcell st) ∧
        (windowScan level cell1 cell2 counts vs c1 maxcell st).numcells ≤
          st.numcells + (vs.map (multOf counts)).sum
  | [], _, _, st, _, h => by rw [windowScan]; exact ⟨h, by simp⟩
  | v :: vs, c1, maxcell, st, hb, h => by
    simp only [List.map_cons, List.sum_cons] at hb ⊢
    rw [windowScan]
    split
    · rename_i hm
      have hs := windowStep_W (cell1 := cell1) (c2 := c1 + multOf counts v) (v := v) (maxcell := maxcell) hL
        (Nat.lt_add_of_pos_right hm) (by omega) hn h
      have := windowScan_W (cell1 := cell1) (cell2 := cell2) counts hn vs (c1 + multOf counts v)
        (if Int.ofNat (multOf counts v) > maxcell then Int.ofNat (multOf counts v) else maxcell)
        _ (by omega) hs.1
      exact ⟨this.1, by omega⟩
    · have := windowScan_W (cell1 := cell1) (cell2 := cell2) counts hn vs c1 maxcell st (by omega) h
      exact ⟨this.1, by omega⟩

end

/-- Over distinct values, the multiplicities sum to at most the length. -/
theorem sum_multOf_le (l : List Nat) :
    ∀ (vs : List Nat), vs.Nodup → (vs.map (multOf l)).sum ≤ l.length := by
  induction l with
  | nil =>
    intro vs _
    have : ∀ vs : List Nat, (vs.map (multOf [])).sum = 0 := by
      intro vs
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
    simp [this]
  | cons x l ih =>
    intro vs hvs
    have e : (vs.map (multOf (x :: l))).sum =
        (vs.map (multOf l)).sum + vs.count x := by
      clear ih
      induction vs with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.sum_cons, multOf, List.countP_cons, List.count_cons] at ihv ⊢
        rw [ihv (List.nodup_cons.1 hvs).2]
        by_cases hxv : x = v
        · subst hxv; simp; omega
        · have : (v == x) = false := by simp; exact Ne.symm hxv
          have : (x == v) = false := by simp; exact hxv
          simp_all; omega
    rw [e]
    have := ih vs hvs
    have := (List.nodup_iff_count.1 hvs) x
    simp only [List.length_cons]; omega

theorem countValues_nodup (counts : List Nat) : (countValues counts).Nodup := by
  unfold countValues
  exact List.Pairwise.map _ (fun a b h e => h (by omega)) List.nodup_range

theorem nontrivialFix_W {n : Nat} {cell1 : Nat} {st : RefineSt n} (h : W n st) :
    W n (nontrivialFix cell1 st) ∧ (nontrivialFix cell1 st).numcells = st.numcells := by
  unfold nontrivialFix
  split
  · exact ⟨⟨h.ptn, h.hint, h.maxpos, h.code⟩, rfl⟩
  · exact ⟨h, rfl⟩

theorem nontrivialCell_W {n level : Nat} (hL : level < 2147483648) {ctx : Hex.GraphIso.Nauty.Ctx n} {ws : VSet n}
    {cell1 cell2 : Nat} {st : RefineSt n}
    (h12 : cell1 ≤ cell2) (h2 : cell2 < n) (h : W n st) :
    W n (nontrivialCell ctx level ws cell1 cell2 st) ∧
      (nontrivialCell ctx level ws cell1 cell2 st).numcells ≤
        st.numcells + (cell2 + 1 - cell1) := by
  unfold nontrivialCell
  split
  · exact ⟨h, by omega⟩
  split
  · exact ⟨⟨h.ptn, h.hint, h.maxpos, mash_lt31 _ _⟩, by simp only; omega⟩
  · have hlen : (countsOf ctx st.lab ws cell1 cell2).length = cell2 + 1 - cell1 := by
      simp [countsOf]
    have hs := sum_multOf_le (countsOf ctx st.lab ws cell1 cell2) _
      (countValues_nodup (countsOf ctx st.lab ws cell1 cell2))
    have hw := windowScan_W hL (cell1 := cell1) (countsOf ctx st.lab ws cell1 cell2) h2
      (countValues (countsOf ctx st.lab ws cell1 cell2)) cell1 (-1) st (by omega) h
    have hf := nontrivialFix_W (cell1 := cell1)
      (st := { windowScan level cell1 cell2 (countsOf ctx st.lab ws cell1 cell2)
          (countValues (countsOf ctx st.lab ws cell1 cell2)) cell1 (-1) st with
        lab := writeSegment
            (windowScan level cell1 cell2
              (countsOf ctx st.lab ws cell1 cell2)
              (countValues (countsOf ctx st.lab ws cell1 cell2))
              cell1 (-1) st).lab cell1
            (segmentOf
              (windowScan level cell1 cell2
                (countsOf ctx st.lab ws cell1 cell2)
                (countValues (countsOf ctx st.lab ws cell1 cell2))
                cell1 (-1) st).lab cell1
              (countsOf ctx st.lab ws cell1 cell2)
              (countValues (countsOf ctx st.lab ws cell1 cell2))) })
      ⟨hw.1.ptn, hw.1.hint, hw.1.maxpos, hw.1.code⟩
    exact ⟨hf.1, by rw [hf.2]; simp only; omega⟩

/-- A pass over `cells.go` adds at most `n - c1` cells. -/
theorem pass_W {n level : Nat} {ptn : Array Nat} (hsz : ptn.size = n)
    (hend : ptn[ptn.size - 1]! ≤ level)
    (f : Nat → Nat → RefineSt n → RefineSt n)
    (hf : ∀ c1 c2 st, c1 ≤ c2 → c2 < n → W n st →
      W n (f c1 c2 st) ∧ (f c1 c2 st).numcells ≤ st.numcells + (c2 + 1 - c1)) :
    ∀ (fuel c1 : Nat) (st : RefineSt n), c1 ≤ n → W n st →
      W n ((cells.go ptn level n fuel c1).foldl (fun st p => f p.1 p.2 st) st) ∧
        ((cells.go ptn level n fuel c1).foldl (fun st p => f p.1 p.2 st) st).numcells ≤
          st.numcells + (n - c1)
  | 0, _, st, _, h => by rw [cells.go]; exact ⟨h, by simp⟩
  | fuel + 1, c1, st, hc, h => by
    rw [cells.go]
    split
    · rename_i hlt
      have hge : c1 ≤ cellEnd ptn level c1 := cellEnd_ge
      have hlt2 : cellEnd ptn level c1 < n := hsz ▸ cellEnd_lt (by omega) hend
      have h1 := hf c1 (cellEnd ptn level c1) st hge hlt2 h
      have h2 := pass_W hsz hend f hf fuel (cellEnd ptn level c1 + 1) _ (by omega) h1.1
      simp only [List.foldl_cons]
      exact ⟨h2.1, by omega⟩
    · exact ⟨h, by simp⟩

theorem refineTrivial_go_foldl {n level : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (gRow : VSet n) :
    ∀ (cs : List (Nat × Nat)) (st : RefineSt n),
      refineTrivial.go level gRow cs st = cs.foldl (fun st p => trivialCell level gRow p.1 p.2 st) st
  | [], _ => rfl
  | (a, b) :: cs, st => by rw [refineTrivial.go, List.foldl_cons]; exact refineTrivial_go_foldl ctx gRow cs _

theorem refineNontrivial_go_foldl {n level : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (ws : VSet n) :
    ∀ (cs : List (Nat × Nat)) (st : RefineSt n),
      refineNontrivial.go ctx level ws cs st =
        cs.foldl (fun st p => nontrivialCell ctx level ws p.1 p.2 st) st
  | [], _ => rfl
  | (a, b) :: cs, st => by
    rw [refineNontrivial.go, List.foldl_cons]; exact refineNontrivial_go_foldl ctx ws cs _

theorem stepInv : StepInvSpec := by
  intro n level ctx st split1 hL hi hnc hs
  have hok := Hex.GraphIso.Nauty.refineStep_stOk (ctx := ctx) (split1 := split1) hi.ok
  have hsz : st.ptn.size = n := hi.ok.ptnSize
  have hend : st.ptn[st.ptn.size - 1]! ≤ level := hi.ok.ptnEnd
  have hW : ∀ (x : RefineSt n), x.ptn = st.ptn → x.hint = st.hint → x.maxpos = st.maxpos →
      x.longcode < 2 ^ 31 → W n x := fun x e1 e2 e3 e4 =>
    ⟨e1 ▸ hi.ptnSmall, e2 ▸ hi.hint, e3 ▸ hi.maxpos, e4⟩
  suffices H : W n (refineStep ctx level split1 st) ∧
      (refineStep ctx level split1 st).numcells ≤ st.numcells + n from
    ⟨hok, H.1.ptn, by omega, H.1.hint, H.1.maxpos, H.1.code⟩
  unfold refineStep
  simp only
  split
  · unfold refineTrivial
    rw [refineTrivial_go_foldl ctx, cells]
    exact pass_W hsz hend (fun c1 c2 x => trivialCell level (ctx.g[st.lab[split1]!]!) c1 c2 x)
      (fun c1 c2 x h12 h2 h => trivialCell_W hL h12 h2 h) n 0 _ (Nat.zero_le _)
      (hW _ rfl rfl rfl (mash_lt31 _ _))
  · unfold refineNontrivial
    simp only
    rw [refineNontrivial_go_foldl ctx, cells]
    exact pass_W hsz hend _
      (fun c1 c2 x h12 h2 h => nontrivialCell_W hL (ctx := ctx)
        (ws := worksetOf n st.lab split1 (cellEnd st.ptn level split1)) h12 h2 h) n 0 _
      (Nat.zero_le _) (hW _ rfl rfl rfl (mash_lt31 _ _))

end Track4.Fn.Refine1.Inv
