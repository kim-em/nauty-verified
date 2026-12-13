import Track4.Fn.T3Refine.PureTrivA

/-!
# The trivial pass's list walk against HexGraphIso

`tr_list_sim`: with `count` holding a valid list, `trivCells` succeeds and leaves HexGraphIso's
state of the fused trivial pass `CellList.passGo trivialCell` and a valid list (`PassL.prune` for
a singleton, `PassL.keep` when a cell does not split, `PassL.split` at `c2 = c1 - 1` when it
does), and keeps the bounds the main loop needs (`ptn` entries below `2^31`, `hint < n`,
`maxpos` unchanged).
-/

namespace Track3.Refine.Pure

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

/-- The bounds the main loop carries. -/
structure Bnd {n : Nat} (level : Nat) (st : RefineSt n) : Prop where
  ok : Hex.GraphIso.Nauty.StOk n level st
  ptn : ∀ i < n, st.ptn[i]! < 2147483648
  hint : st.hint < n
  maxpos : st.maxpos < n

theorem splitCellLoop_ends {n : Nat} (gRow : VSet n) (A : Array Nat) {c e : Nat} (hce : c < e)
    (he : e < A.size) :
    let r := splitCellLoop gRow (e - c + 2) A (c : Int) (e : Int)
    r.2.1 = r.2.2 + 1 ∧ (c : Int) ≤ r.2.1 ∧ r.2.1 ≤ (e : Int) + 1 ∧ r.1.size = A.size := by
  have h := splitCellLoop_spec (gRow := gRow) (e + 1 - c) (e - c + 2) A (c : Int) (e : Int)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨h1, h2, h3, -⟩ := h
  have hle := List.countP_le_length (p := fun x => gRow.mem x) (l := segN A (c : Int).toNat (e + 1 - c))
  rw [segN_length] at hle
  intro r
  refine ⟨by rw [h1, h2]; omega, by rw [h1]; omega, by rw [h1]; omega, h3⟩

theorem tr_list_sim {n : Nat} {P : Par} {v level : Nat} {gRow : VSet n}
    (hadj : ∀ x < n, adj P v x = gRow.mem x) (hnP : P.n = n) (hlP : P.level = level)
    (hlv : level < 2147483648)
    {ptn0 : Array Nat} (hp0 : ptn0.size = n) (hend : ptn0[n - 1]! ≤ level) (hn : 0 < n) :
    ∀ (k c prev : Nat) (s : St) (st : RefineSt n) (F : Nat), c ≤ n → n - c ≤ k →
      n - c ≤ F → R P.m s st → (∀ j, c ≤ j → j < n → st.ptn[j]! = ptn0[j]!) → Bnd level st →
      CellList.PassL (Cells.cvOf s.count) st.ptn level n prev c →
      ∃ s', trivCells P v k c prev s = some s' ∧
        R P.m s' (CellList.passGo (trivialCell level gRow) ptn0 level n F c st) ∧
        CellList.ListOk (Cells.cvOf s'.count)
          (CellList.passGo (trivialCell level gRow) ptn0 level n F c st).ptn level n ∧
        Bnd level (CellList.passGo (trivialCell level gRow) ptn0 level n F c st) ∧
        (CellList.passGo (trivialCell level gRow) ptn0 level n F c st).maxpos = st.maxpos
  | 0, c, prev, s, st, F, hc, hk, hF, hr, hag, hb, hL => by
    have hcn : ¬ c < n := by omega
    refine ⟨s, by rw [trivCells, ite_eq_right (by omega)], ?_, ?_, ?_, ?_⟩ <;>
      rw [Cells.passGo_ge _ _ _ _ _ _ _ hcn]
    · exact hr
    · rw [show c = n by omega] at hL; exact hL.done hn
    · exact hb
  | k + 1, c, prev, s, st, F, hc, hk, hF, hr, hag, hb, hL => by
    have hok := hb.ok
    by_cases hcn : c < n
    · obtain ⟨hs, hr'⟩ := hL.next hcn
      generalize hnx : Cells.cvOf s.count c = nx at hs hr'
      have hcnx := hs.lt
      have hnxn := hr'.le
      have hnext : s.count c = (nx : Int) := by
        rw [← hnx]; simp only [Cells.cvOf] at hnx ⊢; omega
      have hpc := hL.prev_lt
      have hsk0 : CellList.Skip ptn0 level c nx :=
        hs.congr fun j h1 h2 => (hag j h1 (by omega)).symm
      obtain ⟨F', hF', hR⟩ := CellList.passGo_node (trivialCell level gRow)
        (CellList.trivialCell_id level gRow) st hp0 hend hcn hsk0 hnxn hF
      rw [hR]
      have hspec := NautyVerified.Spec.cellEnd_spec hp0 hcn hend
      have hptnS : ∀ j < n, s.ptn j = (st.ptn[j]! : Int) := fun j hj => hr.ptn j hj
      have hce : cellEnd s.ptn P.level (P.n - c) c = Hex.GraphIso.Nauty.cellEnd ptn0 level c := by
        rw [cellEnd_eq, hlP, Hex.GraphIso.Nauty.cellEnd, hp0, hnP]
        exact Cells.cellEnd_eq s.ptn ptn0 level c (fun j h1 h2 => by rw [hptnS j h2, hag j h1 h2])
          _ _ (Nat.le_refl _) (by omega)
      have hcnP : c < P.n := by omega
      rw [trivCells, ite_eq_left hcnP]
      dsimp only
      rw [hnext, ite_eq_right (by omega), hce]
      generalize hen : Hex.GraphIso.Nauty.cellEnd ptn0 level c = e at hspec hR hce ⊢
      obtain ⟨he1, he2, he3, he4⟩ := hspec
      have hendc : CellList.IsEnd st.ptn level c e :=
        ⟨he1, by rw [hag e he1 he2]; exact he3,
          fun i h1 h2 => by rw [hag i h1 (by omega)]; exact he4 i h1 h2,
          by rw [hok.ptnSize]; exact he2⟩
      have hent : e < nx := (CellList.Skip.after_end hendc hs).1
      have hnat : (nx : Int).toNat = nx := Int.toNat_natCast nx
      by_cases hce' : c = e
      · subst hce'
        rw [ite_eq_left rfl, CellList.trivialCell_id, hnat]
        have hsing : st.ptn[c]! ≤ level := hendc.stop
        by_cases hc0 : c = 0
        · subst hc0
          rw [ite_eq_left rfl]
          have hp0' : prev = 0 := by omega
          subst hp0'
          have hk' := hL.keep hcn
          rw [hnx] at hk'
          exact tr_list_sim hadj hnP hlP hlv hp0 hend hn k nx 0 s st F' hnxn (by omega) hF' hr
            (fun j h1 h2 => hag j (by omega) h2) hb hk'
        · rw [ite_eq_right hc0]
          have hpr := hL.prune hcn hc0 hsing
          rw [hnx] at hpr
          have hcv : Cells.cvOf (upd s.count prev (nx : Int)) =
              CellList.upd (Cells.cvOf s.count) prev nx := by
            rw [upd_eq, Cells.cvOf_upd, hnat]
          exact tr_list_sim hadj hnP hlP hlv hp0 hend hn k nx prev
            { s with count := upd s.count prev (nx : Int) } st F' hnxn (by omega) hF'
            ⟨hr.lab, hr.ptn, hr.active, hr.numcells, hr.hint, hr.maxpos, hr.longcode⟩
            (fun j h1 h2 => hag j (by omega) h2) hb (by simp only; rw [hcv]; exact hpr)
      · rw [ite_eq_right hce']
        have hlt : c < e := by omega
        have hls : st.lab.size = n := hok.labSize
        obtain ⟨lab', hsp, hlab'⟩ := split_sim hadj (e + 1 - c) (e - c + 2) s.lab st.lab c e
          (by omega) (by omega) (by omega) (by omega) (by omega) hls hok.labOk hr.lab
        rw [hsp]
        dsimp only
        obtain ⟨q1, q2, q3, q4⟩ := splitCellLoop_ends gRow st.lab hlt (by omega)
        have htc : trivialCell level gRow c e st =
            trivialSplit level c e (splitCellLoop gRow (e - c + 2) st.lab c e).2.1
              (splitCellLoop gRow (e - c + 2) st.lab c e).2.2
              { st with lab := (splitCellLoop gRow (e - c + 2) st.lab c e).1 } := by
          rw [trivialCell, ite_eq_right (by simp; omega)]; rfl
        have hokN := trivialCell_stOk (gRow := gRow) (cell1 := c) hok he2
        rw [htc] at hokN
        rw [htc]
        generalize splitCellLoop gRow (e - c + 2) st.lab c e = scl at q1 q2 q3 q4 hlab' hokN ⊢
        obtain ⟨A', c1, c2⟩ := scl
        dsimp only at q1 q2 q3 q4 hlab' hokN ⊢
        have hr1 : R P.m { s with lab := lab' } { st with lab := A' } :=
          ⟨hlab', hr.ptn, hr.active, hr.numcells, hr.hint, hr.maxpos, hr.longcode⟩
        by_cases hy : c2 ≥ (c : Int) ∧ c1 ≤ (e : Int)
        · obtain ⟨y1, y2, y3, y4, y5, y6⟩ := trivSplit_yes (st := { st with lab := A' }) hlP hr1
            hok.ptnSize (nx : Int) c1 c2 he2 q1 hy.1 hy.2
          rw [y1, hnat]
          have hc2e : c2.toNat < e := by omega
          have hc21 : c2.toNat + 1 = c1.toNat := by omega
          have hsplit := hL.split hcn hendc (c2 := c2.toNat) (by omega) hc2e
          rw [hnx, hc21] at hsplit
          have hcv : Cells.cvOf (trivSplit P c e (nx : Int) c1 c2 { s with lab := lab' }).1.count =
              CellList.upd (CellList.upd (Cells.cvOf s.count) c1.toNat nx) c c1.toNat := by
            rw [y2, upd_eq, Cells.cvOf_upd, Cells.cvOf_upd, hnat]
          have hptnN : (trivialSplit level c e c1 c2 { st with lab := A' }).ptn =
              st.ptn.set! c2.toNat level := y4
          obtain ⟨s', h1, h2, h3, h4, h5⟩ := tr_list_sim hadj hnP hlP hlv hp0 hend hn k nx c1.toNat _
            _ F' hnxn (by omega) hF' y3 (fun j h1 h2 => by
              rw [hptnN, Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact hag j (by omega) h2)
            ⟨hokN, fun i hi => by
              rw [hptnN]
              by_cases hi2 : i = c2.toNat
              · subst hi2; rw [Array.getElem!_set!_self _ _ _ (by rw [hok.ptnSize]; omega)]
                exact hlv
              · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi2)]; exact hb.ptn i hi,
              y6 hb.hint, by rw [y5]; exact hb.maxpos⟩
            (by rw [hcv, hptnN]; exact hsplit)
          exact ⟨s', h1, h2, h3, h4, by rw [h5, y5]⟩
        · obtain ⟨y1, y2⟩ := trivSplit_no P level c e (nx : Int) c1 c2 { s with lab := lab' }
            { st with lab := A' } hy
          rw [y1, y2, hnat]
          have hk' := hL.keep hcn
          rw [hnx] at hk'
          exact tr_list_sim hadj hnP hlP hlv hp0 hend hn k nx c _ _ F' hnxn (by omega) hF' hr1
            (fun j h1 h2 => hag j (by omega) h2)
            ⟨by rw [y2] at hokN; exact hokN, hb.ptn, hb.hint, hb.maxpos⟩ hk'
    · have hcn' : ¬ c < P.n := by omega
      refine ⟨s, by rw [trivCells, ite_eq_right hcn'], ?_, ?_, ?_, ?_⟩ <;>
        rw [Cells.passGo_ge _ _ _ _ _ _ _ hcn]
      · exact hr
      · rw [show c = n by omega] at hL; exact hL.done hn
      · exact hb

end Track3.Refine.Pure
