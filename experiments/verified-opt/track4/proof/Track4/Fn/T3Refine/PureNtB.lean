import Track4.Fn.T3Refine.PureNtA

/-!
# The nontrivial pass's list walk against HexGraphIso

`nt_list_sim`: track 2's `list_sim` (`PureCellsHexList.lean`) for the model's `ntCells`: with
`count` holding a valid list, `ntCells` succeeds and leaves HexGraphIso's state of the fused
pass `CellList.passGo nontrivialCell` and a valid list. A nonsingleton cell is `ntCell`, which
is track 2's `Cells.cell` on every field but `bucket` (`ntCell_cell`); the tail `relink` after a
cell that does not split is the identity on the list but `count[cell1] = next`
(`relink_unsplit`), which is track 2's path for that case.
-/

namespace Track3.Refine.Pure

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

theorem cellEnd_congr (f g : Nat → Int) (L : Int) :
    ∀ fuel j, (∀ i, j ≤ i → i < j + fuel → f i = g i) →
      Cells.cellEnd f L fuel j = Cells.cellEnd g L fuel j
  | 0, _, _ => rfl
  | fuel + 1, j, h => by
    rw [Cells.cellEnd, Cells.cellEnd, h j (Nat.le_refl _) (by omega)]
    split
    · exact cellEnd_congr f g L fuel (j + 1) fun i h1 h2 => h i (by omega) (by omega)
    · rfl

/-- The tail relink of a cell that did not split links nothing. -/
theorem relink_unsplit (C : Cells.Par) (f : Nat → Int) {c e : Nat} (next : Int) (count : Nat → Int)
    (hce : c < e) (hq : Cells.cellEnd f C.level (C.n - c) c = e) :
    Cells.relink C f c e next (e + 1 - c) c c count = (count, c) := by
  obtain ⟨k, hk⟩ : ∃ k, e + 1 - c = k + 1 := ⟨e - c, by omega⟩
  rw [hk, Cells.relink, ite_eq_left (by omega), hq, ite_eq_right (by omega)]
  cases k with
  | zero => rfl
  | succ k => rw [Cells.relink, ite_eq_right (by omega)]

/-- The model's state holds HexGraphIso's (track 2's `Corr` on `prj s`). -/
abbrev R {n : Nat} (M : Nat) (s : St) (st : RefineSt n) : Prop := Cells.Corr M (prj s) st

theorem nt_count {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par} {sp : Spl}
    {w : Nat → BitVec 64} (H : Cells.Hyp ctx ws level (toC P sp.wlo sp.wn w))
    (hcnt : ∀ v < n, vcount P w sp v = ws.cardInter ctx.g[v]!) {s : St} {st : RefineSt n}
    (hr : R P.m s st) (hok : Hex.GraphIso.Nauty.StOk n level st) {j : Nat} (hj : j < n) :
    vcount P w sp (s.lab j).toNat = Cells.rowCount (toC P sp.wlo sp.wn w) (s.lab j).toNat ∧
      vcount P w sp (s.lab j).toNat ≤ P.n := by
  have hl : (s.lab j).toNat = st.lab[j]! := by
    rw [show s.lab j = (prj s).lab j from rfl, hr.lab j hj, Int.toNat_natCast]
  have hlt : st.lab[j]! < n := hok.labOk j (by rw [hok.labSize]; exact hj)
  rw [hl, Cells.rowCount_eq H hlt, hcnt _ hlt]
  refine ⟨rfl, ?_⟩
  rw [VSet.cardInter_eq]
  have := VSet.card_le (ws.inter ctx.g[st.lab[j]!]!)
  have h2 : (toC P sp.wlo sp.wn w).n = P.n := rfl
  have := H.n_eq; omega

theorem nt_list_sim {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par} {sp : Spl}
    {w : Nat → BitVec 64} (H : Cells.Hyp ctx ws level (toC P sp.wlo sp.wn w))
    (hcnt : ∀ v < n, vcount P w sp v = ws.cardInter ctx.g[v]!)
    {ptn0 : Array Nat} (hp0 : ptn0.size = n) (hend : ptn0[n - 1]! ≤ level) (hn : 0 < n) :
    ∀ (k c prev : Nat) (s : St) (st : RefineSt n) (F : Nat), s.ws = w → c ≤ n → n - c ≤ k →
      n - c ≤ F → R P.m s st → (∀ j, c ≤ j → j < n → st.ptn[j]! = ptn0[j]!) →
      Hex.GraphIso.Nauty.StOk n level st → st.longcode < 32768 →
      CellList.PassL (Cells.cvOf s.count) st.ptn level n prev c →
      ∃ s', ntCells P sp k c prev s = some s' ∧ s'.ws = w ∧
        R P.m s' (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st) ∧
        CellList.ListOk (Cells.cvOf s'.count)
          (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st).ptn level n
  | 0, c, prev, s, st, F, hw, hc, hk, hF, hr, hag, hok, hcode, hL => by
    have hcn : ¬ c < n := by omega
    have hnP : P.n = n := H.n_eq
    refine ⟨s, by rw [ntCells, ite_eq_right (by omega)], hw, ?_, ?_⟩
    · rw [Cells.passGo_ge _ _ _ _ _ _ _ hcn]; exact hr
    · rw [Cells.passGo_ge _ _ _ _ _ _ _ hcn]; rw [show c = n by omega] at hL; exact hL.done hn
  | k + 1, c, prev, s, st, F, hw, hc, hk, hF, hr, hag, hok, hcode, hL => by
    have hnP : P.n = n := H.n_eq
    have hlP : P.level = level := H.level_eq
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
      obtain ⟨F', hF', hR⟩ := CellList.passGo_node (nontrivialCell ctx level ws)
        (CellList.nontrivialCell_id ctx level ws) st hp0 hend hcn hsk0 hnxn hF
      rw [hR]
      have hspec := NautyVerified.Spec.cellEnd_spec hp0 hcn hend
      have hptnS : ∀ j < n, s.ptn j = (st.ptn[j]! : Int) := fun j hj => hr.ptn j hj
      have hce : cellEnd s.ptn P.level (P.n - c) c = Hex.GraphIso.Nauty.cellEnd ptn0 level c := by
        rw [cellEnd_eq, hlP, Hex.GraphIso.Nauty.cellEnd, hp0, hnP]
        exact Cells.cellEnd_eq s.ptn ptn0 level c (fun j h1 h2 => by rw [hptnS j h2, hag j h1 h2])
          _ _ (Nat.le_refl _) (by omega)
      have hcnP : c < P.n := by omega
      rw [ntCells, ite_eq_left hcnP]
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
        rw [ite_eq_left rfl, CellList.nontrivialCell_id, hnat]
        have hsing : st.ptn[c]! ≤ level := hendc.stop
        by_cases hc0 : c = 0
        · subst hc0
          rw [ite_eq_left rfl]
          have hp0' : prev = 0 := by omega
          subst hp0'
          have hk' := hL.keep hcn
          rw [hnx] at hk'
          exact nt_list_sim H hcnt hp0 hend hn k nx 0 s st F' hw hnxn (by omega) hF' hr
            (fun j h1 h2 => hag j (by omega) h2) hok hcode hk'
        · rw [ite_eq_right hc0]
          have hpr := hL.prune hcn hc0 hsing
          rw [hnx] at hpr
          have hcv : Cells.cvOf (upd s.count prev (nx : Int)) =
              CellList.upd (Cells.cvOf s.count) prev nx := by
            rw [upd_eq, Cells.cvOf_upd, hnat]
          exact nt_list_sim H hcnt hp0 hend hn k nx prev { s with count := upd s.count prev (nx : Int) }
            st F' hw hnxn (by omega) hF' ⟨hr.lab, hr.ptn, hr.active, hr.numcells, hr.hint, hr.maxpos,
              hr.longcode⟩
            (fun j h1 h2 => hag j (by omega) h2) hok hcode (by simp only; rw [hcv]; exact hpr)
      · rw [ite_eq_right hce']
        have hlt : c < e := by omega
        obtain ⟨s1, hs1, s', hs', hws', hprj⟩ := ntCell_cell P sp s hlt
          (fun j h1 h2 => by rw [hw]; exact (nt_count H hcnt hr hok (by omega)).1)
          (fun j h1 h2 => by rw [hw]; exact (nt_count H hcnt hr hok (by omega)).2)
        rw [hw] at hs1 hs'
        obtain ⟨s2, hs2, hr1, hco⟩ := Cells.cell_sim H hr hok (cell1 := c) (cell2 := e) hlt he2 hcode
        rw [hs1] at hs2
        cases hs2
        rw [hs']
        dsimp only
        have hptn1 : s'.ptn = s1.ptn := congrArg Cells.St.ptn hprj
        have hcount1 : s'.count = s1.count := congrArg Cells.St.count hprj
        rw [relink_eq P sp.wlo sp.wn w, hnat, upd_eq]
        have hR1 : ∀ X, R P.m { s' with count := X } (nontrivialCell ctx level ws c e st) := fun X => by
          show Cells.Corr P.m { prj s' with count := X } _
          rw [hprj]
          exact ⟨hr1.lab, hr1.ptn, hr1.active, hr1.numcells, hr1.hint, hr1.maxpos, hr1.longcode⟩
        have hcv1 : ∀ j, (j < c ∨ e < j) → Cells.cvOf s'.count j = Cells.cvOf s.count j :=
          fun j hj => by simp only [Cells.cvOf]; rw [hcount1, Cells.cell_count hs1 hj]; rfl
        have hptnR : ∀ i < n, s'.ptn i = ((nontrivialCell ctx level ws c e st).ptn[i]! : Int) :=
          fun i hi => by rw [hptn1]; exact hr1.ptn i hi
        have hokN : Hex.GraphIso.Nauty.StOk n level (nontrivialCell ctx level ws c e st) :=
          nontrivialCell_stOk hok he2
        have hagN : ∀ j, nx ≤ j → j < n →
            (nontrivialCell ctx level ws c e st).ptn[j]! = ptn0[j]! := fun j h1 h2 => by
          rw [Cells.nontrivialCell_ptn_out3 _ _ _ _ hlt (.inr (by omega))]; exact hag j (by omega) h2
        cases hsp : Cells.splits (toC P sp.wlo sp.wn w) c e (prj s)
        · have hE := Cells.splits_false H hr hok hlt he2 hsp
          have hptn : (nontrivialCell ctx level ws c e st).ptn = st.ptn := by
            rw [Cells.nontrivialCell_eqc ctx level ws st hlt hE]
          have hq : Cells.cellEnd s'.ptn (toC P sp.wlo sp.wn w).level ((toC P sp.wlo sp.wn w).n - c) c
              = e := by
            rw [← hce, cellEnd_eq]
            refine cellEnd_congr _ _ _ _ _ fun i h1 h2 => ?_
            have hi : i < n := by
              have : (toC P sp.wlo sp.wn w).n = P.n := rfl
              omega
            rw [hptnR i hi, hptn, hptnS i hi]
          rw [relink_unsplit _ _ _ _ hlt hq]
          dsimp only
          have hres := hL.restore hcn hendc (cv' := Cells.cvOf s'.count) (fun j hj => hcv1 j (.inl hj))
            (fun j hj => hcv1 j (.inr hj))
          rw [hnx, ← hptn] at hres
          have hcv : Cells.cvOf (Cells.upd s'.count c (nx : Int)) =
              CellList.upd (Cells.cvOf s'.count) c nx := by
            rw [Cells.cvOf_upd, hnat]
          exact nt_list_sim H hcnt hp0 hend hn k nx c { s' with count := Cells.upd s'.count c (nx : Int) } _
            F' (by rw [← hw]; exact hws') hnxn (by omega) hF' (hR1 _) hagN hokN hco.code
            (by simp only; rw [hcv]; exact hres)
        · have hstopN : (nontrivialCell ctx level ws c e st).ptn[e]! ≤ level := by
            rw [Cells.nontrivialCell_ptn_out3 _ _ _ _ hlt (.inr (Nat.le_refl _))]; exact hendc.stop
          have hS0 : CellList.SpliceInv (Cells.cvOf (Cells.upd s'.count c (nx : Int)))
              (nontrivialCell ctx level ws c e st).ptn level c nx c c := by
            rw [Cells.cvOf_upd, hnat]; exact CellList.SpliceInv.init _ _ _ _ _
          obtain ⟨r1, r2⟩ := Cells.relink_sim (P := toC P sp.wlo sp.wn w) (f := s'.ptn) (c := c)
            H.level_eq (fun i hi => hptnR i (by omega)) hstopN (by rw [H.n_eq]; exact he2) hnat
            (e + 1 - c) c c (Cells.upd s'.count c (nx : Int)) (Nat.le_refl _) (by omega) (by omega) hS0
          generalize Cells.relink (toC P sp.wlo sp.wn w) s'.ptn c e (nx : Int) (e + 1 - c) c c
            (Cells.upd s'.count c (nx : Int)) = r at r1 r2 ⊢
          have hcvr : ∀ j, (j < c ∨ e < j) → Cells.cvOf r.1 j = Cells.cvOf s.count j := fun j hj => by
            rw [← hcv1 j hj]; simp only [Cells.cvOf]; rw [r2 j hj]; simp only [Cells.upd]
            rw [ite_eq_right (by omega)]
          have hsplice := hL.splice hcn hendc (ptn' := (nontrivialCell ctx level ws c e st).ptn)
            (fun j hj => Cells.nontrivialCell_ptn_out3 _ _ _ _ hlt (.inl hj))
            (fun j hj => Cells.nontrivialCell_ptn_out3 _ _ _ _ hlt (.inr hj))
            (fun j hj => hcvr j (.inl hj)) (fun j hj => hcvr j (.inr hj)) (by rw [hnx]; exact r1)
          rw [hnx] at hsplice
          exact nt_list_sim H hcnt hp0 hend hn k nx r.2 { s' with count := r.1 } _
            F' (by rw [← hw]; exact hws') hnxn (by omega) hF' (hR1 _) hagN hokN hco.code hsplice
    · have hcn' : ¬ c < P.n := by omega
      refine ⟨s, by rw [ntCells, ite_eq_right hcn'], hw, ?_, ?_⟩
      · rw [Cells.passGo_ge _ _ _ _ _ _ _ hcn]; exact hr
      · rw [Cells.passGo_ge _ _ _ _ _ _ _ hcn]; rw [show c = n by omega] at hL; exact hL.done hn

end Track3.Refine.Pure
