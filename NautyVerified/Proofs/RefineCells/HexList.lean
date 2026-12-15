import NautyVerified.Proofs.RefineCells.Hex
import NautyVerified.Proofs.Refine.CellList

/-!
# The list walk of `refine_cells` against HexGraphIso

`run_refineNontrivial : RunHex` (`Corr.lean`): with `count` holding a valid list of the
cells (`Refine/CellList.lean`), the model's list walk `RefineCells.cells` succeeds, leaves
the state of HexGraphIso's `refineNontrivial`, and leaves in `count` the list of cells of
the new partition.

The walk is simulated against the fused pass `CellList.passGo` over the snapshot of `ptn`
(`refineNontrivialFast`), which skips the singleton runs between listed starts
(`CellList.passGo_node`). The list invariant is `CellList.PassL`: unlinking a singleton is
`PassL.prune`, a cell with equal counts `PassL.restore`, and a split cell, whose fragments
`relink` links in (`relink_sim`, by `SpliceInv`), `PassL.splice`. `cell` writes `count`
only on its cell (`cell_count`) and the pass writes `ptn` only on `[c, e)`
(`nontrivialCell_ptn_out3`). Each cell's end is read from `posp` (`PospI`): `cell_sim`
keeps it for the new cells (`PospI.cell`, from the group scan's `ScanPosI`), and `relink`
reads the fragments' ends from it.
-/

namespace NautyVerified.RefineCells

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

/-- The list a `count` array holds. -/
abbrev cvOf (count : Nat → Int) : Nat → Nat := fun j => (count j).toNat

theorem cvOf_upd (count : Nat → Int) (a : Nat) (v : Int) :
    cvOf (upd count a v) = CellList.upd (cvOf count) a v.toNat := by
  funext j
  simp only [cvOf, upd, CellList.upd]
  split <;> rfl

/-! ## The model's cell end -/

theorem cellEnd_props (f : Nat → Int) (L : Int) {e : Nat} (he : f e ≤ L) :
    ∀ fuel j, j ≤ e → e < j + fuel →
      j ≤ cellEnd f L fuel j ∧ cellEnd f L fuel j ≤ e ∧ f (cellEnd f L fuel j) ≤ L ∧
        ∀ i, j ≤ i → i < cellEnd f L fuel j → L < f i
  | 0, j, h1, h2 => absurd h2 (by omega)
  | fuel + 1, j, h1, h2 => by
    rw [cellEnd]
    by_cases hj : f j > L
    · rw [ite_eq_left hj]
      have hje : j ≠ e := fun h => by subst h; omega
      obtain ⟨a, b, c, d⟩ := cellEnd_props f L he fuel (j + 1) (by omega) (by omega)
      refine ⟨by omega, b, c, fun i hi1 hi2 => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hj
      · exact d i (by omega) hi2
    · rw [ite_eq_right hj]
      exact ⟨Nat.le_refl _, h1, by omega, fun i h1 h2 => absurd h2 (by omega)⟩

/-! ## `cell` writes `count` only on its cell -/

theorem cell_count {P : Par} {c1 c2 : Nat} {s s1 : St} (h : cell P c1 c2 s = some s1) {j : Nat}
    (hj : j < c1 ∨ c2 < j) : s1.count j = s.count j := by
  unfold cell at h
  dsimp only at h
  rw [members_eq] at h
  dsimp only at h
  split at h
  · cases h; simp only; rw [ite_eq_right (by omega)]
  · split at h
    · cases h
    · cases h; simp only; rw [ite_eq_right (by omega)]

/-! ## Relinking the fragments -/

theorem relink_sim {P : Par} {f : Nat → Int} {A : Array Nat} {level c e nx : Nat} {next : Int}
    (hf : ∀ p, c ≤ p → p ≤ e → CellList.Start A level p →
      ∃ q : Nat, f p = (q : Int) ∧ CellList.IsEnd A level p q)
    (hstop : A[e]! ≤ level) (hAn : A.size ≤ P.n) (hnext : next.toNat = nx) :
    ∀ k p prev count, c ≤ p → p ≤ e + 1 → e + 1 - p ≤ k → (p ≤ e → CellList.Start A level p) →
      CellList.SpliceInv (cvOf count) A level c nx prev p →
      ∃ r, relink P f c e next k p prev count = some r ∧
        CellList.SpliceInv (cvOf r.1) A level c nx r.2 (e + 1) ∧
        ∀ j, (j < c ∨ e < j) → r.1 j = count j
  | 0, p, prev, count, h1, h2, h3, _, hS => by
    rw [show p = e + 1 by omega] at hS
    exact ⟨_, rfl, hS, fun _ _ => rfl⟩
  | k + 1, p, prev, count, h1, h2, h3, hst, hS => by
    rw [relink]
    by_cases hpe : p ≤ e
    · rw [ite_eq_left hpe]
      obtain ⟨q, hfq, hie⟩ := hf p h1 hpe (hst hpe)
      have q1 := hie.le
      have hqs := hie.size
      have q2 : q ≤ e := by
        refine Nat.le_of_not_lt fun hlt => ?_
        have := hie.run e (by omega) hlt; omega
      have hq : A[q]! ≤ level := hie.stop
      have hrun : ∀ i, p ≤ i → i < q → level < A[i]! := hie.run
      dsimp only
      rw [hfq, ite_eq_right (by omega), Int.toNat_natCast]
      have hpl := hS.prev_le
      have hst' : q + 1 ≤ e → CellList.Start A level (q + 1) := fun _ => .inr (by simpa using hq)
      by_cases hc : p ≠ q ∧ p ≠ c
      · rw [ite_eq_left hc]
        have hS'' : CellList.SpliceInv (cvOf (upd (upd count p next) prev (p : Int))) A level c nx p
            (q + 1) := by
          rw [cvOf_upd, cvOf_upd, hnext]; simpa using hS.link_in hc.2 q1 hrun hq
        obtain ⟨r, hr, r1, r2⟩ := relink_sim hf hstop hAn hnext k (q + 1) p _ (by omega) (by omega)
          (by omega) hst' hS''
        refine ⟨r, hr, r1, fun j hj => ?_⟩
        rw [r2 j hj]
        simp only [upd]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hc]
        have hS' : CellList.SpliceInv (cvOf count) A level c nx prev (q + 1) := by
          by_cases hpc : p = c
          · subst hpc; exact hS.first q1 hrun hq
          · have hpq : p = q := by omega
            subst hpq; exact hS.single hpc hq
        exact relink_sim hf hstop hAn hnext k (q + 1) prev count (by omega) (by omega)
          (by omega) hst' hS'
    · rw [ite_eq_right hpe]
      rw [show p = e + 1 by omega] at hS
      exact ⟨_, rfl, hS, fun _ _ => rfl⟩

/-! ## One nontrivial cell changes `ptn` only on `[c, e)` -/

theorem nontrivialCell_ptn_out3 {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) {c e j : Nat}
    (st : RefineSt n) (hce : c < e) (hj : j < c ∨ e ≤ j) :
    (nontrivialCell ctx level ws c e st).ptn[j]! = st.ptn[j]! := by
  by_cases hE : cmin (countsOf ctx st.lab ws c e) = cmax (countsOf ctx st.lab ws c e)
  · rw [nontrivialCell_eqc ctx level ws st hce hE]
  · rw [nontrivialCell_nec ctx level ws st hce hE]
    have : ∀ s : RefineSt n, (nontrivialFix c s).ptn = s.ptn := fun s => by
      simp only [nontrivialFix]; split <;> rfl
    rw [this]
    exact windowScan_ptn_out3 level c e _ _ _ _ _ (Nat.le_refl _) hj

/-- A cell that does not split (`splits` false) has equal counts. -/
theorem splits_false {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    (H : Hyp ctx ws level P) {s : St} {st : RefineSt n} (hr : Rel P s st) (hok : StOk n level st)
    {c1 c2 : Nat} (h12 : c1 < c2) (h2n : c2 < n) (hsp : splits P c1 c2 s = false) :
    cmin (countsOf ctx st.lab ws c1 c2) = cmax (countsOf ctx st.lab ws c1 c2) := by
  have hlab : ∀ i < n, st.lab[i]! < n := fun i hi =>
    hok.labOk i (by rw [hok.labSize]; exact hi)
  have hL := counts_eq H hr hlab (cell1 := c1) h2n
  generalize hcs : countsOf ctx st.lab ws c1 c2 = cs at hL
  have hlen : cs.length = c2 + 1 - c1 := by rw [← hcs, countsOf_length]
  have hne : cs ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
  have hcle : ∀ x ∈ cs, x ≤ n := by rw [← hcs]; exact countsOf_le' ctx st.lab ws c1 c2
  unfold splits at hsp
  rw [members_eq] at hsp
  dsimp only at hsp
  rw [hL, H.n_eq, foldl_min_seed hne hcle, foldl_max_seed hne] at hsp
  simpa using hsp

/-! ## The walk -/

theorem passGo_ge {σ : Type} (stepC : Nat → Nat → σ → σ) (ptn0 : Array Nat) (level n F c : Nat)
    (s : σ) (hc : ¬ c < n) : CellList.passGo stepC ptn0 level n F c s = s := by
  cases F <;> simp [CellList.passGo, hc]

theorem cells_ge (P : Par) (k c prev : Nat) (s : St) (hc : ¬ c < P.n) : cells P k c prev s = some s := by
  cases k <;> simp [cells, hc]

theorem list_done {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    (H : Hyp ctx ws level P) {ptn0 : Array Nat} (hn : 0 < n)
    (k c prev : Nat) (s : St) (st : RefineSt n) (F : Nat) (hc : c = n) (hr : Rel P s st)
    (hL : CellList.PassL (cvOf s.count) st.ptn level n prev c) (hP : PospI s.posp st.ptn level n) :
    ∃ s', cells P k c prev s = some s' ∧
      Rel P s' (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st) ∧
      CellList.ListOk (cvOf s'.count)
        (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st).ptn level n ∧
      PospI s'.posp (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st).ptn level n := by
  have hcn : ¬ c < n := by omega
  refine ⟨s, cells_ge P k c prev s (by rw [H.n_eq]; exact hcn), ?_, ?_, ?_⟩
  · rw [passGo_ge _ _ _ _ _ _ _ hcn]; exact hr
  · rw [passGo_ge _ _ _ _ _ _ _ hcn]; rw [hc] at hL; exact hL.done hn
  · rw [passGo_ge _ _ _ _ _ _ _ hcn]; exact hP

theorem list_sim {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    (H : Hyp ctx ws level P) {ptn0 : Array Nat} (hp0 : ptn0.size = n)
    (hend : ptn0[n - 1]! ≤ level) (hn : 0 < n) :
    ∀ (k c prev : Nat) (s : St) (st : RefineSt n) (F : Nat), c ≤ n → n - c ≤ k → n - c ≤ F →
      Rel P s st → (∀ j, c ≤ j → j < n → st.ptn[j]! = ptn0[j]!) → StOk n level st →
      st.longcode < 32768 → CellList.PassL (cvOf s.count) st.ptn level n prev c →
      PospI s.posp st.ptn level n →
      ∃ s', cells P k c prev s = some s' ∧
        Rel P s' (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st) ∧
        CellList.ListOk (cvOf s'.count)
          (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st).ptn level n ∧
        PospI s'.posp (CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st).ptn level n
  | 0, c, prev, s, st, F, hc, hk, hF, hr, hag, hok, hcode, hL, hP =>
    list_done H hn 0 c prev s st F (by omega) hr hL hP
  | k + 1, c, prev, s, st, F, hc, hk, hF, hr, hag, hok, hcode, hL, hP => by
    by_cases hcn : c < n
    · obtain ⟨hs, hr'⟩ := hL.next hcn
      generalize hnx : cvOf s.count c = nx at hs hr'
      have hcnx := hs.lt
      have hnxn := hr'.le
      have hnext : s.count c = (nx : Int) := by
        rw [← hnx]; simp only [cvOf] at hnx ⊢; omega
      have hpc := hL.prev_lt
      have hsk0 : CellList.Skip ptn0 level c nx :=
        hs.congr fun j h1 h2 => (hag j h1 (by omega)).symm
      obtain ⟨F', hF', hR⟩ := CellList.passGo_node (nontrivialCell ctx level ws)
        (CellList.nontrivialCell_id ctx level ws) st hp0 hend hcn hsk0 hnxn hF
      rw [hR]
      have hspec := Spec.cellEnd_spec hp0 hcn hend
      have hcnP : c < P.n := by rw [H.n_eq]; exact hcn
      generalize hen : Hex.GraphIso.Nauty.cellEnd ptn0 level c = e at hspec hR ⊢
      obtain ⟨he1, he2, he3, he4⟩ := hspec
      have hendc : CellList.IsEnd st.ptn level c e :=
        ⟨he1, by rw [hag e he1 he2]; exact he3,
          fun i h1 h2 => by rw [hag i h1 (by omega)]; exact he4 i h1 h2,
          by rw [hok.ptnSize]; exact he2⟩
      have hst := hL.start
      have hpe : s.posp c = (e : Int) := by
        obtain ⟨e', he', hie'⟩ := hP c hcn hst
        rw [he', hie'.unique hendc]
      rw [cells, ite_eq_left hcnP]
      dsimp only
      rw [hnext, ite_eq_right (by omega), hpe, ite_eq_right (by rw [H.n_eq]; omega), Int.toNat_natCast]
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
          exact list_sim H hp0 hend hn k nx 0 s st F' hnxn (by omega) hF' hr
            (fun j h1 h2 => hag j (by omega) h2) hok hcode hk' hP
        · rw [ite_eq_right hc0]
          have hpr := hL.prune hcn hc0 hsing
          rw [hnx] at hpr
          have hcv : cvOf (upd s.count prev (nx : Int)) = CellList.upd (cvOf s.count) prev nx := by
            rw [cvOf_upd, hnat]
          exact list_sim H hp0 hend hn k nx prev { s with count := upd s.count prev (nx : Int) } st
            F' hnxn (by omega) hF' ⟨hr.lab, hr.ptn, hr.active, hr.numcells, hr.hint, hr.maxpos,
              hr.longcode⟩
            (fun j h1 h2 => hag j (by omega) h2) hok hcode (by simp only; rw [hcv]; exact hpr) hP
      · rw [ite_eq_right hce']
        have hlt : c < e := by omega
        obtain ⟨s1, hs1, hr1, hco, hpo⟩ := cell_sim H hr hok (cell1 := c) (cell2 := e) hlt he2 hcode
        have hP1 := hpo hendc hst hP
        rw [hs1]
        dsimp only
        have hcv1 : ∀ j, (j < c ∨ e < j) → cvOf s1.count j = cvOf s.count j := fun j hj => by
          simp only [cvOf]; rw [cell_count hs1 hj]
        have hokN : StOk n level (nontrivialCell ctx level ws c e st) := nontrivialCell_stOk hok he2
        have hagN : ∀ j, nx ≤ j → j < n →
            (nontrivialCell ctx level ws c e st).ptn[j]! = ptn0[j]! := fun j h1 h2 => by
          rw [nontrivialCell_ptn_out3 _ _ _ _ hlt (.inr (by omega))]; exact hag j (by omega) h2
        have hr1' : ∀ X : Nat → Int, Rel P { s1 with count := X } (nontrivialCell ctx level ws c e st) :=
          fun X => ⟨hr1.lab, hr1.ptn, hr1.active, hr1.numcells, hr1.hint, hr1.maxpos, hr1.longcode⟩
        cases hsp : splits P c e s
        · rw [ite_eq_right (by simp), hnat]
          have hE := splits_false H hr hok hlt he2 hsp
          have hptn : (nontrivialCell ctx level ws c e st).ptn = st.ptn := by
            rw [nontrivialCell_eqc ctx level ws st hlt hE]
          have hres := hL.restore hcn hendc (cv' := cvOf s1.count) (fun j hj => hcv1 j (.inl hj))
            (fun j hj => hcv1 j (.inr hj))
          rw [hnx, ← hptn] at hres
          have hcv : cvOf (upd s1.count c (nx : Int)) = CellList.upd (cvOf s1.count) c nx := by
            rw [cvOf_upd, hnat]
          exact list_sim H hp0 hend hn k nx c { s1 with count := upd s1.count c (nx : Int) } _
            F' hnxn (by omega) hF' (hr1' _) hagN hokN hco.code (by simp only; rw [hcv]; exact hres) hP1
        · rw [ite_eq_left rfl, hnat]
          have hstopN : (nontrivialCell ctx level ws c e st).ptn[e]! ≤ level := by
            rw [nontrivialCell_ptn_out3 _ _ _ _ hlt (.inr (Nat.le_refl _))]; exact hendc.stop
          have hS0 : CellList.SpliceInv (cvOf (upd s1.count c (nx : Int)))
              (nontrivialCell ctx level ws c e st).ptn level c nx c c := by
            rw [cvOf_upd, hnat]; exact CellList.SpliceInv.init _ _ _ _ _
          have hstc : CellList.Start (nontrivialCell ctx level ws c e st).ptn level c := by
            rcases hst with h0 | h0
            · exact .inl h0
            · by_cases hc0 : c = 0
              · exact .inl hc0
              · right; rw [nontrivialCell_ptn_out3 _ _ _ _ hlt (.inl (by omega))]; exact h0
          obtain ⟨r, hrl, r1, r2⟩ := relink_sim (P := P) (f := s1.posp) (c := c)
            (fun p _ hp hsp => hP1 p (by have := hendc.size; rw [hok.ptnSize] at this; omega) hsp)
            hstopN (Nat.le_of_eq (by rw [hokN.ptnSize, H.n_eq])) hnat
            (e + 1 - c) c c (upd s1.count c (nx : Int)) (Nat.le_refl _) (by omega) (by omega)
            (fun _ => hstc) hS0
          rw [hrl]
          have hcvr : ∀ j, (j < c ∨ e < j) → cvOf r.1 j = cvOf s.count j := fun j hj => by
            rw [← hcv1 j hj]; simp only [cvOf]; rw [r2 j hj]; simp only [upd]
            rw [ite_eq_right (by omega)]
          have hsplice := hL.splice hcn hendc (ptn' := (nontrivialCell ctx level ws c e st).ptn)
            (fun j hj => nontrivialCell_ptn_out3 _ _ _ _ hlt (.inl hj))
            (fun j hj => nontrivialCell_ptn_out3 _ _ _ _ hlt (.inr hj))
            (fun j hj => hcvr j (.inl hj)) (fun j hj => hcvr j (.inr hj)) (by rw [hnx]; exact r1)
          rw [hnx] at hsplice
          exact list_sim H hp0 hend hn k nx r.2 { s1 with count := r.1 } _
            F' hnxn (by omega) hF' (hr1' _) hagN hokN hco.code hsplice hP1
    · exact list_done H hn (k + 1) c prev s st F (by omega) hr hL hP

/-! ## The pass -/

theorem run_refineNontrivial : RunHex := by
  intro n ctx level split1 split2 st P s hn hl hlv hm31 hn30 hg hsym hws hwin hwn hwm hok hnc h12
    h2n hr hlist hP
  have hdom := (plain_refineNontrivial hn hl hlv hm31 hn30 hg hsym hws hwin hwn hwm hok hnc h12 h2n hr).1
  have H : Hyp ctx (worksetOf n st.lab split1 split2) level P := ⟨hn, hl, hg, hws, hwin, hwm⟩
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  have hR : refineNontrivial ctx level split1 split2 st =
      CellList.passGo (nontrivialCell ctx level (worksetOf n st.lab split1 split2)) st.ptn level n n 0
        { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } := by
    rw [refineNontrivial_eq_fast, ← CellList.nontrivialGo_eq]; rfl
  obtain ⟨s', hs', hr', hL', hP'⟩ := list_sim H hok.ptnSize hend (by omega) (P.n + 1) 0 0 s
    { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } n
    (Nat.zero_le _) (by omega) (by omega) hr (fun _ _ _ => rfl)
    ⟨hok.labSize, hok.labOk, hok.ptnSize, hok.ptnEnd⟩ (mash_lt' _ _) (CellList.PassL.init hlist) hP
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · rw [run, ite_eq_left hdom]; exact hs'
  · rw [hR]; exact hr'
  · rw [hR]; exact hL'
  · rw [hR]; exact hP'

end NautyVerified.RefineCells
