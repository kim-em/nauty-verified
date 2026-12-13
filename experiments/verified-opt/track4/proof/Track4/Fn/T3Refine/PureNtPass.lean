import Track4.Fn.T3Refine.PureNtB

/-!
# The nontrivial pass of the model is HexGraphIso's `refineNontrivial`

`pass_nt`: for a splitter `[split1, split2]` with `split1 < split2`, the model's `pass` (build
`workset` top word first, add the splitter's vertices, find its word window, choose the pair or
window count, mash the size, walk the list) leaves HexGraphIso's `refineNontrivial` state and a
valid list. The count is `cardInter` in both modes (`vcount_pair`, `vcount_window`).
-/

namespace Track3.Refine.Pure

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

theorem wsClear_eq : ∀ k (ws : Nat → BitVec 64) j, wsClear k ws j = if j < k then 0 else ws j
  | 0, ws, j => by simp [wsClear]
  | k + 1, ws, j => by
    rw [wsClear, wsClear_eq k]
    simp only [upd]
    by_cases h1 : j < k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = k
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem setRep_wsClear {n M : Nat} (hn : n ≤ 64 * M) (ws : Nat → BitVec 64) :
    SetRep (wsClear M ws) M (VSet.empty : VSet n) := by
  refine ⟨hn, fun v hv => ?_⟩
  rw [VSet.mem_empty, SetwordsMem, wsClear_eq, ite_eq_left (by omega)]
  simp

theorem setRep_wsFill {n M : Nat} (lab : Nat → Int) (A : Array Nat) :
    ∀ k i (ws : Nat → BitVec 64) (W : VSet n), SetRep ws M W →
      (∀ o < k, lab (i + o) = (A[i + o]! : Int) ∧ A[i + o]! < n) →
      SetRep (wsFill lab k i ws) M ((List.range k).foldl (fun w o => w.insert A[i + o]!) W)
  | 0, _, _, _, h, _ => by simpa [wsFill] using h
  | k + 1, i, ws, W, h, hl => by
    rw [wsFill, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    obtain ⟨h1, h2⟩ := hl 0 (by omega)
    rw [Nat.add_zero] at h1 h2
    rw [Nat.add_zero, h1, Int.toNat_natCast]
    have h3 := setRep_wsFill lab A k (i + 1) _ _ (Cells.setRep_addElt h h2) (fun o ho => by
        have := hl (o + 1) (by omega); rwa [show i + (o + 1) = i + 1 + o by omega] at this)
    have : (fun (w : VSet n) (o : Nat) => w.insert A[i + 1 + o]!) =
        (fun (w : VSet n) (o : Nat) => w.insert A[i + o.succ]!) :=
      funext fun w => funext fun o => by rw [show i + o.succ = i + 1 + o by omega]
    rw [← this]; exact h3

theorem wsLo_spec (ws : Nat → BitVec 64) :
    ∀ k j, j ≤ wsLo ws k j ∧ wsLo ws k j ≤ j + k ∧ ∀ i, j ≤ i → i < wsLo ws k j → ws i = 0
  | 0, j => ⟨Nat.le_refl _, by simp [wsLo], fun i h1 h2 => by simp [wsLo] at h2; omega⟩
  | k + 1, j => by
    rw [wsLo]
    by_cases h : ws j = 0
    · rw [ite_eq_left h]
      obtain ⟨a, b, c⟩ := wsLo_spec ws k (j + 1)
      refine ⟨by omega, by omega, fun i h1 h2 => ?_⟩
      by_cases hij : i = j
      · subst hij; exact h
      · exact c i (by omega) h2
    · rw [ite_eq_right h]
      exact ⟨Nat.le_refl _, by omega, fun i h1 h2 => by omega⟩

theorem wsHi_spec (ws : Nat → BitVec 64) :
    ∀ k j, k ≤ j → wsHi ws k j ≤ j ∧ ∀ i, wsHi ws k j ≤ i → i < j → ws i = 0
  | 0, j, _ => ⟨by simp [wsHi], fun i h1 h2 => by simp [wsHi] at h1; omega⟩
  | k + 1, j, hk => by
    rw [wsHi]
    by_cases h : ws (j - 1) = 0
    · rw [ite_eq_left h]
      obtain ⟨a, c⟩ := wsHi_spec ws k (j - 1) (by omega)
      refine ⟨by omega, fun i h1 h2 => ?_⟩
      by_cases hij : i = j - 1
      · subst hij; exact h
      · exact c i h1 (by omega)
    · rw [ite_eq_right h]
      exact ⟨Nat.le_refl _, fun i h1 h2 => by omega⟩

theorem pass_nt {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {st : RefineSt n} {P : Par}
    {s : St} (hn : P.n = n) (hl : P.level = level) (hnM : n ≤ 64 * P.m)
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!)
    (hok : Hex.GraphIso.Nauty.StOk n level st) (h12 : split1 < split2) (h2n : split2 < n)
    (hr : R P.m s st) (hlist : CellList.ListOk (Cells.cvOf s.count) st.ptn level n) :
    ∃ s', pass P split1 split2 s = some s' ∧
      R P.m s' (refineNontrivial ctx level split1 split2 st) ∧
      CellList.ListOk (Cells.cvOf s'.count) (refineNontrivial ctx level split1 split2 st).ptn
        level n := by
  have hlab : ∀ i < n, s.lab i = (st.lab[i]! : Int) := hr.lab
  have hlabn : ∀ i < n, st.lab[i]! < n := fun i hi => hok.labOk i (by rw [hok.labSize]; exact hi)
  rw [pass, ite_eq_right (by omega)]
  dsimp only
  generalize hW : wsFill s.lab (split2 + 1 - split1) split1 (wsClear P.m s.ws) = w
  have hwr : SetRep w P.m (worksetOf n st.lab split1 split2) := by
    rw [← hW, worksetOf]
    exact setRep_wsFill s.lab st.lab _ _ _ _ (setRep_wsClear hnM _)
      (fun o ho => ⟨hlab _ (by omega), hlabn _ (by omega)⟩)
  obtain ⟨lo1, lo2, lo3⟩ := wsLo_spec w P.m 0
  obtain ⟨hi1, hi2⟩ := wsHi_spec w P.m P.m (Nat.le_refl _)
  generalize wsLo w P.m 0 = wlo at lo1 lo2 lo3
  generalize wsHi w P.m P.m = whi at hi1 hi2
  have H : Cells.Hyp ctx (worksetOf n st.lab split1 split2) level (toC P wlo (whi - wlo) w) :=
    { n_eq := hn
      level_eq := hl
      graph := fun v hv => by
        have := hg v hv
        simp only [toC]
        rwa [Nat.mul_comm v P.m]
      workset := hwr
      window := fun j hj h => by
        change j < P.m at hj
        change j < wlo ∨ wlo + (whi - wlo) ≤ j at h
        rcases h with h | h
        · exact lo3 j (Nat.zero_le _) h
        · exact hi2 j (by omega) hj
      wlo_wn := show wlo + (whi - wlo) ≤ P.m by omega }
  have hn0 : 0 < n := by omega
  have hcnt : ∀ v < n, vcount P w (⟨wlo, whi - wlo, decide (split2 = split1 + 1),
      (s.lab split1).toNat, (s.lab split2).toNat⟩ : Spl) v =
      (worksetOf n st.lab split1 split2).cardInter ctx.g[v]! := by
    intro v hv
    by_cases hp : split2 = split1 + 1
    · subst hp
      have e1 : (s.lab split1).toNat = st.lab[split1]! := by
        rw [hlab _ (by omega), Int.toNat_natCast]
      have e2 : (s.lab (split1 + 1)).toNat = st.lab[split1 + 1]! := by
        rw [hlab _ (by omega), Int.toNat_natCast]
      have b1 : (s.lab split1).toNat < n := by rw [e1]; exact hlabn _ (by omega)
      have b2 : (s.lab (split1 + 1)).toNat < n := by rw [e2]; exact hlabn _ (by omega)
      rw [vcount_pair hg w (by simp) b1 b2 hv, worksetOf_pair]
      simp only
      rw [hlab _ (by omega), hlab _ (by omega), Int.toNat_natCast, Int.toNat_natCast]
    · exact vcount_window (by simp [hp]) H hv
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  have hR : refineNontrivial ctx level split1 split2 st =
      CellList.passGo (nontrivialCell ctx level (worksetOf n st.lab split1 split2)) st.ptn level n n 0
        { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } := by
    rw [refineNontrivial_eq_fast, ← CellList.nontrivialGo_eq]; rfl
  obtain ⟨s', hs', -, hr', hL'⟩ := nt_list_sim H hcnt hok.ptnSize hend hn0 (P.n + 1) 0 0
    { s with ws := w, longcode := mash s.longcode (split2 - split1 + 1) }
    { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } n rfl
    (Nat.zero_le _) (by omega) (by omega)
    ⟨hr.lab, hr.ptn, hr.active, hr.numcells, hr.hint, hr.maxpos,
      by show mash s.longcode _ = Hex.GraphIso.Nauty.mash st.longcode _; rw [← hr.longcode]; rfl⟩
    (fun _ _ _ => rfl) ⟨hok.labSize, hok.labOk, hok.ptnSize, hok.ptnEnd⟩ (Cells.mash_lt' _ _)
    (CellList.PassL.init hlist)
  exact ⟨s', hs', by rw [hR]; exact hr', by rw [hR]; exact hL'⟩

end Track3.Refine.Pure
