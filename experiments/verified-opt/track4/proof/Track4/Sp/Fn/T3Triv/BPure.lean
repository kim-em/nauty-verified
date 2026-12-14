import Track4.Sp.Fn.T3Triv.BBase

/-!
# TPMC half B: model facts for `MkRelNT`

TPMC marks (`MARK2`) only the neighbours in nontrivial cells, so the partition's hit test agrees
with the model's only for vertices whose pass-input cell start (`st.cellstart`) is not `n`. Every
vertex of a touched cell in progress is such a vertex: `bp_tlu_cs` (a start `n` stays `n` along
the cell loop) and `bp_part_ne`.
-/

namespace Track4.Sp.Fn.T3Triv
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Hex.GraphIso.Nauty (IsCell)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

theorem bp_set_ne {a : Array Nat} {i c v : Nat} (h : v ≠ i) : (a.set! i c)[v]! = a[v]! := by
  by_cases hi : i < a.size
  · rw [set!_get hi, if_neg h]
  · show (a.setIfInBounds i c)[v]! = _
    rw [Array.setIfInBounds_eq_of_size_le (by omega)]

theorem bp_set_n {a : Array Nat} {i v m : Nat} (h : a[v]! = m) : (a.set! i m)[v]! = m := by
  by_cases e : v = i
  · subst e
    by_cases hi : v < a.size
    · rw [set!_get hi, if_pos rfl]
    · show (a.setIfInBounds v m)[v]! = _
      rw [Array.setIfInBounds_eq_of_size_le (by omega)]; exact h
  · rw [bp_set_ne e]; exact h

/-- The partition reads `lab` unchanged at and after its position; its hits come from the cell. -/
theorem bp_pa_keep (vm : Array Nat) (stamp first : Nat) (lab : Array Nat) : ∀ k,
    (∀ i, first + k ≤ i → (partAt vm stamp first lab k).1[i]! = lab[i]!) ∧
    (∀ x ∈ (partAt vm stamp first lab k).2.2.toList, ∃ i, first ≤ i ∧ i < first + k ∧ x = lab[i]!) ∧
    (partAt vm stamp first lab k).2.1 ≤ first + k
  | 0 => ⟨fun _ _ => rfl, fun x hx => by simp [partAt] at hx, Nat.le_refl _⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := bp_pa_keep vm stamp first lab k
    rw [partAt_succ]
    generalize partAt vm stamp first lab k = p at h1 h2 h3
    unfold partStep
    split
    · refine ⟨fun i hi => h1 i (by omega), fun x hx => ?_, by dsimp only; omega⟩
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · obtain ⟨i, a, b, c⟩ := h2 x hx; exact ⟨i, a, by omega, c⟩
      · exact ⟨first + k, by omega, by omega, by rw [hx, h1 _ (Nat.le_refl _)]⟩
    · refine ⟨fun i hi => ?_, fun x hx => ?_, by dsimp only; omega⟩
      · dsimp only; rw [bp_set_ne (by omega)]; exact h1 i (by omega)
      · obtain ⟨i, a, b, c⟩ := h2 x hx; exact ⟨i, a, by omega, c⟩

/-- The write-back changes the starts only at the hits. -/
theorem bp_ra_keep (v2 : Nat) (hit lab starts : Array Nat) (v : Nat) (hv : ∀ x ∈ hit.toList, x ≠ v) :
    ∀ t, t ≤ hit.size → (revAt v2 hit lab starts t).2.1[v]! = starts[v]!
  | 0, _ => rfl
  | t + 1, ht => by
    rw [revAt_succ]
    have ih := bp_ra_keep v2 hit lab starts v hv t (by omega)
    simp only [revStep]
    have hm : hit[hit.size - 1 - t]! ∈ hit.toList := by
      rw [getElem!_pos hit _ (by omega)]; exact Array.getElem_mem_toList ..
    rw [bp_set_ne (Ne.symm (hv _ hm))]; exact ih

theorem bp_fix_cs {n : Nat} (level first v2 v3 : Nat) (u : RefineSt n) (v : Nat)
    (h : u.cellstart[v]! = n) : (fixRes level first v2 v3 u).cellstart[v]! = n := by
  unfold fixRes
  by_cases c1 : (v2 != v3 && v2 != first) = true
  · rw [if_pos c1]
    have h1 : (if (v2 == first + 1) = true then u.cellstart.set! u.lab[first]! n
        else u.cellstart)[v]! = n := by
      split
      · exact bp_set_n h
      · exact h
    have h2 : (if (v3 == v2 + 1) = true then
        (if (v2 == first + 1) = true then u.cellstart.set! u.lab[first]! n else u.cellstart).set!
          u.lab[v2]! n
        else (if (v2 == first + 1) = true then u.cellstart.set! u.lab[first]! n
          else u.cellstart))[v]! = n := by
      split
      · exact bp_set_n h1
      · exact h1
    by_cases c4 : (decide (v2 - first ≤ v3 - v2) && !u.active.mem first) = true
    · rw [if_pos c4]; exact h2
    · rw [if_neg c4]; exact h2
  · rw [if_neg c1]; exact h

/-- One touched cell keeps every start `n` outside the cell. -/
theorem bp_cellT_cs {n : Nat} (level first : Nat) (u : RefineSt n)
    (hlab : ∀ i, first ≤ i → i ≤ u.cellend[first]! → u.cellstart[u.lab[i]!]! ≠ n) (v : Nat)
    (h : u.cellstart[v]! = n) : (cellT level 1 first u).cellstart[v]! = n := by
  rw [tl_cell_eq]
  apply bp_fix_cs
  show (revAt _ _ _ u.cellstart _).2.1[v]! = n
  rw [bp_ra_keep _ _ _ _ v ?_ _ (Nat.le_refl _)]
  · exact h
  · intro x hx e
    obtain ⟨i, a, b, c⟩ := (bp_pa_keep u.vmarks 1 first u.lab (u.cellend[first]! + 1 - first)).2.1 x hx
    exact hlab i a (by omega) (by rw [← c, e]; exact h)

/-- The touched cells: distinct nontrivial cells of the pass input (as `tl_facts`). -/
theorem bp_cells (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) (hv : st.Valid P.level)
    (hsp : split < P.n) : (tlL P st split).toList.Nodup ∧ ∀ a ∈ (tlL P st split).toList,
      IsCell (tInit P st split W).ptn P.level a ((tInit P st split W).cellend[a]! + 1 - a) ∧
        a < (tInit P st split W).cellend[a]! ∧ (tInit P st split W).cellend[a]! < P.n :=
  scan_cells (G := P.G) (valid_scr hv W) hsp

theorem bL_size (P : RP) (st : RefineSt P.n) (split : Nat) (hv : st.Valid P.level)
    (hsp : split < P.n) : (tlL P st split).size ≤ P.n := by
  obtain ⟨hnd, hc⟩ := bp_cells P st split (fun _ => 0) hv hsp
  have hsub : (tlL P st split).toList ⊆ List.range P.n := fun a ha => by
    have := hc a ha; rw [List.mem_range]; omega
  have := hnd.length_le_of_subset hsub
  simpa using this

/-- The vertices of the `q`-th touched cell carry its start. -/
theorem bp_cell_cs (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hv : st.Valid P.level) (hsp : split < P.n) {q : Nat} (hq : q < (tlL P st split).size) :
    ∀ i, (tlL P st split)[q]! ≤ i → i ≤ (tlu P st split W q).cellend[(tlL P st split)[q]!]! →
      (tlu P st split W q).cellstart[(tlu P st split W q).lab[i]!]! = (tlL P st split)[q]! := by
  have hsc' := bp_cells P st split W hv hsp
  have hvs := valid_scr hv W
  have hql : q < (tlL P st split).toList.length := by simpa using hq
  have htr := cellFold_trace P.level 1 (tlL P st split).toList (tInit P st split W) hsc'.1 hvs.lab
    hvs.size hvs.index hsc'.2 q (Nat.le_of_lt hql)
  obtain ⟨_, _, h3, h4⟩ := htr
  have hfq : (tlL P st split)[q]! = (tlL P st split).toList[q] := by
    rw [getElem!_pos (tlL P st split) q hq, Array.getElem_toList]
  have hmem : (tlL P st split).toList[q] ∈ (tlL P st split).toList.drop q := by
    rw [List.drop_eq_getElem_cons (i := q) hql]; exact List.mem_cons_self ..
  have hcur := h4 _ hmem
  have hci := hsc'.2 _ (List.getElem_mem (l := (tlL P st split).toList) (n := q) hql)
  have he := h3.ends_eq _ _ hcur (by have := hci.2.2; omega) (by have := hci.2.2; omega)
  have heq : (tlu P st split W q).cellend[(tlL P st split).toList[q]]! =
      (tInit P st split W).cellend[(tlL P st split).toList[q]]! := by
    unfold tlu; omega
  intro i hi1 hi2
  rw [hfq] at hi1 hi2 ⊢
  rw [heq] at hi2
  have := h3.starts_eq _ _ hcur (by have := hci.2.2; omega) (by have := hci.2.2; omega) i hi1
    (by omega)
  unfold tlu
  rw [this, if_neg (by have := hci.2.1; omega)]

/-- A start `n` in the pass input stays `n` along the cell loop. -/
theorem bp_tlu_cs (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hv : st.Valid P.level) (hsp : split < P.n) :
    ∀ q, q ≤ (tlL P st split).size → ∀ v : Nat, st.cellstart[v]! = P.n →
      (tlu P st split W q).cellstart[v]! = P.n
  | 0, _, v, h => h
  | q + 1, hq, v, h => by
    rw [tlu_succ P st split W (by omega)]
    have hf := tl_facts P st split W hv hsp (q := q) (by omega)
    refine bp_cellT_cs _ _ _ (fun i a b => ?_) v (bp_tlu_cs P st split W hv hsp q (by omega) v h)
    rw [bp_cell_cs P st split W hv hsp (by omega) i a b]
    exact Nat.ne_of_lt hf.fn

/-- **The vertex at the partition's position has a pass-input start other than `n`.** -/
theorem bp_part_ne (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hv : st.Valid P.level) (hsp : split < P.n) {q k : Nat} (hq : q < (tlL P st split).size)
    (hk : k < tlln (tlu P st split W q) (tlL P st split)[q]!) :
    st.cellstart[(tlpa (tlu P st split W q) (tlL P st split)[q]! k).1[(tlL P st split)[q]! + k]!]!
      ≠ P.n := by
  rw [(bp_pa_keep _ 1 _ _ k).1 _ (Nat.le_refl _)]
  intro h
  have h1 := bp_tlu_cs P st split W hv hsp q (by omega) _ h
  have hf := tl_facts P st split W hv hsp hq
  rw [bp_cell_cs P st split W hv hsp hq _ (by omega) (by unfold tlln at hk; omega)] at h1
  exact Nat.ne_of_lt hf.fn h1

end Track4.Sp.Fn.T3Triv
