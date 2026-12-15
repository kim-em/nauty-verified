import Track4.Sp.Fn.T3Triv.BPure

/-!
# TPMC half B: a touched cell holds a hit (the unhit-prefix loop needs no end test)

The n16 partition first scans the cell's unhit prefix with no end test. That is safe because the
`q`-th touched cell of the cell loop holds a position whose vertex is hit (`bh_has_hit`):

* `bh_hit_vertex`: every touched start `a` came from a marked neighbour `v` of the splitter with
  `st.cellstart[v] = a` (HexGraphIso's `mark_neighbors`);
* `v` sits at a position `i` of the cell `a` in the pass input (`Index.Valid.nontrivial`);
* `bh_lab_keep`: the cells before `q` are other cells of the same partition, so the cell loop
  leaves `lab[i]` alone until cell `q` (`Binary.Cell.window`).
-/

namespace Track4.Sp.Fn.T3Triv
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Hex.GraphIso.Nauty (IsCell)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000

/-- Every touched start has a marked vertex of the pass input's cell. -/
theorem bh_hit_vertex (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hv : st.Valid P.level) (hsp : split < P.n) :
    ∀ a ∈ (tlL P st split).toList, ∃ v, v < P.n ∧ (tInit P st split W).vmarks[v]! = 1 ∧
      st.cellstart[v]! = a := by
  have hvs := valid_scr hv W
  have hlq := Hex.GraphIso.Nauty.Sparse.perm_bound hvs.lab hsp
  have hmark := Hex.GraphIso.Nauty.Sparse.mark_neighbors P.G ⟨(withScrX st W).lab[split]!, hlq⟩
    (withScrX st W).lab (withScrX st W).ptn (withScrX st W).cellstart (withScrX st W).cellend
    (withScrX st W).marks (withScrX st W).vmarks P.level (withScrX st W).stamp hvs.lab hvs.size
    hvs.closed hvs.index ⟨hvs.scratch.marks_size, hvs.scratch.marks_le⟩
    ⟨hvs.scratch.vmarks_size, hvs.scratch.vmarks_le⟩
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, NautyVerified.Proofs.Sparse.Refine.Trivial.mark_loop] at hmark
  intro a ha
  have ha' := (hmark.1.members a).mp ha
  obtain ⟨e, he, hva⟩ := List.mem_map.mp ha'.2
  simp only [List.mem_range'_1] at he
  have hlo := P.G.offset_mono (i := (withScrX st W).lab[split]!)
    (j := (withScrX st W).lab[split]! + 1) (Nat.le_succ _) (Nat.succ_le_of_lt hlq)
  have hhi : e < P.G.offsets[(withScrX st W).lab[split]! + 1]! := by omega
  have hj := Hex.GraphIso.Nauty.Sparse.Graph.neighbor_lt P.G ⟨_, hlq⟩ hhi
  refine ⟨_, hj, ?_, hva⟩
  have hadj := (Hex.GraphIso.Nauty.Sparse.Graph.neighbor_mem P.G ⟨_, hlq⟩ ⟨_, hj⟩).mp
    (List.mem_map.mpr ⟨e, by simp only [List.mem_range'_1]; omega, rfl⟩)
  exact (hmark.2.1 ⟨_, hj⟩).mpr hadj

/-- The `q`-th touched cell's end in the cell loop is its end in the pass input. -/
theorem bh_end_eq (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hv : st.Valid P.level) (hsp : split < P.n) {q : Nat} (hq : q < (tlL P st split).size) :
    (tlu P st split W q).cellend[(tlL P st split)[q]!]! =
      (tInit P st split W).cellend[(tlL P st split)[q]!]! := by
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
  rw [hfq]
  unfold tlu; omega

/-- **The cell loop keeps `lab` at the positions of a later touched cell.** -/
theorem bh_lab_keep (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hv : st.Valid P.level) (hsp : split < P.n) {q : Nat} (hq : q < (tlL P st split).size)
    (i : Nat) (hi1 : (tlL P st split)[q]! ≤ i)
    (hi2 : i ≤ (tInit P st split W).cellend[(tlL P st split)[q]!]!) :
    ∀ q', q' ≤ q → (tlu P st split W q').lab[i]! = (tInit P st split W).lab[i]!
  | 0, _ => rfl
  | q' + 1, hq' => by
    have ih := bh_lab_keep P st split W hv hsp hq i hi1 hi2 q' (by omega)
    rw [tlu_succ P st split W (by omega)]
    have hsc' := bp_cells P st split W hv hsp
    have hvs := valid_scr hv W
    have hql : q' < (tlL P st split).toList.length := by simp; omega
    have hqlq : q < (tlL P st split).toList.length := by simpa using hq
    have htr := cellFold_trace P.level 1 (tlL P st split).toList (tInit P st split W) hsc'.1
      hvs.lab hvs.size hvs.index hsc'.2 q' (Nat.le_of_lt hql)
    obtain ⟨h1, h2, h3, h4⟩ := htr
    have hfq : (tlL P st split)[q']! = (tlL P st split).toList[q'] := by
      rw [getElem!_pos (tlL P st split) q' (by omega), Array.getElem_toList]
    have hfq' : (tlL P st split)[q]! = (tlL P st split).toList[q] := by
      rw [getElem!_pos (tlL P st split) q hq, Array.getElem_toList]
    have hu : tlu P st split W q' =
        cellFold P.level 1 ((tlL P st split).toList.take q') (tInit P st split W) := rfl
    rw [hu] at ih
    rw [hfq, hu]
    generalize hb : (tlL P st split).toList[q'] = b
    generalize hU : cellFold P.level 1 ((tlL P st split).toList.take q') (tInit P st split W) = u
      at h1 h2 h3 h4 ih
    have hmem : b ∈ (tlL P st split).toList.drop q' := by
      rw [← hb, List.drop_eq_getElem_cons (i := q') hql]; exact List.mem_cons_self ..
    have hcur := h4 _ hmem
    have hbm : b ∈ (tlL P st split).toList := by
      rw [← hb]; exact List.getElem_mem (l := (tlL P st split).toList) (n := q') hql
    have hci := hsc'.2 _ hbm
    have he := h3.ends_eq b ((tInit P st split W).cellend[b]! + 1 - b) hcur
      (by have := hci.2.2; omega) (by have := hci.2.2; omega)
    have heq : u.cellend[b]! = (tInit P st split W).cellend[b]! := by omega
    have hcell : IsCell u.ptn P.level b (u.cellend[b]! + 1 - b) := by rw [heq]; exact hcur
    have hbody := Hex.GraphIso.Nauty.Sparse.binary_step P.level b 1 u (by omega)
      (by have := h1.length_eq; simp at this; omega) h3.starts_size
      (fun v hv => List.mem_range.mp (h1.mem_iff.mp hv))
    have hbody' : Hex.GraphIso.Nauty.Sparse.Binary.Cell P.level b (u.cellend[b]! + 1)
        (fun v => u.vmarks[v]! == 1) u (cellT P.level 1 b u) := by
      rw [← NautyVerified.Proofs.Sparse.Refine.Trivial.cellT_eq]; exact hbody
    have hout : i < b ∨ u.cellend[b]! + 1 ≤ i := by
      rcases Nat.lt_or_ge i b with h | hin1
      · exact Or.inl h
      rcases Nat.lt_or_ge u.cellend[b]! i with h | hin2'
      · exact Or.inr h
      exfalso
      have hin2 : i ≤ (tInit P st split W).cellend[b]! := by omega
      -- `lab[i]` of the pass input lies in cell `b` and in cell `a = L[q]`.
      have hsb := hvs.index.starts_eq b ((tInit P st split W).cellend[b]! + 1 - b) hci.1
        (by have := hci.2.2; omega) (by have := hci.2.2; omega) i hin1 (by omega)
      have ham : (tlL P st split).toList[q] ∈ (tlL P st split).toList :=
        List.getElem_mem (l := (tlL P st split).toList) (n := q) hqlq
      have hca := hsc'.2 _ ham
      rw [hfq'] at hi1 hi2
      have hsa := hvs.index.starts_eq (tlL P st split).toList[q]
        ((tInit P st split W).cellend[(tlL P st split).toList[q]]! + 1 -
          (tlL P st split).toList[q]) hca.1
        (by have := hca.2.2; omega) (by have := hca.2.2; omega) i hi1 (by omega)
      rw [if_neg (by have := hci.2.1; omega)] at hsb
      rw [if_neg (by have := hca.2.1; omega)] at hsa
      have hab : (tlL P st split).toList[q'] = (tlL P st split).toList[q] := by
        rw [hb]; exact hsb.symm.trans hsa
      have := (List.Nodup.getElem_inj hsc'.1).mp hab
      omega
    rw [hbody'.window.outside i hout]
    exact ih

/-- **A touched cell holds a hit**: some position of the `q`-th touched cell, in the state the
cell loop reaches it, holds a vertex marked by the scan. -/
theorem bh_has_hit (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (hv : st.Valid P.level) (hsp : split < P.n) {q : Nat} (hq : q < (tlL P st split).size) :
    ∃ k, k < tlln (tlu P st split W q) (tlL P st split)[q]! ∧
      tlhit (tlu P st split W q) (tlL P st split)[q]! k := by
  have hvs := valid_scr hv W
  have ham : (tlL P st split)[q]! ∈ (tlL P st split).toList := by
    rw [getElem!_pos (tlL P st split) q hq]; exact Array.getElem_mem_toList ..
  obtain ⟨v, hvn, hvm, hvc⟩ := bh_hit_vertex P st split W hv hsp _ ham
  obtain ⟨i, hin, hil⟩ := Hex.GraphIso.Nauty.Sparse.perm_position hvs.lab hvn
  have hne : (withScrX st W).cellstart[(withScrX st W).lab[i]!]! ≠ P.n := by
    have hf := tl_facts P st split W hv hsp hq
    show st.cellstart[(withScrX st W).lab[i]!]! ≠ P.n
    rw [show (withScrX st W).lab[i]! = v from hil, hvc]; exact Nat.ne_of_lt hf.fn
  have hnt := hvs.index.nontrivial hvs.size hvs.closed hin hne
  simp only at hnt
  have hcs : (withScrX st W).cellstart[(withScrX st W).lab[i]!]! = (tlL P st split)[q]! := by
    show st.cellstart[(withScrX st W).lab[i]!]! = _
    rw [show (withScrX st W).lab[i]! = v from hil, hvc]
  rw [hcs] at hnt
  obtain ⟨-, -, -, hai, hie⟩ := hnt
  have hend := bh_end_eq P st split W hv hsp hq
  refine ⟨i - (tlL P st split)[q]!, ?_, ?_⟩
  · have hie' : i ≤ (tInit P st split W).cellend[(tlL P st split)[q]!]! := hie
    show i - (tlL P st split)[q]! <
      (tlu P st split W q).cellend[(tlL P st split)[q]!]! + 1 - (tlL P st split)[q]!
    rw [hend]; omega
  · unfold tlhit tlpa
    rw [(bp_pa_keep _ 1 _ _ _).1 _ (Nat.le_refl _),
      show (tlL P st split)[q]! + (i - (tlL P st split)[q]!) = i by omega,
      bh_lab_keep P st split W hv hsp hq i hai hie q (Nat.le_refl _),
      (tlu_props P st split W q).1]
    show (tInit P st split W).vmarks[(withScrX st W).lab[i]!]! = 1
    rw [show (withScrX st W).lab[i]! = v from hil]; exact hvm

end Track4.Sp.Fn.T3Triv
