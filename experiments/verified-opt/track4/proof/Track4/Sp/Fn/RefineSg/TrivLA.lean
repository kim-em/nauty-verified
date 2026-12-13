import Track4.Sp.Fn.RefineSg.TrivE
import Track4.Sp.Fn.RefineSg.MainPure

/-!
# `refine_sg`'s trivial pass, the touched-cell loop (830-981): the model side

`tlL` = the sorted touched cells, `tlu q` = the state after `q` of them (`cellFold`). `tl_facts`:
what the machine needs of `tlu q` and its `q`-th cell. `tl_pa_inv`/`tl_ra_inv`: the partition and the
reverse write-back keep `lab` a bounded array. `tl_cell_eq`: one cell as `fixRes` of `midSt`.
-/

namespace Track4.Sp.Fn.RefineSg
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Hex.GraphIso.Nauty (IsCell)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch

/-- The sorted touched cells. -/
abbrev tlL (P : RP) (st : RefineSt P.n) (split : Nat) : Array Nat := sortCells (tT P st split)

/-- The state after the first `q` touched cells. -/
def tlu (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) (q : Nat) : RefineSt P.n :=
  cellFold P.level 1 ((tlL P st split).toList.take q) (tInit P st split W)

theorem tlu_zero (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) :
    tlu P st split W 0 = tInit P st split W := rfl

theorem tlu_succ (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) {q : Nat}
    (hq : q < (tlL P st split).size) :
    tlu P st split W (q + 1) = cellT P.level 1 (tlL P st split)[q]! (tlu P st split W q) := by
  unfold tlu
  rw [cellFold_take _ _ _ _ (by simpa using hq)]
  congr 1
  rw [getElem!_pos (tlL P st split) q hq, Array.getElem_toList]

theorem tlu_full (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) :
    tlu P st split W (tlL P st split).size = splitSingleton P.g P.level split (withScrX st W) := by
  unfold tlu
  rw [te_ss]
  congr 1
  rw [← Array.length_toList, List.take_length]

theorem tlu_props (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) (q : Nat) :
    (tlu P st split W q).vmarks = (tInit P st split W).vmarks ∧
      (tlu P st split W q).longcode < 32768 := by
  refine ⟨(cellFold_props P.level 1 _ _ (Nat.lt_trans (mash_lt _ _) (by decide))).1, ?_⟩
  cases q with
  | zero => exact mash_lt _ _
  | succ q =>
    by_cases hq : q < (tlL P st split).size
    · rw [tlu_succ P st split W hq]; exact (cellT_props _ _ _ _).2.2.2
    · have e : tlu P st split W (q + 1) = tlu P st split W (tlL P st split).size := by
        unfold tlu
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp)]
      rw [e, tlu_full]
      exact rm_singleton_lc _ _ _ _

theorem tl_perm_get_lt {n : Nat} {a : Array Nat} (h : a.toList.Perm (List.range n)) {i : Nat}
    (hi : i < n) : a[i]! < n :=
  Hex.GraphIso.Nauty.Sparse.perm_bound h hi

theorem tl_perm_size {n : Nat} {a : Array Nat} (h : a.toList.Perm (List.range n)) : a.size = n := by
  have := h.length_eq; simpa using this

/-- The facts about the state after `q` cells and its `q`-th touched cell. -/
structure TLF (P : RP) (u : RefineSt P.n) (first : Nat) : Prop where
  fn : first < P.n
  fe : first < u.cellend[first]!
  en : u.cellend[first]! < P.n
  cell : IsCell u.ptn P.level first (u.cellend[first]! + 1 - first)
  labs : u.lab.size = P.n
  labb : ∀ i < P.n, u.lab[i]! < P.n
  ptns : u.ptn.size = P.n
  css : u.cellstart.size = P.n
  lc : u.longcode < 32768

theorem tl_facts (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) (hv : st.Valid P.level)
    (hsp : split < P.n) {q : Nat} (hq : q < (tlL P st split).size) :
    TLF P (tlu P st split W q) (tlL P st split)[q]! := by
  have hvs := valid_scr hv W
  have hsc := scan_cells (G := P.G) hvs hsp
  have hsc' : (tlL P st split).toList.Nodup ∧ ∀ a ∈ (tlL P st split).toList,
      IsCell (tInit P st split W).ptn P.level a ((tInit P st split W).cellend[a]! + 1 - a) ∧
        a < (tInit P st split W).cellend[a]! ∧ (tInit P st split W).cellend[a]! < P.n := hsc
  have hql : q < (tlL P st split).toList.length := by simpa using hq
  have htr := cellFold_trace P.level 1 (tlL P st split).toList (tInit P st split W) hsc'.1 hv.lab
    hv.size hv.index hsc'.2 q (Nat.le_of_lt hql)
  obtain ⟨h1, h2, h3, h4⟩ := htr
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
  rw [hfq]
  refine ⟨by have := hci.2.2; omega, by rw [heq]; exact hci.2.1, by rw [heq]; exact hci.2.2,
    by rw [heq]; exact hcur, tl_perm_size h1, fun i hi => tl_perm_get_lt h1 hi, h2, h3.starts_size,
    (tlu_props P st split W q).2⟩

/-- After a cell, the queue is still at most `n` long. -/
theorem tl_qle (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) (hv : st.Valid P.level)
    (hsp : split < P.n) (q : Nat) : (tlu P st split W q).queue.size ≤ P.n := by
  have hf := ((valid_scr hv W).singleton P.G split hsp).1
  have hle := rm_qle hf
  rw [te_ss, cellFold_drop P.level 1 _ _ q] at hle
  have := (cellFold_props P.level 1 ((tlL P st split).toList.drop q) (tlu P st split W q)
    (Nat.lt_trans (tlu_props P st split W q).2 (by decide))).2.1
  exact Nat.le_trans this hle

/-! ## The partition and the write-back -/

theorem tl_pa_inv {n : Nat} (vm : Array Nat) (stamp first : Nat) (lab : Array Nat)
    (hs : lab.size = n) (hb : ∀ i < n, lab[i]! < n) :
    ∀ k, first + k ≤ n →
      (partAt vm stamp first lab k).1.size = n ∧
      (∀ i < n, (partAt vm stamp first lab k).1[i]! < n) ∧
      (partAt vm stamp first lab k).2.1 + (partAt vm stamp first lab k).2.2.size = first + k ∧
      (∀ i < (partAt vm stamp first lab k).2.2.size, (partAt vm stamp first lab k).2.2[i]! < n)
  | 0, _ => ⟨hs, hb, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨h1, h2, h3, h4⟩ := tl_pa_inv vm stamp first lab hs hb k (by omega)
    rw [partAt_succ]
    generalize partAt vm stamp first lab k = p at h1 h2 h3 h4
    unfold partStep
    split
    · refine ⟨h1, h2, by dsimp only; rw [Array.size_push]; omega, ?_⟩
      intro i hi
      simp only [Array.size_push] at hi
      rw [push_get (by omega)]
      split
      · exact h2 _ (by omega)
      · exact h4 i (by omega)
    · refine ⟨by simp [h1], ?_, by dsimp only; omega, h4⟩
      intro i hi
      rw [set!_get (by omega)]
      split
      · exact h2 _ (by omega)
      · exact h2 i hi

theorem tl_ra_v3 (v2 : Nat) (hit lab starts : Array Nat) :
    ∀ t, (revAt v2 hit lab starts t).2.2 = v2 + t
  | 0 => rfl
  | t + 1 => by
    rw [revAt_succ]
    simp only [revStep]
    rw [tl_ra_v3 v2 hit lab starts t]; omega

theorem tl_ra_inv {n : Nat} (v2 : Nat) (hit lab starts : Array Nat) (hs : lab.size = n)
    (hb : ∀ i < n, lab[i]! < n) (hh : ∀ i < hit.size, hit[i]! < n) (hss : starts.size = n) :
    ∀ t, t ≤ hit.size → v2 + t ≤ n →
      (revAt v2 hit lab starts t).1.size = n ∧
      (∀ i < n, (revAt v2 hit lab starts t).1[i]! < n) ∧
      (revAt v2 hit lab starts t).2.1.size = n
  | 0, _, _ => ⟨hs, hb, hss⟩
  | t + 1, ht, hv => by
    obtain ⟨h1, h2, h3⟩ := tl_ra_inv v2 hit lab starts hs hb hh hss t (by omega) (by omega)
    have e3 := tl_ra_v3 v2 hit lab starts t
    rw [revAt_succ]
    generalize revAt v2 hit lab starts t = r at h1 h2 h3 e3
    simp only [revStep]
    refine ⟨by simp [h1], ?_, by simp [h3]⟩
    intro i hi
    rw [set!_get (by omega)]
    split
    · exact hh _ (by omega)
    · exact h2 i hi

theorem tl_fixRes_qsize {n : Nat} (level first v2 v3 : Nat) (u : RefineSt n)
    (h : (v2 != v3 && v2 != first) = true) :
    (fixRes level first v2 v3 u).queue.size = u.queue.size + 1 := by
  rw [fixRes_true _ _ _ _ _ h]
  dsimp only
  split <;> simp [RefineSt.push, RefineSt.hash]

/-- One touched cell: the partition (`len` positions), the write-back, the bookkeeping. -/
theorem tl_cell_eq {n : Nat} (level first : Nat) (u : RefineSt n) :
    cellT level 1 first u =
      fixRes level first (partAt u.vmarks 1 first u.lab (u.cellend[first]! + 1 - first)).2.1
        ((partAt u.vmarks 1 first u.lab (u.cellend[first]! + 1 - first)).2.1 +
          (partAt u.vmarks 1 first u.lab (u.cellend[first]! + 1 - first)).2.2.size)
        (midSt 1 first u) := by
  rw [cellT_fix, tl_ra_v3]

/-! ## `Rep` updates -/

theorem tl_rep_lc {P : RP} {V : BV} {w : RefineSt P.n} (h : Rep P V w) (x : Nat) :
    Rep P V { w with longcode := x } :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

theorem tl_rep_lab {P : RP} {V : BV} {w : RefineSt P.n} (h : Rep P V w) {x : Nat} (hx : x < P.n)
    (hs : w.lab.size = P.n) (v : Nat) :
    Rep P { V with lab := upd V.lab x (v : Int) } { w with lab := w.lab.set! x v } := by
  refine ⟨fun y hy => ?_, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  show upd V.lab x (v : Int) y = ((w.lab.set! x v)[y]! : Int)
  rw [set!_get (by omega)]
  by_cases e : y = x
  · subst e; simp only [upd, if_true]
  · rw [upd, if_neg e, if_neg e]; exact h.lab y hy

theorem tl_rep_w3 {P : RP} {V : BV} {w : RefineSt P.n} (h : Rep P V w) (x : Nat) {v : Nat}
    (hv : v < 2 ^ 31) : Rep P { V with w3 := upd V.w3 x (v : Int) } w := by
  refine ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, fun i hi => ?_⟩, h.ptnSmall⟩
  show 0 ≤ upd V.w3 x (v : Int) i ∧ upd V.w3 x (v : Int) i < 2 ^ 31
  simp only [upd]
  split
  · omega
  · exact h.marks.hits i hi

theorem tl_rep_cs {P : RP} {V : BV} {w : RefineSt P.n} (h : Rep P V w) {x : Nat} (hx : x < P.n)
    (hsz : w.cellstart.size = P.n) (v : Nat) :
    Rep P { V with w1 := upd V.w1 x (v : Int) } { w with cellstart := w.cellstart.set! x v } := by
  refine ⟨h.lab, h.ptn, h.nc, h.act, fun y hy => ?_, h.queue, h.nactive, h.marks.setw1 _,
    h.ptnSmall⟩
  show upd V.w1 x (v : Int) y = ((w.cellstart.set! x v)[y]! : Int)
  rw [set!_get (by omega)]
  by_cases e : y = x
  · subst e; simp only [upd, if_true]
  · rw [upd, if_neg e, if_neg e]; exact h.starts y hy

/-- Two `Rep`s for states with the same `Rep` fields. -/
theorem tl_rep_congr {P : RP} {V : BV} {w w' : RefineSt P.n} (h : Rep P V w) (hl : w'.lab = w.lab)
    (hp : w'.ptn = w.ptn) (hn : w'.numcells = w.numcells) (ha : w'.active = w.active)
    (hs : w'.cellstart = w.cellstart) (hq : w'.queue = w.queue) : Rep P V w' := by
  refine ⟨fun i hi => hl ▸ h.lab i hi, fun i hi => hp ▸ h.ptn i hi, hn ▸ h.nc, ha ▸ h.act,
    fun v hv => hs ▸ h.starts v hv, fun i hi => ?_, ?_, h.marks, fun i hi => hp ▸ h.ptnSmall i hi⟩
  · rw [hq] at hi ⊢; exact h.queue i hi
  · rw [hq]; exact h.nactive

end Track4.Sp.Fn.RefineSg
