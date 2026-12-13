import Track4.Sp.Fn.RefineSg.NtLDefs

/-!
# `refine_sg`'s nontrivial pass, the cell loop: the loop's model invariant (pure)

`nlF l b k`: the fold of `splitCounts` over the first `k` touched starts. `LInv`: at turn `i` the
state is `nlF … i`, it keeps `Nontrivial.Fold` for the remaining starts and the cell budget.
`linv_init` (from `NtMid`), `linv_pre` (the turn's `NlPre`), `linv_next`, `linv_end`
(`splitNontrivial`, by `ntS_split`). `nl_qb`/`nl_ncb`: the room bounds (queue entries are cell
starts outside the cell's interior; each interior position is open, so not counted by `bcount`).
-/

namespace Track4.Sp.Fn.RefineSg

open Hex.GraphIso.Nauty (IsCell bcount mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitCounts)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

variable {n : Nat}

/-- The fold over the first `k` starts of `l`. -/
def nlF (level : Nat) (l : List Nat) (b : RefineSt n) (k : Nat) : RefineSt n :=
  (l.take k).foldl (fun t first => splitCounts level first false t) b

theorem nlF_succ (level : Nat) (l : List Nat) (b : RefineSt n) {k : Nat} (hk : k < l.length) :
    nlF level l b (k + 1) = splitCounts level l[k] false (nlF level l b k) := by
  simp only [nlF, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Room -/

theorem nl_len_le (l : List Nat) (hl : l.Nodup) (hb : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have := List.Nodup.length_le_of_subset hl (l₂ := List.range n) fun x hx =>
    List.mem_range.2 (hb x hx)
  simpa using this

/-- The queue avoids the cell's interior `(first, e]`. -/
theorem nl_qb {level : Nat} {b : RefineSt n} (hv : b.Valid level) {first e : Nat}
    (hc : IsCell b.ptn level first (e + 1 - first)) (hfe : first ≤ e) (hen : e < n) :
    b.queue.size + (e + 1 - first) ≤ n + 1 := by
  have hint := hc.2.2.1
  have hout : ∀ x ∈ b.queue.toList, ¬ (first < x ∧ x ≤ e) := by
    intro x hx ⟨h1, h2⟩
    have hs := hv.queue.starts x ((hv.queue.set.mem x).mp hx)
    rcases hs with h0 | h0
    · omega
    · have := hint (x - 1) (by omega) (by omega); omega
  have hnd : (b.queue.toList ++ List.range' (first + 1) (e - first)).Nodup := by
    refine List.nodup_append.2 ⟨hv.queue.set.nodup, List.nodup_range', ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_range'_1] at hy
    exact hout x hx ⟨by omega, by omega⟩
  have := nl_len_le _ hnd fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact hv.queue.set.bound h
    · simp only [List.mem_range'_1] at h; omega
  simp only [List.length_append, List.length_range', Array.length_toList] at this
  omega

/-- The cell's open positions `[first, e)` are not counted by `bcount`. -/
theorem nl_bcount {level : Nat} {ptn : Array Nat} {first e : Nat}
    (hc : IsCell ptn level first (e + 1 - first)) (hfe : first ≤ e) (hen : e < n) :
    bcount ptn level n + (e - first) ≤ n := by
  have hint := hc.2.2.1
  unfold bcount
  have h1 := List.length_eq_countP_add_countP (fun q => decide (ptn[q]! ≤ level)) (l := List.range n)
  have h2 : (List.range' first (e - first)).length ≤
      ((List.range n).filter fun q => !decide (ptn[q]! ≤ level)).length := by
    refine List.Nodup.length_le_of_subset List.nodup_range' fun x hx => ?_
    simp only [List.mem_range'_1] at hx
    simp only [List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Nat.not_le]
    exact ⟨by omega, hint x (by omega) (by omega)⟩
  rw [← List.countP_eq_length_filter] at h2
  simp only [List.length_range', List.length_range] at h1 h2
  have e3 : List.countP (fun q => !decide (ptn[q]! ≤ level)) (List.range n) =
      List.countP (fun a => decide ¬(decide (ptn[a]! ≤ level) = true)) (List.range n) := by
    congr 1
  omega

theorem nl_ncb {P : RP} {b : RefineSt P.n} {first e : Nat}
    (hb : b.numcells + P.n ≤ 2 * P.n + bcount b.ptn P.level P.n)
    (hc : IsCell b.ptn P.level first (e + 1 - first)) (hfe : first ≤ e) (hen : e < P.n) :
    b.numcells + (e + 1 - first) ≤ 2 * P.n + 1 := by
  have := nl_bcount hc hfe hen
  omega

/-! ## The invariant -/

/-- The loop's model invariant at turn `i` (`s0` the state after the count phase). -/
structure LInv (P : RP) (len : Nat) (ends : Array Nat) (s0 : RefineSt P.n) (T : Array Nat)
    (i : Nat) (b : RefineSt P.n) : Prop where
  eq : b = nlF P.level T.toList s0 i
  fold : Fold P.level len ends s0 b (T.toList.drop i)
  s0v : s0.Valid P.level
  len : len ≤ P.n
  bud : b.numcells + P.n ≤ 2 * P.n + bcount b.ptn P.level P.n
  le : i ≤ T.size

theorem linv_cons {P : RP} {len : Nat} {ends : Array Nat} {s0 : RefineSt P.n} {T : Array Nat}
    {i : Nat} {b : RefineSt P.n} (h : LInv P len ends s0 T i b) (hi : i < T.size) :
    Fold P.level len ends s0 b (T[i]! :: T.toList.drop (i + 1)) := by
  have e : T.toList.drop i = T[i]! :: T.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp [getElem!_pos T i hi]
  rw [← e]; exact h.fold

/-- The turn's pre-facts. -/
theorem linv_pre {P : RP} {len : Nat} {ends : Array Nat} {s0 : RefineSt P.n} {T : Array Nat}
    {i : Nat} {b : RefineSt P.n} (h : LInv P len ends s0 T i b) (hi : i < T.size) :
    NlPre P b T[i]! := by
  have hF := linv_cons h hi
  obtain ⟨_, hc, hlt, hen, hk⟩ := hF.head
  have hl := h.len
  exact ⟨hF.valid, hc, hlt, hen, fun q h1 h2 => by have := hk q h1 h2; omega,
    nl_qb hF.valid hc (by omega) hen, nl_ncb h.bud hc (by omega) hen⟩

theorem linv_next {P : RP} {len : Nat} {ends : Array Nat} {s0 : RefineSt P.n} {T : Array Nat}
    {i : Nat} {b : RefineSt P.n} (h : LInv P len ends s0 T i b) (hi : i < T.size)
    (hb0 : s0.numcells + P.n ≤ 2 * P.n + bcount s0.ptn P.level P.n) :
    LInv P len ends s0 T (i + 1) (splitCounts P.level T[i]! false b) := by
  have hF := (linv_cons h hi).next h.s0v h.len
  refine ⟨?_, hF, h.s0v, h.len, dist_budget hF.step hb0, by omega⟩
  rw [nlF_succ _ _ _ (by simpa using hi), ← h.eq]
  simp [getElem!_pos T i hi]

theorem linv_end {P : RP} {len : Nat} {ends : Array Nat} {s0 : RefineSt P.n} {T : Array Nat}
    {b : RefineSt P.n} (h : LInv P len ends s0 T T.size b) :
    b = T.toList.foldl (fun t first => splitCounts P.level first false t) s0 := by
  rw [h.eq, nlF, List.take_of_length_le (by simp)]

/-- The invariant at the loop's entry (from `NtMid`'s facts). -/
theorem linv_init {P : RP} {st : RefineSt P.n} {W : Nat → Int} {split : Nat}
    (hv : st.Valid P.level) (hlt : split < P.n) (hst : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (hbud : st.numcells + P.n ≤ 2 * P.n + bcount st.ptn P.level P.n) :
    LInv P ((withScrX st W).cellend[split]! + 1 - split) (withScrX st W).cellend (ntS P st W split)
      (ntT P st W split) 0 (ntS P st W split) := by
  have hv' := withScrX_valid hv W
  have hc := hv'.cell hlt hst
  have hF := Fold.initial P.G hv' split ((withScrX st W).cellend[split]! + 1 - split) hc.1
    (by omega)
  have hs0 : (ntS P st W split).Valid P.level := hF.valid
  exact ⟨by simp [nlF], by simpa using hF, hs0, by omega, hbud, Nat.zero_le _⟩

end Track4.Sp.Fn.RefineSg
