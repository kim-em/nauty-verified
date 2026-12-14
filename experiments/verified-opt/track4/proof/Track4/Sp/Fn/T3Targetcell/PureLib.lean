import NautyVerified.Proofs.Sparse.Bestcell.Cells
import Track4.Sp.Fn.TargetcellSg.JoinsPure

/-!
# `t3s_targetcell`: pure lemmas ported from track 2

Track 2's CompCert-free lemmas about `bestcell_sg`'s joins and its pruned cell loop
(`opt-track2-sg:NautyVerified/Proofs/Sparse/Bestcell/{Cells,Joins,Model,Count}.lean`), which live
there next to (or in) Clight-importing files: the hit pass with a list of the cells hit (`hitL`),
the list pass (`listStep`), `list_joins` (from all-zero hits the two are `joins`), `list_bound`,
`list_fold`, `rowCells_lt`; the pruned argmax `bestAt` with `bestAt_succ`, `bestAt_skip`,
`bestAt_bound`, `bestAt_choose`; and `countAt_le`. Copied verbatim up to names.
-/

namespace Track3.SpTargetcell

open NautyVerified.Proofs.Sparse.Bestcell
open Hex.GraphIso.Nauty.Sparse (Graph)
open Track4.Sp.Fn.TargetcellSg.JP (offLe offLast nbLt degLe)
/-! ## The joins with a list of the cells hit

`bestcell_sg` lists the cells a row hits as it counts them (`hitL`: a cell
joins the list on its first hit) and then visits only the listed cells
(`listStep`). `list_joins`: from all-zero hits this is `joins`. The list is
`dd` of the row's cells (first occurrences, in order), and the second pass
of `joins` reads a cell only at its first occurrence, its hits being cleared
then (`cstep_dd`). -/

/-- `bestcell_sg`'s first pass: count a hit, and list the cell on its first hit. -/
def hitL {n : Nat} (g : Graph n) (nntcell : Array Nat) (s : Array Nat × List Nat) (j : Nat) :
    Array Nat × List Nat :=
  if nntcell[g.neighbor j]! != n then
    (s.1.set! nntcell[g.neighbor j]! (s.1[nntcell[g.neighbor j]!]! + 1),
      if s.1[nntcell[g.neighbor j]!]! = 0 then s.2 ++ [nntcell[g.neighbor j]!] else s.2)
  else s

/-- `bestcell_sg`'s second pass over a listed cell `k`. -/
def listStep (sizes : Array Nat) (s : Array Nat × Nat) (k : Nat) : Array Nat × Nat :=
  (s.1.set! k 0, if s.1[k]! < sizes[k]! then s.2 + 1 else s.2)

/-- `countStep` on a cell. -/
def cstep (sizes : Array Nat) (s : Array Nat × Nat) (k : Nat) : Array Nat × Nat :=
  (s.1.set! k 0, if s.1[k]! > 0 && s.1[k]! < sizes[k]! then s.2 + 1 else s.2)

/-- The first occurrences, in order. -/
def dd : List Nat → List Nat
  | [] => []
  | k :: r => k :: (dd r).filter (fun x => x != k)

/-- The cells (other than `n`) of the edges `R`. -/
def rowCells {n : Nat} (g : Graph n) (nntcell : Array Nat) (R : List Nat) : List Nat :=
  (R.map fun j => nntcell[g.neighbor j]!).filter fun k => k != n

theorem mem_dd : ∀ (l : List Nat) (x : Nat), x ∈ dd l ↔ x ∈ l
  | [], _ => by simp [dd]
  | k :: r, x => by
    simp only [dd, List.mem_cons, List.mem_filter, mem_dd r x, bne_iff_ne, ne_eq]
    by_cases h : x = k <;> simp [h]

theorem nodup_dd : ∀ l : List Nat, (dd l).Nodup
  | [] => List.nodup_nil
  | k :: r => by
    rw [dd, List.nodup_cons]
    refine ⟨by simp [List.mem_filter], ?_⟩
    exact (nodup_dd r).sublist List.filter_sublist

theorem set_self (a : Array Nat) (k v : Nat) (h : a[k]! = v) : a.set! k v = a := by
  apply Array.ext (by rw [size_set])
  intro i h1 h2
  have := get_set a k v i
  rw [getElem!_pos _ i h1, getElem!_pos a i h2] at this
  rw [this]
  split
  · rename_i hk; obtain ⟨rfl, hk⟩ := hk; rw [← h, getElem!_pos a _ hk]
  · rfl

section
variable {n : Nat} (g : Graph n) (nntcell sizes : Array Nat)

theorem hitL_fst : ∀ (R : List Nat) (s : Array Nat × List Nat),
    (R.foldl (hitL g nntcell) s).1 = R.foldl (hitStep g nntcell) s.1
  | [], _ => rfl
  | j :: R, s => by
    simp only [List.foldl_cons]
    rw [hitL_fst R]
    congr 1
    unfold hitL hitStep
    split <;> rfl

theorem hitL_snd : ∀ (R : List Nat) (H : Array Nat) (L : List Nat),
    (∀ k ∈ rowCells g nntcell R, k < H.size) → (∀ k < H.size, (H[k]! = 0 ↔ k ∉ L)) →
    (R.foldl (hitL g nntcell) (H, L)).2 = L ++ (dd (rowCells g nntcell R)).filter (fun x => decide (x ∉ L)) ∧
    (∀ k < H.size, ((R.foldl (hitL g nntcell) (H, L)).1[k]! = 0 ↔ k ∉ (R.foldl (hitL g nntcell) (H, L)).2))
  | [], H, L, _, hi => by simp [rowCells, dd]; exact hi
  | j :: R, H, L, hb, hi => by
    simp only [List.foldl_cons]
    by_cases hv : (nntcell[g.neighbor j]! != n) = true
    · have e1 : rowCells g nntcell (j :: R) = nntcell[g.neighbor j]! :: rowCells g nntcell R := by
        simp [rowCells, List.filter_cons, hv]
      obtain ⟨k, hk⟩ : ∃ k, k = nntcell[g.neighbor j]! := ⟨_, rfl⟩
      rw [← hk] at e1 hv
      have hkb : k < H.size := hb k (by rw [e1]; exact .head _)
      have hb' : ∀ k' ∈ rowCells g nntcell R, k' < H.size := fun k' h => hb k' (by rw [e1]; exact .tail _ h)
      have es : hitL g nntcell (H, L) j =
          (H.set! k (H[k]! + 1), if H[k]! = 0 then L ++ [k] else L) := by
        simp only [hitL, ← hk, hv, ite_true]
      rw [es, e1, dd]
      by_cases h0 : H[k]! = 0
      · rw [ite_eq_left h0]
        have hkL : k ∉ L := (hi k hkb).1 h0
        obtain ⟨a, b⟩ := hitL_snd R (H.set! k (H[k]! + 1)) (L ++ [k]) (by rw [size_set]; exact hb') (fun k' hk' => by
          rw [size_set] at hk'
          rw [get_set]
          by_cases hkk : k = k'
          · subst hkk; simp [hk']
          · rw [ite_eq_right (fun h => hkk h.1), hi k' hk']; simp [Ne.symm hkk])
        refine ⟨?_, by rw [size_set] at b; exact b⟩
        rw [a, List.filter_cons, ite_eq_left (by simpa using hkL), List.append_assoc, List.singleton_append,
          List.filter_filter]
        congr 2
        apply List.filter_congr
        intro x _
        by_cases hx : x = k <;> simp [hx]
      · rw [ite_eq_right h0]
        have hkL : k ∈ L := Classical.byContradiction fun h => h0 ((hi k hkb).2 h)
        obtain ⟨a, b⟩ := hitL_snd R (H.set! k (H[k]! + 1)) L (by rw [size_set]; exact hb') (fun k' hk' => by
          rw [size_set] at hk'
          rw [get_set]
          by_cases hkk : k = k'
          · subst hkk; rw [ite_eq_left ⟨rfl, hk'⟩]; simp [hkL]
          · rw [ite_eq_right (fun h => hkk h.1), hi k' hk'])
        refine ⟨?_, by rw [size_set] at b; exact b⟩
        rw [a, List.filter_cons, ite_eq_right (by simpa using hkL), List.filter_filter]
        congr 1
        apply List.filter_congr
        intro x _
        by_cases hx : x = k
        · subst hx; simp [hkL]
        · simp [hx]
    · have e1 : rowCells g nntcell (j :: R) = rowCells g nntcell R := by
        simp only [rowCells, List.map_cons, List.filter_cons]
        rw [ite_eq_right hv]
      have es : hitL g nntcell (H, L) j = (H, L) := by
        simp only [hitL, hv, Bool.false_eq_true, ite_false]
      rw [es, e1]
      exact hitL_snd R H L (fun k h => hb k (by rw [e1]; exact h)) hi

theorem count_cells : ∀ (R : List Nat) (s : Array Nat × Nat),
    R.foldl (countStep g nntcell sizes) s = (rowCells g nntcell R).foldl (cstep sizes) s
  | [], _ => rfl
  | j :: R, s => by
    simp only [List.foldl_cons, rowCells, List.map_cons, List.filter_cons]
    by_cases hv : (nntcell[g.neighbor j]! != n) = true
    · rw [ite_eq_left hv, List.foldl_cons, count_cells R]
      simp only [countStep, hv, ite_true, cstep]
      rfl
    · rw [ite_eq_right hv, count_cells R]
      simp only [countStep, hv, Bool.false_eq_true, ite_false]
      rfl

theorem cstep_dd : ∀ (ks : List Nat) (A : Array Nat) (c : Nat) (Z : List Nat),
    (∀ k ∈ ks, k ∈ Z ∨ 0 < A[k]!) → (∀ z ∈ Z, A[z]! = 0) →
    ks.foldl (cstep sizes) (A, c) = ((dd ks).filter (fun x => decide (x ∉ Z))).foldl (listStep sizes) (A, c)
  | [], _, _, _, _, _ => rfl
  | k :: r, A, c, Z, hp, hz => by
    rw [List.foldl_cons, dd, List.filter_cons]
    by_cases hkZ : k ∈ Z
    · have h0 := hz k hkZ
      have e : cstep sizes (A, c) k = (A, c) := by
        simp only [cstep, h0, gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_and,
          Bool.false_eq_true, ite_false, set_self A k 0 h0]
      rw [e, ite_eq_right (by simpa using hkZ), List.filter_filter]
      rw [cstep_dd r A c Z (fun k' h => hp k' (.tail _ h)) hz]
      congr 2
      funext x
      by_cases hx : x = k
      · subst hx; simp [hkZ]
      · simp [hx]
    · have hpos : 0 < A[k]! := (hp k (.head _)).resolve_left hkZ
      have hkb : k < A.size := by
        refine Classical.byContradiction fun hn => ?_
        rw [getElem!_neg A k hn] at hpos; exact Nat.lt_irrefl _ hpos
      have e : cstep sizes (A, c) k = listStep sizes (A, c) k := by
        simp only [cstep, listStep, hpos, gt_iff_lt, decide_true, Bool.true_and]
        by_cases hs : A[k]! < sizes[k]! <;> simp [hs]
      rw [e, ite_eq_left (by simpa using hkZ), List.foldl_cons, List.filter_filter]
      rw [cstep_dd r _ _ (k :: Z) (fun k' h => ?_) (fun z hzm => ?_)]
      · congr 2
        funext x
        by_cases hx : x = k
        · subst hx; simp
        · simp [hx]
      · by_cases hk' : k' = k
        · exact .inl (hk' ▸ .head _)
        · rcases hp k' (.tail _ h) with h1 | h1
          · exact .inl (.tail _ h1)
          · right; simp only [listStep]; rw [get_set, ite_eq_right (fun e => hk' e.1.symm)]; exact h1
      · simp only [listStep]
        rw [get_set]
        split
        · rfl
        · rename_i hne
          rcases List.mem_cons.1 hzm with rfl | h1
          · exact absurd ⟨rfl, hkb⟩ hne
          · exact hz z h1

/-- The hit pass with a list, then the list pass, from all-zero hits: the
list is the row's cells' first occurrences, the hits are `joins`'s first pass
and the list pass ends where `joins` does. -/
theorem list_joins {H : Array Nat} (hz : ∀ k : Nat, H[k]! = 0) (R : List Nat)
    (hb : ∀ k ∈ rowCells g nntcell R, k < H.size) :
    (R.foldl (hitL g nntcell) (H, [])).1 = R.foldl (hitStep g nntcell) H ∧
    (R.foldl (hitL g nntcell) (H, [])).2 = dd (rowCells g nntcell R) ∧
    (R.foldl (hitL g nntcell) (H, [])).2.foldl (listStep sizes) ((R.foldl (hitL g nntcell) (H, [])).1, 0) =
      R.foldl (countStep g nntcell sizes) (R.foldl (hitStep g nntcell) H, 0) := by
  have h1 := hitL_fst g nntcell R (H, [])
  obtain ⟨a, b⟩ := hitL_snd g nntcell R H [] hb (fun k _ => by simp [hz k])
  have a' : (R.foldl (hitL g nntcell) (H, [])).2 = dd (rowCells g nntcell R) := by
    rw [a, List.nil_append]
    exact List.filter_eq_self.2 (fun x _ => by simp)
  refine ⟨h1, a', ?_⟩
  rw [count_cells, cstep_dd sizes _ _ 0 [] (fun k hk => .inr ?_) (fun z h => absurd h (by simp)),
    a', List.filter_eq_self.2 (fun x _ => by simp), h1]
  have hkb := hb k hk
  have hm : k ∈ (R.foldl (hitL g nntcell) (H, [])).2 := by rw [a', mem_dd]; exact hk
  have hb' := b k hkb
  simp only at h1
  rw [h1] at hb'
  exact Nat.pos_of_ne_zero fun h0 => hb'.1 h0 hm

/-- The listed cells are distinct and in range, so at most `H.size` of them. -/
theorem list_bound {H : Array Nat} (hz : ∀ k : Nat, H[k]! = 0) (R : List Nat)
    (hb : ∀ k ∈ rowCells g nntcell R, k < H.size) :
    (∀ x ∈ (R.foldl (hitL g nntcell) (H, [])).2, x < H.size) ∧
    (R.foldl (hitL g nntcell) (H, [])).2.Nodup ∧
    (R.foldl (hitL g nntcell) (H, [])).2.length ≤ H.size := by
  obtain ⟨-, a, -⟩ := list_joins g nntcell #[] hz R hb
  have hm : ∀ x ∈ (R.foldl (hitL g nntcell) (H, [])).2, x < H.size := fun x hx => by
    rw [a, mem_dd] at hx; exact hb x hx
  have hn : (R.foldl (hitL g nntcell) (H, [])).2.Nodup := by rw [a]; exact nodup_dd _
  refine ⟨hm, hn, ?_⟩
  have := hn.length_le_of_subset (l₂ := List.range H.size) (fun x hx => List.mem_range.2 (hm x hx))
  simpa using this

end

section
variable {n : Nat} {G : Hex.SparseGraph n} {lab : Array Nat}

theorem get_concat (l : List Nat) (x t : Nat) :
    (l ++ [x])[t]! = if t < l.length then l[t]! else if t = l.length then x else 0 := by
  by_cases h1 : t < l.length
  · rw [ite_eq_left h1, getElem!_pos (l ++ [x]) t (by simp; omega), getElem!_pos l t h1,
      List.getElem_append_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : t = l.length
    · subst h2; rw [ite_eq_left rfl, getElem!_pos (l ++ [x]) _ (by simp)]; simp
    · rw [ite_eq_right h2, getElem!_neg (l ++ [x]) t (by simp; omega)]; rfl

theorem list_fold (sizes : Array Nat) : ∀ (L : List Nat) (A : Array Nat) (c : Nat),
    (L.foldl (listStep sizes) (A, c)).1.size = A.size ∧
    (∀ k : Nat, (L.foldl (listStep sizes) (A, c)).1[k]! ≤ A[k]!) ∧
    (L.foldl (listStep sizes) (A, c)).2 ≤ c + L.length
  | [], A, c => ⟨rfl, fun _ => Nat.le_refl _, by simp⟩
  | x :: L, A, c => by
    rw [List.foldl_cons, List.length_cons]
    have e : listStep sizes (A, c) x = (A.set! x 0, if A[x]! < sizes[x]! then c + 1 else c) := rfl
    rw [e]
    have hc' : (if A[x]! < sizes[x]! then c + 1 else c) ≤ c + 1 := by split <;> omega
    generalize (if A[x]! < sizes[x]! then c + 1 else c) = c' at hc' ⊢
    obtain ⟨h1, h2, h3⟩ := list_fold sizes L (A.set! x 0) c'
    refine ⟨by rw [h1, size_set], fun k => ?_, by omega⟩
    have := h2 k; rw [get_set] at this; split at this <;> omega

theorem rowCells_lt {c : Cells} (hgood : Good n lab c) {VI p : Nat} (hp : VI + p ≤ G.neighbors.size) :
    ∀ k ∈ rowCells (Graph.ofGraph G) c.nntcell (List.range' VI p), k < c.starts.size := by
  intro k hk
  simp only [rowCells, List.mem_filter, List.mem_map, List.mem_range'_1, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨j, hj, rfl⟩, hkn⟩ := hk
  rcases hgood.idx _ (nbLt G (show j < G.neighbors.size by omega)) with h1 | h1
  · exact absurd h1 hkn
  · exact h1

/-- The final loop's state after cells `1 .. q-1`. -/
def argAt (cnt : Nat → Nat) (q : Nat) : Nat × Nat :=
  (List.range' 1 (q - 1)).foldl (argStep cnt) (0, cnt 0)

theorem argAt_succ (cnt : Nat → Nat) {q : Nat} (hq : 1 ≤ q) :
    argAt cnt (q + 1) = argStep cnt (argAt cnt q) q := by
  simp only [argAt]
  rw [show q + 1 - 1 = (q - 1) + 1 by omega, List.range'_1_concat, List.foldl_append, List.foldl_cons,
    List.foldl_nil, show 1 + (q - 1) = q by omega]

theorem argAt_spec (cnt : Nat → Nat) : ∀ q, 1 ≤ q → (argAt cnt q).1 < q ∧
    (argAt cnt q).2 = cnt (argAt cnt q).1
  | 0, h => absurd h (by omega)
  | 1, _ => ⟨by simp [argAt], by simp [argAt]⟩
  | q + 2, _ => by
    rw [argAt_succ cnt (by omega)]
    obtain ⟨h1, h2⟩ := argAt_spec cnt (q + 1) (by omega)
    simp only [argStep]
    split
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, h2⟩

/-! ## The pruned loop

`bestcell_sg` starts from `j = 0, maxcnt = -1` and, at cell `i`, skips the
count when `d[k] <= maxcnt` and stops once `maxcnt >= nnt`. `bestAt q` is the
state `(j, maxcnt)` before cell `q` of the full loop; a count of at most
`maxcnt` leaves it unchanged (`bestAt_succ`), so cells whose count is bounded
by `maxcnt` can be skipped (`bestAt_skip`). -/

/-- `(j, maxcnt)` before cell `q`: `(0, -1)`, then `argAt`. -/
def bestAt (cnt : Nat → Nat) (q : Nat) : Nat × Int :=
  if q = 0 then (0, -1) else ((argAt cnt q).1, ((argAt cnt q).2 : Int))

theorem bestAt_succ (cnt : Nat → Nat) (q : Nat) :
    bestAt cnt (q + 1) =
      if (bestAt cnt q).2 < (cnt q : Int) then (q, (cnt q : Int)) else bestAt cnt q := by
  by_cases hq : q = 0
  · subst hq
    simp [bestAt, argAt]
    omega
  · simp only [bestAt, hq, ite_false, Nat.add_one_ne_zero]
    rw [argAt_succ cnt (by omega)]
    simp only [argStep, gt_iff_lt, Int.ofNat_lt]
    split <;> rfl

theorem bestAt_skip (cnt : Nat → Nat) (q : Nat) :
    ∀ r, q ≤ r → (∀ i, q ≤ i → i < r → (cnt i : Int) ≤ (bestAt cnt q).2) →
      bestAt cnt r = bestAt cnt q
  | 0, h, _ => by rw [show q = 0 by omega]
  | r + 1, h, hb => by
    by_cases hr : q = r + 1
    · rw [hr]
    have ih := bestAt_skip cnt q r (by omega) fun i h1 h2 => hb i h1 (by omega)
    rw [bestAt_succ, ih, ite_eq_right_iff.2 fun h' => absurd (hb r (by omega) (by omega)) (by omega)]

theorem bestAt_bound (cnt : Nat → Nat) (q : Nat) :
    (q = 0 ∧ bestAt cnt q = (0, -1)) ∨
      (0 < q ∧ (bestAt cnt q).1 < q ∧ (bestAt cnt q).2 = (cnt (bestAt cnt q).1 : Int)) := by
  by_cases hq : q = 0
  · exact .inl ⟨hq, by simp [bestAt, hq]⟩
  · obtain ⟨h1, h2⟩ := argAt_spec cnt q (by omega)
    refine .inr ⟨by omega, ?_, ?_⟩ <;> simp only [bestAt, hq, ite_false]
    · exact h1
    · rw [h2]

/-- After all `K ≥ 1` cells, `bestAt` is `choose`'s index. -/
theorem bestAt_choose {n : Nat} (g : Graph n) (lab : Array Nat) (c : Cells) (hK : 0 < c.starts.size) :
    (choose g lab c).2.1 = (bestAt (countAt g lab c) c.starts.size).1 := by
  simp only [choose, bestAt, show c.starts.size ≠ 0 by omega, ite_false]
  rw [choose_arg g lab c _ hK]
  rfl


/-- A cell's count is at most its first vertex's degree and at most the number of cells. -/
theorem countAt_le {c : Cells} (hgood : Good n lab c) (hls : ∀ j < n, lab[j]! < n) {q : Nat}
    (hq : q < c.starts.size) :
    countAt (Graph.ofGraph G) lab c q ≤ (Graph.ofGraph G).degree lab[c.starts[q]!]! ∧
      countAt (Graph.ofGraph G) lab c q ≤ c.starts.size := by
  let g := Graph.ofGraph G
  let P := ((List.range q).foldl (pick g lab c) (Array.replicate c.starts.size 0, 0, 0)).1
  obtain ⟨hPs, hPz⟩ : Zero c.starts.size P := zero_pick g lab c _ _ (zero_init _)
  have hu := hls _ (hgood.startLt q hq)
  obtain ⟨u, hu''⟩ : ∃ u, u = lab[c.starts[q]!]! := ⟨_, rfl⟩
  rw [← hu''] at hu ⊢
  have hlast := offLast G (show u + 1 ≤ n by omega)
  have hmono := offLe G (show u ≤ u + 1 by omega) (show u + 1 ≤ n by omega)
  have hVD : g.offsets[u]! + g.degree u ≤ G.neighbors.size := by
    show (Graph.ofGraph G).offsets[u]! + ((Graph.ofGraph G).offsets[u + 1]! -
      (Graph.ofGraph G).offsets[u]!) ≤ G.neighbors.size
    omega
  let R := List.range' g.offsets[u]! (g.degree u)
  have hRb : ∀ k ∈ rowCells g c.nntcell R, k < P.size := fun k hk => by
    rw [hPs]; exact rowCells_lt hgood hVD k hk
  obtain ⟨-, -, hL3⟩ := list_joins g c.nntcell c.sizes hPz R hRb
  obtain ⟨-, -, hLn⟩ := list_bound g c.nntcell hPz R hRb
  have hJ := (joins_zero g c.nntcell c.sizes (h := P) hPz u).2.2
  have eC : countAt g lab c q = (joins g c.nntcell c.sizes P u).2 := by rw [hu'']; rfl
  have eJ : joins g c.nntcell c.sizes P u = R.foldl (countStep g c.nntcell c.sizes)
      (R.foldl (hitStep g c.nntcell) P, 0) := rfl
  rw [eJ] at hJ eC
  refine ⟨?_, ?_⟩
  · rw [eC]; simp only [row, List.length_range'] at hJ; exact hJ
  · rw [eC, ← hL3]
    have := (list_fold c.sizes (R.foldl (hitL g c.nntcell) (P, [])).2
      (R.foldl (hitL g c.nntcell) (P, [])).1 0).2.2
    rw [hPs] at hLn
    omega

end

end Track3.SpTargetcell
