import Track4.Sp.Fn.RefineSg.Iface
import NautyVerified.Proofs.Sparse.Refine.Trivial.Model

/-!
# `refine_sg`'s trivial pass: model facts

The pass runs `splitSingleton` on `withScrX st w3` (marks, vmarks, stamp zero), so its stamp is
`1`. `scanAt` is the neighbour scan (`markScan`) after `k` edges; `ScanP` its pure invariant
(touched starts distinct, below `n`, marked).
-/

namespace Track4.Sp.Fn.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

/-- `Rep` sees only the fields `withScrX` keeps. -/
theorem rep_scr {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (w : Nat → Int) :
    Rep P V (withScrX st w) :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

theorem getElem!_replicate0 {n i : Nat} : (Array.replicate n 0)[i]! = 0 := by
  by_cases h : i < n
  · rw [getElem!_pos _ i (by simp; omega)]; simp
  · rw [getElem!_neg _ i (by simp; omega)]; rfl

/-- The scratch `withScrX` installs is bounded. -/
theorem valid_scr {n level : Nat} {st : RefineSt n} (h : st.Valid level) (w : Nat → Int) :
    (withScrX st w).Valid level :=
  ⟨h.lab, h.size, h.closed, h.index,
    ⟨h.scratch.starts_size, h.scratch.ends_size, by simp [withScrX, RefineSt.toScratch],
      by simp [withScrX, RefineSt.toScratch], by simp [withScrX, RefineSt.toScratch],
      fun i _ => by simp only [withScrX, RefineSt.toScratch]; rw [getElem!_replicate0]; exact Nat.le_refl 0,
      fun i _ => by simp only [withScrX, RefineSt.toScratch]; rw [getElem!_replicate0]; exact Nat.le_refl 0⟩,
    h.queue⟩

theorem set!_get {a : Array Nat} {i c v : Nat} (hi : i < a.size) :
    (a.set! i c)[v]! = if v = i then c else a[v]! := by
  by_cases h : v = i
  · subst h
    rw [if_pos rfl, getElem!_pos (a.set! v c) v (by simp; omega)]
    simp
  · rw [if_neg h]
    by_cases hv : v < a.size
    · rw [getElem!_pos (a.set! i c) v (by simp; omega), getElem!_pos a v hv]
      simp only [Array.set!]; exact Array.getElem_setIfInBounds_ne hv (Ne.symm h)
    · rw [getElem!_neg (a.set! i c) v (by simp; omega), getElem!_neg a v hv]

theorem push_get {q : Array Nat} {x i : Nat} (hi : i ≤ q.size) :
    (q.push x)[i]! = if i = q.size then x else q[i]! := by
  by_cases h : i = q.size
  · subst h; simp
  · have : i < q.size := by omega
    rw [if_neg h, getElem!_pos (q.push x) i (by simp; omega), getElem!_pos q i this,
      Array.getElem_push_lt this]

/-! ## The neighbour scan -/

variable {n : Nat}

/-- The scan after `k` edges from `off`, stamp `1`, fresh marks. -/
def scanAt (g : Graph n) (starts : Array Nat) (off k : Nat) :
    Array Nat × Array Nat × Array Nat :=
  (List.range' off k).foldl (markStep g starts 1) (Array.replicate n 0, #[], Array.replicate n 0)

theorem scanAt_zero (g : Graph n) (starts : Array Nat) (off : Nat) :
    scanAt g starts off 0 = (Array.replicate n 0, #[], Array.replicate n 0) := rfl

theorem scanAt_succ (g : Graph n) (starts : Array Nat) (off k : Nat) :
    scanAt g starts off (k + 1) = markStep g starts 1 (scanAt g starts off k) (off + k) := by
  simp only [scanAt, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul]

/-- The whole scan is `markScan` on the fresh scratch. -/
theorem scanAt_full (g : Graph n) (st : RefineSt n) (w : Nat → Int) (vertex : Nat) :
    markScan g (withScrX st w).cellstart (withScrX st w).marks (withScrX st w).vmarks
        ((withScrX st w).stamp + 1) vertex =
      scanAt g st.cellstart g.offsets[vertex]! (g.offsets[vertex + 1]! - g.offsets[vertex]!) := rfl

/-- The scan's pure invariant. -/
structure ScanP (n : Nat) (r : Array Nat × Array Nat × Array Nat) : Prop where
  s1 : r.1.size = n
  s3 : r.2.2.size = n
  nd : r.2.1.toList.Nodup
  lt : ∀ x ∈ r.2.1.toList, x < n
  mkd : ∀ x ∈ r.2.1.toList, r.1[x]! = 1

theorem scanP_zero : ScanP n (Array.replicate n 0, #[], Array.replicate n 0) :=
  ⟨by simp, by simp, List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem ScanP.size_le {r : Array Nat × Array Nat × Array Nat} (h : ScanP n r) :
    r.2.1.size ≤ n := by
  have hs := List.Nodup.length_le_of_subset h.nd (l₂ := List.range n)
    fun x hx => List.mem_range.2 (h.lt x hx)
  simpa using hs

theorem scanP_step {g : Graph n} {starts : Array Nat} {r : Array Nat × Array Nat × Array Nat}
    (h : ScanP n r) {e : Nat} (hj : g.neighbor e < n) (hk : starts[g.neighbor e]! ≤ n) :
    ScanP n (markStep g starts 1 r e) := by
  unfold markStep
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    have hkn : starts[g.neighbor e]! < n := by omega
    have hnot : starts[g.neighbor e]! ∉ r.2.1.toList := fun hm => hc.2 (h.mkd _ hm)
    refine ⟨by simp [h.s1], by simp [h.s3], ?_, ?_, ?_⟩
    · simp only [Array.toList_push]
      rw [List.nodup_append]
      refine ⟨h.nd, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun e => hnot (e ▸ ha)
    · intro x hx
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.lt x hx
      · exact hkn
    · intro x hx
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rw [set!_get (by rw [h.s1]; exact hkn)]
      split
      · rfl
      · rcases hx with hx | rfl
        · exact h.mkd x hx
        · contradiction
  · exact ⟨h.s1, by simp [h.s3], h.nd, h.lt, h.mkd⟩

/-! ## One touched cell (`cellT`) as the C runs it -/

open Hex.GraphIso.Nauty (IsCell)

theorem mash_lt (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 32768 := by
  unfold Hex.GraphIso.Nauty.mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The partition after `q` positions of the cell at `first`. -/
abbrev partAt (vm : Array Nat) (stamp first : Nat) (lab : Array Nat) (q : Nat) :
    Array Nat × Nat × Array Nat :=
  (List.range' first q).foldl (partStep vm stamp) (lab, first, #[])

theorem partAt_succ (vm : Array Nat) (stamp first : Nat) (lab : Array Nat) (q : Nat) :
    partAt vm stamp first lab (q + 1) = partStep vm stamp (partAt vm stamp first lab q) (first + q) := by
  simp only [partAt, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul]

/-- The reverse write-back after `q` touched vertices. -/
abbrev revAt (v2 : Nat) (hit lab starts : Array Nat) (q : Nat) : Array Nat × Array Nat × Nat :=
  (List.range' 0 q).foldl (revStep v2 hit) (lab, starts, v2)

theorem revAt_succ (v2 : Nat) (hit lab starts : Array Nat) (q : Nat) :
    revAt v2 hit lab starts (q + 1) = revStep v2 hit (revAt v2 hit lab starts q) q := by
  simp only [revAt, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.one_mul, Nat.zero_add]

/-- The bookkeeping after a touched cell's partition and write-back, from the state `u`
holding the new labels and cell starts. -/
def fixRes (level first v2 v3 : Nat) (u : RefineSt n) : RefineSt n :=
  if (v2 != v3 && v2 != first) = true then
    let st1 := if (v2 == first + 1) = true then u.cellstart.set! u.lab[first]! n else u.cellstart
    let st2 := if (v3 == v2 + 1) = true then st1.set! u.lab[v2]! n else st1
    let u5 := ({ u with
      numcells := u.numcells + 1, ptn := u.ptn.set! (v2 - 1) level
      cellend := (u.cellend.set! first (v2 - 1)).set! v2 (v3 - 1), cellstart := st2 } :
        RefineSt n).hash v2
    if (decide (v2 - first ≤ v3 - v2) && !u.active.mem first) = true then u5.push first
    else u5.push v2
  else u

/-- The state after a touched cell's partition and write-back. -/
abbrev midSt (stamp first : Nat) (s : RefineSt n) : RefineSt n :=
  let p := partAt s.vmarks stamp first s.lab (s.cellend[first]! + 1 - first)
  let r := revAt p.2.1 p.2.2 p.1 s.cellstart p.2.2.size
  { s with
    lab := r.1, cellstart := r.2.1
    longcode := Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash s.longcode first) p.2.2.size }

theorem ite_pure_eq {β : Type} {b : Bool} {A B A' B' : β} (h1 : A = A') (h2 : B = B') :
    (if b = true then (pure A : Id β) else pure B) = (if b = true then A' else B') := by
  subst h1 h2; split <;> rfl

theorem cellT_fix (level stamp first : Nat) (s : RefineSt n) :
    cellT level stamp first s =
      fixRes level first (partAt s.vmarks stamp first s.lab (s.cellend[first]! + 1 - first)).2.1
        (revAt (partAt s.vmarks stamp first s.lab (s.cellend[first]! + 1 - first)).2.1
          (partAt s.vmarks stamp first s.lab (s.cellend[first]! + 1 - first)).2.2
          (partAt s.vmarks stamp first s.lab (s.cellend[first]! + 1 - first)).1 s.cellstart
          (partAt s.vmarks stamp first s.lab (s.cellend[first]! + 1 - first)).2.2.size).2.2
        (midSt stamp first s) := by
  unfold cellT fixRes
  simp only [Id.run, RefineSt.hash, RefineSt.push, partAt, revAt]
  split
  · rename_i h1
    simp only [h1, ite_true]
    split
    · rename_i h2
      simp only [h2, ite_true]
      split
      · rename_i h3
        simp only [h3, ite_true]
        exact ite_pure_eq rfl rfl
      · rename_i h3
        simp only [h3, Bool.false_eq_true, ite_false]
        exact ite_pure_eq rfl rfl
    · rename_i h2
      simp only [h2, Bool.false_eq_true, ite_false]
      split
      · rename_i h3
        simp only [h3, ite_true]
        exact ite_pure_eq rfl rfl
      · rename_i h3
        simp only [h3, Bool.false_eq_true, ite_false]
        exact ite_pure_eq rfl rfl
  · rename_i h1
    simp only [h1, Bool.false_eq_true, ite_false]
    rfl

theorem fixRes_true (level first v2 v3 : Nat) (u : RefineSt n) (h : (v2 != v3 && v2 != first) = true) :
    fixRes level first v2 v3 u =
      let st1 := if (v2 == first + 1) = true then u.cellstart.set! u.lab[first]! n else u.cellstart
      let st2 := if (v3 == v2 + 1) = true then st1.set! u.lab[v2]! n else st1
      let u5 := ({ u with
        numcells := u.numcells + 1, ptn := u.ptn.set! (v2 - 1) level
        cellend := (u.cellend.set! first (v2 - 1)).set! v2 (v3 - 1), cellstart := st2 } :
          RefineSt n).hash v2
      if (decide (v2 - first ≤ v3 - v2) && !u.active.mem first) = true then u5.push first
      else u5.push v2 := by
  unfold fixRes; rw [if_pos h]

/-- What one touched cell keeps and changes. -/
theorem cellT_props (level stamp first : Nat) (s : RefineSt n) :
    (cellT level stamp first s).vmarks = s.vmarks ∧
      s.queue.size ≤ (cellT level stamp first s).queue.size ∧
      s.numcells ≤ (cellT level stamp first s).numcells ∧
      (cellT level stamp first s).longcode < 32768 := by
  rw [cellT_fix]
  generalize partAt s.vmarks stamp first s.lab (s.cellend[first]! + 1 - first) = p
  by_cases h : (p.2.1 != (revAt p.2.1 p.2.2 p.1 s.cellstart p.2.2.size).2.2 && p.2.1 != first) = true
  · rw [fixRes_true _ _ _ _ _ h]
    dsimp only
    repeat' split
    all_goals simp [RefineSt.push, RefineSt.hash, mash_lt]
  · unfold fixRes
    rw [if_neg h]
    exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, mash_lt _ _⟩

/-- The touched-cell fold. -/
abbrev cellFold (level stamp : Nat) (l : List Nat) (t : RefineSt n) : RefineSt n :=
  l.foldl (fun t first => cellT level stamp first t) t

theorem cellFold_props (level stamp : Nat) : ∀ (l : List Nat) (t : RefineSt n),
    t.longcode < 2 ^ 62 →
    (cellFold level stamp l t).vmarks = t.vmarks ∧
      t.queue.size ≤ (cellFold level stamp l t).queue.size ∧
      t.numcells ≤ (cellFold level stamp l t).numcells ∧
      (cellFold level stamp l t).longcode < 2 ^ 62
  | [], _, h => ⟨rfl, Nat.le_refl _, Nat.le_refl _, h⟩
  | a :: l, t, h => by
    have h1 := cellT_props level stamp a t
    have h2 := cellFold_props level stamp l (cellT level stamp a t) (by omega)
    simp only [cellFold, List.foldl_cons] at h2 ⊢
    exact ⟨h2.1.trans h1.1, by omega, by omega, h2.2.2.2⟩

theorem cellFold_take (level stamp : Nat) (l : List Nat) (t : RefineSt n) {q : Nat}
    (hq : q < l.length) :
    cellFold level stamp (l.take (q + 1)) t =
      cellT level stamp l[q] (cellFold level stamp (l.take q) t) := by
  simp only [cellFold, List.take_add_one, List.getElem?_eq_getElem hq, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem cellFold_drop (level stamp : Nat) (l : List Nat) (t : RefineSt n) (q : Nat) :
    cellFold level stamp l t =
      cellFold level stamp (l.drop q) (cellFold level stamp (l.take q) t) := by
  have h : cellFold level stamp l t = cellFold level stamp (l.take q ++ l.drop q) t := by
    rw [List.take_append_drop]
  rw [h]
  simp only [cellFold, List.foldl_append]

/-- What the fold keeps after `q` cells. -/
def TraceInv (level : Nat) (l : List Nat) (init : RefineSt n) (q : Nat) (t : RefineSt n) : Prop :=
  t.lab.toList.Perm (List.range n) ∧ t.ptn.size = n ∧
    Hex.GraphIso.Nauty.Sparse.Index.Valid n t.lab t.ptn level t.cellstart t.cellend ∧
    ∀ a ∈ l.drop q, IsCell t.ptn level a (init.cellend[a]! + 1 - a)

/-- HexGraphIso's touched-cell trace, along the fold. -/
theorem cellFold_trace (level stamp : Nat) (l : List Nat) (init : RefineSt n) (hn : l.Nodup)
    (hp : init.lab.toList.Perm (List.range n)) (hs : init.ptn.size = n)
    (hi : Hex.GraphIso.Nauty.Sparse.Index.Valid n init.lab init.ptn level init.cellstart
      init.cellend)
    (hc : ∀ a ∈ l, IsCell init.ptn level a (init.cellend[a]! + 1 - a) ∧ a < init.cellend[a]! ∧
      init.cellend[a]! < n) :
    ∀ q, q ≤ l.length → TraceInv level l init q (cellFold level stamp (l.take q) init)
  | 0, _ => ⟨hp, hs, hi, fun a ha => (hc a (by simpa using ha)).1⟩
  | q + 1, hq => by
    obtain ⟨h1, h2, h3, h4⟩ := cellFold_trace level stamp l init hn hp hs hi hc q (by omega)
    rw [cellFold_take _ _ _ _ (by omega)]
    generalize hu : cellFold level stamp (l.take q) init = u at h1 h2 h3 h4
    have hmem : l[q] ∈ l.drop q := by
      rw [List.drop_eq_getElem_cons (i := q) (by omega)]; exact List.mem_cons_self ..
    have hcur := h4 _ hmem
    have hci := hc _ (List.getElem_mem (l := l) (n := q) (by omega))
    have he := h3.ends_eq l[q] (init.cellend[l[q]]! + 1 - l[q]) hcur (by have := hci.2.2; omega)
      (by have := hci.2.2; omega)
    have heq : u.cellend[l[q]]! = init.cellend[l[q]]! := by omega
    have hcell : IsCell u.ptn level l[q] (u.cellend[l[q]]! + 1 - l[q]) := by rw [heq]; exact hcur
    have hbody := Hex.GraphIso.Nauty.Sparse.binary_step level l[q] stamp u (by omega)
      (by have := h1.length_eq; simp at this; omega) h3.starts_size
      (fun v hv => List.mem_range.mp (h1.mem_iff.mp hv))
    have hbody' : Hex.GraphIso.Nauty.Sparse.Binary.Cell level l[q] (u.cellend[l[q]]! + 1)
        (fun v => u.vmarks[v]! == stamp) u (cellT level stamp l[q] u) := by
      rw [← NautyVerified.Proofs.Sparse.Refine.Trivial.cellT_eq]; exact hbody
    have hv := hbody'.valid h1 h2 h3 (by simpa using hcell) (by omega)
    refine ⟨hv.1, hv.2.1, hv.2.2, fun a ha => ?_⟩
    have ha' : a ∈ l.drop q := by
      rw [List.drop_eq_getElem_cons (i := q) (by omega)]; exact List.mem_cons_of_mem _ ha
    have hne : a ≠ l[q] := by
      intro e
      have hd : (l.drop q).Nodup := List.Nodup.sublist (List.drop_sublist q l) hn
      rw [List.drop_eq_getElem_cons (i := q) (by omega)] at hd
      exact (List.nodup_cons.mp hd).1 (e ▸ ha)
    exact hbody'.preserve (by simpa using hcell) (h4 a ha') hne

theorem sortCells_size (X : Array Nat) : (sortCells X).size = X.size := by
  have := (Hex.GraphIso.Nauty.Sparse.sortCells_perm X).length_eq
  simpa using this

theorem sortCells_small {X : Array Nat} (h : X.size ≤ 1) : sortCells X = X := by
  rw [Hex.GraphIso.Nauty.Sparse.sortCells_eq_fast]
  unfold Hex.GraphIso.Nauty.Sparse.sortCellsFast
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h0 <;> simp [h0]

/-- HexGraphIso's `mark_neighbors` for the scan: the sorted touched starts are distinct
nontrivial cells of the partition. -/
theorem scan_cells {G : Hex.SparseGraph n} {level : Nat} {s : RefineSt n} (hv : s.Valid level)
    {split : Nat} (hsp : split < n) :
    let r := markScan (.ofGraph G) s.cellstart s.marks s.vmarks (s.stamp + 1) s.lab[split]!
    (sortCells r.2.1).toList.Nodup ∧
      ∀ a ∈ (sortCells r.2.1).toList,
        IsCell s.ptn level a (s.cellend[a]! + 1 - a) ∧ a < s.cellend[a]! ∧ s.cellend[a]! < n := by
  have hlq := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hsp
  have hmark := Hex.GraphIso.Nauty.Sparse.mark_neighbors G ⟨s.lab[split]!, hlq⟩ s.lab s.ptn
    s.cellstart s.cellend s.marks s.vmarks level s.stamp hv.lab hv.size hv.closed hv.index
    ⟨hv.scratch.marks_size, hv.scratch.marks_le⟩ ⟨hv.scratch.vmarks_size, hv.scratch.vmarks_le⟩
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, NautyVerified.Proofs.Sparse.Refine.Trivial.mark_loop] at hmark
  exact ⟨hmark.1.nodup, hmark.2.2⟩

end Track4.Sp.Fn.RefineSg
