import HexGraphIso.Nauty.Search.Refine

/-!
# The counting-sort placement, for any starting array

Built on HexGraphIso's placement lemmas in
`HexGraphIso/Nauty/Search/Refine.lean` (`baseOff`, `placed`, `dest`,
`destOff`, `ntcPlace_eq_fold`, `destOff_inj`, `destOff_surj`,
`ntcPlace_eq_writeSegment`), with the helpers they need here and
`place_getElem!`: on the cell's positions, `ntcPlace` started from any
array leaves the specification's segment. nauty places into `workperm`
and copies back, so the C proof needs the statement for an array other
than `lab`.
-/

namespace NautyVerified.Spec.Ntc

open Hex.GraphIso.Nauty

/-- `placed` at the full length is the group multiplicity `baseOff (k+1)
- baseOff k`, and the group base is `baseOff k`. -/
theorem baseOff_succ (counts : Array Nat) (bmin k : Nat) :
    baseOff counts bmin (k + 1) =
      baseOff counts bmin k + placed counts bmin counts.size k := by
  rw [baseOff, baseOff, placed,
    countP_lt_succ (fun o => counts[o]! - bmin) k (List.range counts.size)]

theorem countP_lt_mono {c : Nat → Nat} {k k' : Nat} (h : k ≤ k')
    (l : List Nat) :
    l.countP (fun o => decide (c o < k)) ≤
      l.countP (fun o => decide (c o < k')) := by
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

/-- `baseOff` is monotone in the group index. -/
theorem baseOff_mono (counts : Array Nat) (bmin : Nat) {k k' : Nat}
    (h : k ≤ k') : baseOff counts bmin k ≤ baseOff counts bmin k' :=
  countP_lt_mono h _

/-- `placed` is monotone in the prefix length. -/
theorem placed_mono (counts : Array Nat) (bmin k : Nat) {o o' : Nat}
    (h : o ≤ o') : placed counts bmin o k ≤ placed counts bmin o' k := by
  rw [placed, placed, ← Nat.add_sub_cancel' h, List.range_add,
    List.countP_append]
  omega

/-- Room: a not-yet-placed member of group `v` leaves its group cursor
below the group multiplicity. -/
theorem placed_lt_mult (counts : Array Nat) (bmin o v : Nat)
    (ho : o < counts.size) (hv : counts[o]! - bmin == v) :
    placed counts bmin o v < placed counts bmin counts.size v := by
  have h1 : placed counts bmin (o + 1) v = placed counts bmin o v + 1 := by
    rw [placed_succ, ite_eq_left hv]
  have h2 : placed counts bmin (o + 1) v ≤ placed counts bmin counts.size v :=
    placed_mono counts bmin v (by omega)
  omega

/-- Group intervals are disjoint: distinct groups' base-offset windows
`[baseOff k, baseOff k + mult k)` do not overlap. -/
theorem baseOff_disjoint (counts : Array Nat) (bmin : Nat) {k k' : Nat}
    (hne : k ≠ k') {r r' : Nat}
    (hr : r < placed counts bmin counts.size k)
    (hr' : r' < placed counts bmin counts.size k') :
    baseOff counts bmin k + r ≠ baseOff counts bmin k' + r' := by
  rcases Nat.lt_or_ge k k' with h | h
  · have hb : baseOff counts bmin (k + 1) ≤ baseOff counts bmin k' :=
      baseOff_mono counts bmin (by omega)
    rw [baseOff_succ] at hb
    omega
  · have hlt : k' < k := by omega
    have hb : baseOff counts bmin (k' + 1) ≤ baseOff counts bmin k :=
      baseOff_mono counts bmin (by omega)
    rw [baseOff_succ] at hb
    omega

/-- `baseOff` telescopes into the sum of the earlier group multiplicities:
the exclusive prefix sum the bucket start positions are built from. -/
theorem baseOff_eq_sum (counts : Array Nat) (bmin : Nat) :
    ∀ v : Nat,
      baseOff counts bmin v =
        ((List.range v).map
          (fun j => placed counts bmin counts.size j)).sum
  | 0 => by simp [baseOff]
  | v + 1 => by
    rw [baseOff_succ, baseOff_eq_sum counts bmin v, List.range_succ,
      List.map_append, List.sum_append]
    simp

/-! # Reusable list-indexing lemmas for the placement crux -/

/-- Reading an append below the left operand's length
reads the left operand. -/
theorem flatMap_take_length_le {α β : Type} (g : α → List β)
    (vs : List α) (m : Nat) :
    ((vs.take m).flatMap g).length ≤ (vs.flatMap g).length :=
  calc ((vs.take m).flatMap g).length
      ≤ ((vs.take m).flatMap g).length + ((vs.drop m).flatMap g).length :=
        by omega
    _ = (vs.flatMap g).length := by
        rw [← List.length_append, ← List.flatMap_append,
          List.take_append_drop]

/-- One more block extends the prefix `flatMap` length by that block. -/
theorem flatMap_take_succ_length {α β : Type} [Inhabited α]
    (g : α → List β) (vs : List α) (k : Nat) (hk : k < vs.length) :
    ((vs.take (k + 1)).flatMap g).length =
      ((vs.take k).flatMap g).length + (g (vs[k]!)).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.flatMap_append, List.length_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  congr 2
  rw [getElem!_pos vs k hk]

/-- Indexing a `flatMap` inside one block: the element at
`((vs.take k).flatMap g).length + r` is the `r`-th element of the
`k`-th block `g vs[k]`, given `k` is a real index and `r` is within
that block. -/
theorem flatMap_getElem!_block {α β : Type} [Inhabited α]
    [Inhabited β] (g : α → List β) :
    ∀ (vs : List α) (k r : Nat), k < vs.length →
      r < (g (vs[k]!)).length →
      (vs.flatMap g)[((vs.take k).flatMap g).length + r]! =
        (g (vs[k]!))[r]!
  | [], k, r, hk, _ => absurd hk (by simp)
  | x :: xs, 0, r, _, hr => by
    simp only [List.take_zero, List.flatMap_nil, List.length_nil,
      Nat.zero_add, List.getElem!_cons_zero] at hr ⊢
    rw [List.flatMap_cons, getElem!_append_left hr]
  | x :: xs, k + 1, r, hk, hr => by
    rw [List.getElem!_cons_succ] at hr
    have hk' : k < xs.length := by
      simp only [List.length_cons] at hk; omega
    have hrec := flatMap_getElem!_block g xs k r hk' hr
    have hbound : ((List.take k xs).flatMap g).length + r <
        (xs.flatMap g).length := by
      have hle := flatMap_take_succ_length g xs k hk'
      have hpref := flatMap_take_length_le g xs (k + 1)
      omega
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append,
      List.getElem!_cons_succ]
    have hge : (g x).length + ((List.take k xs).flatMap g).length + r
        ≥ (g x).length := by omega
    have hsub : (g x).length + ((List.take k xs).flatMap g).length + r
        - (g x).length = ((List.take k xs).flatMap g).length + r := by omega
    rw [getElem!_append_right hge (by rw [hsub]; exact hbound), hsub, hrec]

/-- Counting matches through a `zipIdx` ignores the indices. -/
theorem zipIdx_countP_fst (w : Nat) :
    ∀ (cs : List Nat) (s : Nat),
      ((cs.zipIdx s).countP fun p => p.1 == w) = cs.countP (· == w)
  | [], _ => rfl
  | x :: xs, s => by
    rw [List.zipIdx_cons, List.countP_cons, List.countP_cons,
      zipIdx_countP_fst w xs (s + 1)]

/-- The length of a group is the multiplicity of its value. -/
theorem grpAt_length {β : Type} (cs : List Nat) (w : Nat)
    (dec : Nat → β) (s : Nat) :
    (grpAt cs w dec s).length = cs.countP (· == w) := by
  rw [grpAt, List.length_map, ← List.countP_eq_length_filter,
    zipIdx_countP_fst]

/-- The `r`-th element of the value-`w` group, where `r` is the number
of earlier value-`w` positions, is `dec` at the absolute position. -/
theorem grpAt_getElem! {β : Type} [Inhabited β] (w : Nat)
    (dec : Nat → β) :
    ∀ (cs : List Nat) (s o : Nat), o < cs.length → (cs[o]! == w) = true →
      (grpAt cs w dec s)[(cs.take o).countP (· == w)]! = dec (s + o)
  | [], _, o, ho, _ => absurd ho (by simp)
  | x :: xs, s, 0, _, hq => by
    simp only [List.getElem!_cons_zero] at hq
    rw [grpAt, List.zipIdx_cons, List.filter_cons_of_pos (by simpa using hq),
      List.map_cons, List.take_zero, List.countP_nil,
      List.getElem!_cons_zero, Nat.add_zero]
  | x :: xs, s, o + 1, ho, hq => by
    simp only [List.getElem!_cons_succ] at hq
    have ho' : o < xs.length := by
      simp only [List.length_cons] at ho; omega
    have hrec := grpAt_getElem! w dec xs (s + 1) o ho' hq
    rw [grpAt] at hrec
    rw [grpAt, List.zipIdx_cons, List.take_succ_cons, List.countP_cons]
    by_cases hx : (x == w) = true
    · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons,
        ite_eq_left hx, List.getElem!_cons_succ, hrec]
      congr 1; omega
    · rw [List.filter_cons_of_neg (by simpa using hx), ite_eq_right hx]
      simp only [Nat.add_zero]
      rw [hrec]; congr 1; omega

/-! # `baseOff` and `placed` as list `countP` forms -/

/-- Counting a predicate over a prefix of positions equals counting it
over the prefix list. -/
theorem countP_range_getElem! (l : List Nat) (φ : Nat → Bool) :
    ∀ o : Nat, o ≤ l.length →
      (List.range o).countP (fun i => φ (l[i]!)) = (l.take o).countP φ
  | 0, _ => by simp
  | o + 1, ho => by
    have ho' : o < l.length := by omega
    rw [List.range_succ, List.countP_append, List.countP_singleton,
      List.take_add_one, List.getElem?_eq_getElem ho', Option.toList_some,
      List.countP_append, List.countP_singleton,
      countP_range_getElem! l φ o (by omega), getElem!_pos l o ho']

/-- `placed` counts the value-`bmin + v` positions in the length-`o`
prefix (once every entry is at least `bmin`). -/
theorem placed_eq_take_countP (counts : Array Nat) (bmin o v : Nat)
    (ho : o ≤ counts.size)
    (hmin : ∀ q, q < counts.size → bmin ≤ counts[q]!) :
    placed counts bmin o v =
      (counts.toList.take o).countP (· == bmin + v) := by
  rw [placed]
  have hcongr : (List.range o).countP (fun o' => counts[o']! - bmin == v) =
      (List.range o).countP (fun i => counts.toList[i]! == bmin + v) := by
    apply List.countP_congr
    intro i hi
    rw [List.mem_range] at hi
    have hge : bmin ≤ counts[i]! := hmin i (by omega)
    rw [Array.getElem!_toList]
    simp only [beq_iff_eq]
    omega
  rw [hcongr,
    countP_range_getElem! counts.toList (· == bmin + v) o
      (by rw [Array.length_toList]; exact ho)]

/-- Indexing a value-mapped range. -/
theorem map_range_getElem! (bmin W k : Nat) (hk : k < W) :
    ((List.range W).map (bmin + ·))[k]! = bmin + k := by
  rw [getElem!_pos _ k (by rw [List.length_map, List.length_range]; exact hk),
    List.getElem_map, List.getElem_range]

/-! # The placement crux -/

/-- The scatter destination, abstractly: the flatMap of value groups,
indexed at `(members below value bmin+v) + (earlier value-bmin+v
members)`, yields `dec o`. Independent of the array bookkeeping. -/
theorem grouped_getElem! {β : Type} [Inhabited β] (cs : List Nat)
    (dec : Nat → β) (bmin W v o : Nat)
    (hmem : ∀ c ∈ cs, bmin ≤ c) (hv_lt : v < W)
    (ho : o < cs.length) (hqo : (cs[o]! == bmin + v) = true)
    (hr : (cs.take o).countP (· == bmin + v) < cs.countP (· == bmin + v)) :
    (((List.range W).map (bmin + ·)).flatMap
        (fun w => grpAt cs w dec 0))[
        cs.countP (fun c => decide (c - bmin < v)) +
        (cs.take o).countP (· == bmin + v)]! = dec o := by
  have htake : ((List.range W).map (bmin + ·)).take v =
      (List.range v).map (bmin + ·) := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  have hbase : ((((List.range W).map (bmin + ·)).take v).flatMap
        (fun w => grpAt cs w dec 0)).length =
        cs.countP (fun c => decide (c - bmin < v)) := by
    rw [htake, flatMap_grpAt_length cs dec bmin hmem v]
  have hvget : ((List.range W).map (bmin + ·))[v]! = bmin + v :=
    map_range_getElem! bmin W v hv_lt
  have hglen : (grpAt cs (bmin + v) dec 0).length =
      cs.countP (· == bmin + v) := grpAt_length cs (bmin + v) dec 0
  rw [← hbase, flatMap_getElem!_block (fun w => grpAt cs w dec 0)
    ((List.range W).map (bmin + ·)) v ((cs.take o).countP (· == bmin + v))
    (by rw [List.length_map, List.length_range]; exact hv_lt)
    (by rw [hvget, hglen]; exact hr)]
  rw [hvget, grpAt_getElem! (bmin + v) dec cs 0 o ho hqo, Nat.zero_add]

/-- The placement crux: the element `segmentOf` produces at
`baseOff v + placed o v` (the counting-sort target slot for the
`o`-th member, whose count value offset is `v`) is exactly the member
`lab[cell1 + o]` the stable walk writes there. This is the first half
of `nontrivialCell = nontrivialCellFast`: it identifies the scatter
destination with the specification's grouped output. -/
theorem segmentOf_getElem!_placement (lab counts : Array Nat)
    (cell1 bmin W o : Nat)
    (hcv : countValues counts.toList = (List.range W).map (bmin + ·))
    (hmin : ∀ q, q < counts.size → bmin ≤ counts[q]!)
    (ho : o < counts.size) (hlt : counts[o]! - bmin < W) :
    (segmentOf lab cell1 counts.toList (countValues counts.toList))[
        baseOff counts bmin (counts[o]! - bmin) +
        placed counts bmin o (counts[o]! - bmin)]! = lab[cell1 + o]! := by
  have hmem : ∀ c ∈ counts.toList, bmin ≤ c := by
    intro c hc
    rw [List.mem_iff_getElem] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have hsz : i < counts.size := by rw [Array.length_toList] at hi; exact hi
    rw [Array.getElem_toList, ← getElem!_pos counts i hsz]
    exact hmin i hsz
  have hbmin_o : bmin ≤ counts[o]! := hmin o ho
  have holen : o < counts.toList.length := by rw [Array.length_toList]; exact ho
  have hqo : (counts.toList[o]! == bmin + (counts[o]! - bmin)) = true := by
    rw [Array.getElem!_toList]; simp only [beq_iff_eq]; omega
  have hplaced_full : placed counts bmin counts.size (counts[o]! - bmin) =
      counts.toList.countP (· == bmin + (counts[o]! - bmin)) := by
    rw [placed_eq_take_countP counts bmin counts.size _ (Nat.le_refl _) hmin,
      List.take_of_length_le (Nat.le_of_eq Array.length_toList)]
  have hr : (counts.toList.take o).countP (· == bmin + (counts[o]! - bmin)) <
      counts.toList.countP (· == bmin + (counts[o]! - bmin)) := by
    rw [← placed_eq_take_countP counts bmin o _ (Nat.le_of_lt ho) hmin,
      ← hplaced_full]
    exact placed_lt_mult counts bmin o (counts[o]! - bmin) ho (by simp)
  rw [baseOff_eq_countP,
    placed_eq_take_countP counts bmin o _ (Nat.le_of_lt ho) hmin]
  have hseg : segmentOf lab cell1 counts.toList (countValues counts.toList) =
      ((List.range W).map (bmin + ·)).flatMap
        (fun w => grpAt counts.toList w (fun j => lab[cell1 + j]!) 0) := by
    rw [hcv]; rfl
  rw [hseg]
  exact grouped_getElem! counts.toList (fun j => lab[cell1 + j]!) bmin W
    (counts[o]! - bmin) o hmem hlt holen hqo hr

/-! # The placement against `writeSegment ∘ segmentOf`

`ntcPlace` walks the members in cell order, writing each at its
group's running position. It produces the same array as the
specification's `writeSegment ∘ segmentOf`, under the base-position
invariant: after a length-`o` prefix, group `v`'s cursor sits at
`base v` plus the number of already-placed value-`v` members. -/

/-- A fold of `set!`s leaves a position it never writes to unchanged. -/
theorem foldl_set!_not_mem {α : Type} [Inhabited α] (f : Nat → Nat)
    (g : Nat → α) (p : Nat) :
    ∀ (l : List Nat) (a : Array α), (∀ o ∈ l, f o ≠ p) →
      (l.foldl (fun a o => a.set! (f o) (g o)) a)[p]! = a[p]!
  | [], _, _ => rfl
  | x :: xs, a, hne => by
    rw [List.foldl_cons,
      foldl_set!_not_mem f g p xs (a.set! (f x) (g x))
        (fun o ho => hne o (List.mem_cons_of_mem _ ho)),
      Array.getElem!_set!_ne _ _ _ _ (hne x (List.mem_cons_self))]

/-- `ntcPlace` preserves the labelling size (it only overwrites in
place). -/
theorem ntcPlace_size (counts members : Array Nat) (bmin : Nat) :
    ∀ (fuel o : Nat) (lab starts : Array Nat),
      (ntcPlace counts members bmin fuel o lab starts).1.size = lab.size
  | 0, _, _, _ => rfl
  | fuel + 1, o, lab, starts => by
    rw [ntcPlace, ntcPlace_size counts members bmin fuel (o + 1),
      Array.size_set!]

/-- `ntcPlace` preserves the cursor-array size. -/
theorem ntcPlace_starts_size (counts members : Array Nat) (bmin : Nat) :
    ∀ (fuel o : Nat) (lab starts : Array Nat),
      (ntcPlace counts members bmin fuel o lab starts).2.size = starts.size
  | 0, _, _, _ => rfl
  | fuel + 1, o, lab, starts => by
    rw [ntcPlace, ntcPlace_starts_size counts members bmin fuel (o + 1),
      Array.size_set!]

/-! # The initial cursor positions are the group bases -/

/-- The bucket, filled from all counts against a window-sized zero seed,
holds each group's multiplicity `placed … counts.size`. -/
theorem ntcBucket_placed (counts : Array Nat) (bmin W : Nat)
    (hbound : ∀ q, q < counts.size → counts[q]! - bmin < W)
    (v : Nat) (hv : v < W) :
    (ntcBucket counts bmin counts.size 0
        (Array.replicate W 0))[v]! =
      placed counts bmin counts.size v := by
  have hrange : ∀ q, 0 ≤ q → q < 0 + counts.size →
      counts[q]! - bmin < (Array.replicate W 0 : Array Nat).size := by
    intro q _ hq
    rw [Array.size_replicate]
    exact hbound q (by omega)
  rw [ntcBucket_spec counts bmin counts.size 0 (Array.replicate W 0)
    (by omega) hrange v (by rw [Array.size_replicate]; exact hv)]
  have hrep : (Array.replicate W 0 : Array Nat)[v]! = 0 := by
    rw [getElem!_pos _ v (by rw [Array.size_replicate]; exact hv),
      Array.getElem_replicate]
  rw [hrep, Nat.zero_add, placed, List.range_eq_range']

/-- The initial cursor array places group `w` at `cell1 + baseOff w`:
each start is the exclusive prefix sum of the earlier group
multiplicities, which is exactly `baseOff`. -/
theorem ntcStarts_baseOff (counts bucket : Array Nat) (bmin W cell1 : Nat)
    (hbucket : ∀ v, v < W → bucket[v]! = placed counts bmin counts.size v)
    (w : Nat) (hw : w < W) :
    (ntcStarts bucket W cell1 #[])[w]! = cell1 + baseOff counts bmin w := by
  have hval := ntcStarts_value bucket W cell1 #[] w (by simpa using hw)
  simp only [Array.size_empty, Nat.zero_add] at hval
  rw [hval]
  have hmap : ((List.range w).map (fun j => bucket[j]!)) =
      (List.range w).map (fun j => placed counts bmin counts.size j) := by
    apply List.map_congr_left
    intro j hj
    exact hbucket j (by rw [List.mem_range] at hj; omega)
  rw [hmap, ← baseOff_eq_sum]

/-! # The scatter is a bijection onto the cell -/

/-- A `Nodup` list of naturals, all below `N`, of length `N`, contains
every `k < N`, by pigeonhole. -/
theorem nodup_range_full (N : Nat) (l : List Nat) (hnd : l.Nodup)
    (hlen : l.length = N) (hlt : ∀ x ∈ l, x < N) :
    ∀ k, k < N → k ∈ l := by
  intro k hk
  rcases Decidable.em (k ∈ l) with h | h
  · exact h
  · exfalso
    have hsub : l ⊆ (List.range N).erase k := by
      intro x hx
      rw [List.mem_erase_of_ne (by rintro rfl; exact h hx)]
      exact List.mem_range.mpr (hlt x hx)
    have hle := List.Nodup.length_le_of_subset hnd hsub
    rw [List.length_erase, List.length_range] at hle
    simp only [List.mem_range.mpr hk, ite_true] at hle
    omega

/-- A fold of `set!`s preserves the array size. -/
theorem foldl_set!_size {α : Type} [Inhabited α] (f : Nat → Nat)
    (g : Nat → α) :
    ∀ (l : List Nat) (a : Array α),
      (l.foldl (fun a k => a.set! (f k) (g k)) a).size = a.size
  | [], _ => rfl
  | x :: xs, a => by
    rw [List.foldl_cons, foldl_set!_size f g xs, Array.size_set!]

/-- Reading back one written slot: `writeSegment` puts `seg[j]` at
`lo + j` whenever that slot is inside the array, whether or not the
whole segment fits (writes past the end are `set!` no-ops). -/
theorem writeSegment_getElem! :
    ∀ (seg : List Nat) (lab : Array Nat) (lo j : Nat), j < seg.length →
      lo + j < lab.size →
      (writeSegment lab lo seg)[lo + j]! = seg[j]!
  | [], _, _, j, hj, _ => absurd hj (by simp)
  | x :: seg, lab, lo, 0, _, hsz => by
    rw [writeSegment, List.getElem!_cons_zero]
    show (writeSegment (lab.set! lo x) (lo + 1) seg)[lo]! = x
    rw [writeSegment_outside seg _ (lo + 1) lo (Or.inl (by omega)),
      Array.getElem!_set!_self _ _ _ (by omega)]
  | x :: seg, lab, lo, j + 1, hj, hsz => by
    rw [writeSegment, List.getElem!_cons_succ,
      show lo + (j + 1) = (lo + 1) + j from by omega]
    exact writeSegment_getElem! seg (lab.set! lo x) (lo + 1) j
      (by simp only [List.length_cons] at hj; omega)
      (by rw [Array.size_set!]; omega)

theorem array_ext! {α : Type} [Inhabited α] {A B : Array α}
    (hsize : A.size = B.size)
    (h : ∀ p, p < A.size → A[p]! = B[p]!) : A = B := by
  apply Array.ext hsize
  intro i hi1 hi2
  have hi := h i hi1
  rwa [getElem!_pos A i hi1, getElem!_pos B i hi2] at hi

/-- On the cell's positions, `ntcPlace` started from any array `X` writes
what `writeSegment ∘ segmentOf` puts into `lab`. -/
theorem place_getElem! (lab counts members X : Array Nat) (cell1 bmin W : Nat)
    (hmem : ∀ q, q < counts.size → bmin ≤ counts[q]!)
    (hbd : ∀ q, q < counts.size → counts[q]! - bmin < W)
    (hcv : countValues counts.toList = (List.range W).map (bmin + ·))
    (hmembers : ∀ o, o < counts.size → members[o]! = lab[cell1 + o]!)
    (starts : Array Nat) (hssize : starts.size = W)
    (hs0 : ∀ w, w < W → starts[w]! = cell1 + baseOff counts bmin w)
    (hX : cell1 + counts.size ≤ X.size) (hL : cell1 + counts.size ≤ lab.size)
    (p : Nat) (hp1 : cell1 ≤ p) (hp2 : p < cell1 + counts.size) :
    (ntcPlace counts members bmin counts.size 0 X starts).1[p]! =
      (writeSegment lab cell1
        (segmentOf lab cell1 counts.toList (countValues counts.toList)))[p]! := by
  rw [← ntcPlace_eq_writeSegment lab counts members cell1 bmin W hmem hbd hcv hmembers starts
    hssize hs0]
  have hfeq : ∀ k, dest counts bmin (fun w => cell1 + baseOff counts bmin w) k =
      cell1 + destOff counts bmin k := by
    intro k; rw [dest, destOff]; omega
  have hinv : ∀ w, w < starts.size → starts[w]! =
      (fun w => cell1 + baseOff counts bmin w) w + placed counts bmin 0 w := by
    intro w hw; rw [placed_zero, Nat.add_zero]; exact hs0 w (by rw [← hssize]; exact hw)
  have hbound : ∀ o, 0 ≤ o → o < 0 + counts.size → counts[o]! - bmin < starts.size := by
    intro o _ ho; rw [hssize]; exact hbd o (by omega)
  rw [ntcPlace_eq_fold counts members bmin _ counts.size 0 X starts hinv hbound,
    ntcPlace_eq_fold counts members bmin _ counts.size 0 lab starts hinv hbound]
  simp only [Nat.zero_add]
  obtain ⟨o, ho, hoj⟩ := destOff_surj counts bmin W hbd (p - cell1) (by omega)
  have hfo : dest counts bmin (fun w => cell1 + baseOff counts bmin w) o = p := by
    rw [hfeq o, hoj]; omega
  have hinj : ∀ k ∈ List.range counts.size, k ≠ o →
      dest counts bmin (fun w => cell1 + baseOff counts bmin w) k ≠
      dest counts bmin (fun w => cell1 + baseOff counts bmin w) o := by
    intro k hk hkne
    rw [hfeq k, hfeq o]
    have := destOff_inj counts bmin (List.mem_range.mp hk) ho hkne
    omega
  have h1 := foldl_set!_mem
    (fun k => dest counts bmin (fun w => cell1 + baseOff counts bmin w) k)
    (fun k => members[k]!) (List.range counts.size) X o
    List.nodup_range (List.mem_range.mpr ho) hinj (by rw [hfo]; omega)
  have h2 := foldl_set!_mem
    (fun k => dest counts bmin (fun w => cell1 + baseOff counts bmin w) k)
    (fun k => members[k]!) (List.range counts.size) lab o
    List.nodup_range (List.mem_range.mpr ho) hinj (by rw [hfo]; omega)
  rw [hfo] at h1 h2
  rw [h1, h2]

/-- `place_getElem!` for the scatter written as a fold of writes. -/
theorem fold_getElem! (lab counts members X : Array Nat) (cell1 bmin W : Nat)
    (hmem : ∀ q, q < counts.size → bmin ≤ counts[q]!)
    (hbd : ∀ q, q < counts.size → counts[q]! - bmin < W)
    (hcv : countValues counts.toList = (List.range W).map (bmin + ·))
    (hmembers : ∀ o, o < counts.size → members[o]! = lab[cell1 + o]!)
    (hX : cell1 + counts.size ≤ X.size) (hL : cell1 + counts.size ≤ lab.size)
    (p : Nat) (hp1 : cell1 ≤ p) (hp2 : p < cell1 + counts.size) :
    ((List.range counts.size).foldl (fun a k =>
        a.set! (dest counts bmin (fun w => cell1 + baseOff counts bmin w) k) members[k]!) X)[p]! =
      (writeSegment lab cell1
        (segmentOf lab cell1 counts.toList (countValues counts.toList)))[p]! := by
  let starts : Array Nat := ((List.range W).map fun w => cell1 + baseOff counts bmin w).toArray
  have hssize : starts.size = W := by simp [starts]
  have hs0 : ∀ w, w < W → starts[w]! = cell1 + baseOff counts bmin w := by
    intro w hw
    rw [getElem!_pos starts w (by rw [hssize]; exact hw)]
    simp [starts]
  rw [← place_getElem! lab counts members X cell1 bmin W hmem hbd hcv hmembers starts hssize hs0
    hX hL p hp1 hp2]
  have hinv : ∀ w, w < starts.size → starts[w]! =
      (fun w => cell1 + baseOff counts bmin w) w + placed counts bmin 0 w := by
    intro w hw; rw [placed_zero, Nat.add_zero]; exact hs0 w (by rw [← hssize]; exact hw)
  have hbound : ∀ o, 0 ≤ o → o < 0 + counts.size → counts[o]! - bmin < starts.size := by
    intro o _ ho; rw [hssize]; exact hbd o (by omega)
  rw [ntcPlace_eq_fold counts members bmin _ counts.size 0 X starts hinv hbound]
  simp only [Nat.zero_add]

/-- The scatter's destinations lie in the cell. -/
theorem dest_range (counts : Array Nat) (bmin W cell1 : Nat)
    (hbd : ∀ q, q < counts.size → counts[q]! - bmin < W) (o : Nat) (ho : o < counts.size) :
    cell1 ≤ dest counts bmin (fun w => cell1 + baseOff counts bmin w) o ∧
      dest counts bmin (fun w => cell1 + baseOff counts bmin w) o < cell1 + counts.size := by
  have h := destOff_lt counts bmin W hbd o ho
  rw [destOff] at h
  rw [dest]
  omega

theorem seg_length (lab counts : Array Nat) (cell1 bmin W : Nat)
    (hmem : ∀ q, q < counts.size → bmin ≤ counts[q]!)
    (hbd : ∀ q, q < counts.size → counts[q]! - bmin < W)
    (hcv : countValues counts.toList = (List.range W).map (bmin + ·)) :
    (segmentOf lab cell1 counts.toList (countValues counts.toList)).length = counts.size := by
  have hmem' : ∀ c ∈ counts.toList, bmin ≤ c := by
    intro c hc
    rw [List.mem_iff_getElem] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have hsz : i < counts.size := by rw [Array.length_toList] at hi; exact hi
    rw [Array.getElem_toList, ← getElem!_pos counts i hsz]
    exact hmem i hsz
  have hflat : segmentOf lab cell1 counts.toList (countValues counts.toList) =
      ((List.range W).map (bmin + ·)).flatMap
        (fun w => grpAt counts.toList w (fun j => lab[cell1 + j]!) 0) := by
    rw [hcv]; rfl
  rw [hflat, flatMap_grpAt_length counts.toList _ bmin hmem' W,
    ← baseOff_eq_countP, baseOff_eq_size counts bmin W hbd]

end NautyVerified.Spec.Ntc
