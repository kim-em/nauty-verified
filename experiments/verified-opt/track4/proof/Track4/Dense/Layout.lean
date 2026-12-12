import Track4.Dense.Basic
import Track4.Placed
import Track4.Chunk

/-!
# Layouts of a program assembled from closed chunks

* `sizedLayout start p sz` is the layout of the program `p` whose `i`-th directive has size
  `sz[i]`. It is `placedLayout` keyed on the program and the size list rather than on the list
  of pairs, so that a program written as a nested append of chunks needs no `List.map` to be
  pushed through the append (`placed_eq_sized`).
* `Between lo hi p`: the labels of `p` are strictly increasing and lie in `[lo, hi)`. It is
  checked per chunk (`Between.of_check`) and combined (`Between.append`), and gives the label
  uniqueness of a whole program (`Between.nodup`).
* `chunkWF cs l i h` is the layout that `l` induces on the `i`-th chunk of `catAll cs`
  (a chain of `WellFormedLayout.drop` and one `WellFormedLayout.take`), and
  `eventually_chunk` and `addrOf_chunk` transfer a proof about that chunk to the whole program.
-/

namespace Track4.Dense

open Kraken (Layout WellFormedLayout)

/-! ## Layouts from a size list -/

/-- The layout of `p` at `start` in which directive `i` has size `sz[i]`. -/
@[instance_reducible]
def sizedLayout (start : Int64) (p : Program) (sz : List Nat) : Layout p where
  start := start
  instrSize i := max 1 (sz[i]?.getD 1)
  instrSize_pos _ := by omega

theorem sizedLayout_size (start : Int64) (ds : List (Directive × Nat))
    (h : ds.all SizeOk) (i : Nat) (hi : i < ds.length) :
    (sizedLayout start (ds.map Prod.fst) (ds.map Prod.snd)).size i = ds[i].2 := by
  have hok := List.all_eq_true.mp h ds[i] (List.getElem_mem hi)
  have hsz : (sizedLayout start (ds.map Prod.fst) (ds.map Prod.snd)).instrSize i =
      max 1 ds[i].2 := by
    show max 1 _ = _
    simp [List.getElem?_eq_getElem hi]
  simp only [Kraken.Layout.size, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    hsz]
  generalize ds[i] = d at hok
  obtain ⟨d, n⟩ := d
  cases d <;> simp_all [SizeOk] <;> omega

/-- Placing sized directives, in the form `load` produces, is `Layout.apply` of their program
under `sizedLayout`. -/
theorem placed_eq_sized (start : Int64) (ds : List (Directive × Nat)) (h : ds.all SizeOk) :
    ({ startAddr := start, program := ds.map fun (d, n) => ⟨d, n⟩ } : Executable) =
      (sizedLayout start (ds.map Prod.fst) (ds.map Prod.snd)).apply (ds.map Prod.fst) := by
  unfold Kraken.Layout.apply
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  simp only [List.length_map] at h1
  simp only [List.getElem_map, List.getElem_mapIdx, sizedLayout_size start ds h i h1]

/-- `placed_eq_sized` for a program and size list given up to equality. -/
theorem placed_eq_sized' {start : Int64} {ds : List (Directive × Nat)} {p : Program}
    {sz : List Nat} (hp : ds.map Prod.fst = p) (hs : ds.map Prod.snd = sz) (h : ds.all SizeOk) :
    ({ startAddr := start, program := ds.map fun (d, n) => ⟨d, n⟩ } : Executable) =
      (sizedLayout start p sz).apply p := by
  subst hp hs
  exact placed_eq_sized start ds h

theorem sizedLayout_size' {start : Int64} {ds : List (Directive × Nat)} {p : Program}
    {sz : List Nat} (hp : ds.map Prod.fst = p) (hs : ds.map Prod.snd = sz) (h : ds.all SizeOk)
    (i : Nat) (hi : i < ds.length) : (sizedLayout start p sz).size i = ds[i].2 := by
  subst hp hs
  exact sizedLayout_size start ds h i hi

/-- Two layouts of a program with the same start and the same sizes place it the same way. -/
theorem apply_congr {p : Program} (L₁ L₂ : Layout p) (hs : L₁.start = L₂.start)
    (hz : ∀ j < p.length, L₁.size j = L₂.size j) : L₁.apply p = L₂.apply p := by
  unfold Kraken.Layout.apply
  rw [hs]
  congr 1
  refine List.ext_getElem (by simp) fun j h1 _ => ?_
  simp only [List.length_mapIdx] at h1
  simp only [List.getElem_mapIdx, hz j h1]

/-- The size of a program under `sizedLayout` is the sum of the sizes. -/
theorem size_sizedLayout {start : Int64} {ds : List (Directive × Nat)} {p : Program}
    {sz : List Nat} (hp : ds.map Prod.fst = p) (hs : ds.map Prod.snd = sz) (h : ds.all SizeOk) :
    Kraken.Program.size p (layout := sizedLayout start p sz) = sz.sum := by
  subst hp hs
  have e := congrArg (fun e : Executable => (e.program.map (·.size)).sum)
    (placed_eq_sized start ds h)
  simp only [List.map_map, Function.comp_def, Kraken.Layout.apply] at e
  rw [Kraken.Program.size, e]
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_mapIdx, List.getElem_map]

/-! ## Labels -/

/-- The labels of `p` increase strictly and lie in `[lo, hi)`, a nonempty range. -/
structure Between (lo hi : String) (p : Program) : Prop where
  lt : lo < hi
  pairwise : (Kraken.Program.labels p).Pairwise (· < ·)
  bounds : ∀ l ∈ Kraken.Program.labels p, (lo = l ∨ lo < l) ∧ l < hi

/-- A check of `Between` that the kernel can evaluate in linear time. -/
def betweenCheck (lo hi : String) (p : Program) : Bool :=
  decide (lo < hi) && Ascending (Kraken.Program.labels p) &&
    (Kraken.Program.labels p).all fun l => (lo == l || decide (lo < l)) && decide (l < hi)

theorem Between.of_check {lo hi : String} {p : Program} (h : betweenCheck lo hi p = true) :
    Between lo hi p := by
  simp only [betweenCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, pairwise_of_ascending h.1.2, h.2⟩

theorem labels_append (p q : Program) :
    Kraken.Program.labels (p ++ q) = Kraken.Program.labels p ++ Kraken.Program.labels q :=
  List.filterMap_append

theorem Between.append {a b c : String} {p q : Program} (h₁ : Between a b p) (h₂ : Between b c q) :
    Between a c (p ++ q) := by
  refine ⟨String.lt_trans h₁.lt h₂.lt, ?_, ?_⟩
  · rw [labels_append, List.pairwise_append]
    refine ⟨h₁.pairwise, h₂.pairwise, fun x hx y hy => ?_⟩
    have hx := (h₁.bounds x hx).2
    rcases (h₂.bounds y hy).1 with rfl | hy'
    · exact hx
    · exact String.lt_trans hx hy'
  · rw [labels_append]
    intro l hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨(h₁.bounds l hm).1, String.lt_trans (h₁.bounds l hm).2 h₂.lt⟩
    · refine ⟨.inr ?_, (h₂.bounds l hm).2⟩
      rcases (h₂.bounds l hm).1 with rfl | h
      · exact h₁.lt
      · exact String.lt_trans h₁.lt h

theorem Between.nodup {lo hi : String} {p : Program} (h : Between lo hi p) :
    (Kraken.Program.labels p).Nodup :=
  List.nodup_iff_pairwise_ne.mpr (h.pairwise.imp fun h' e => by
    subst e; exact String.lt_irrefl _ h')

/-! ## Closed chunks -/

/-- Every label `p` uses is one of its own. -/
def Closed (p : Program) : Prop := p.usedLabels ⊆ Kraken.Program.labels p

/-- A check of `Closed` that the kernel can evaluate. -/
def closedCheck (p : Program) : Bool :=
  p.usedLabels.all fun l => (Kraken.Program.labels p).contains l

theorem Closed.of_check {p : Program} (h : closedCheck p = true) : Closed p := by
  intro l hl
  simpa using List.all_eq_true.mp h l hl

theorem Closed.append {p q : Program} (hp : Closed p) (hq : Closed q) : Closed (p ++ q) := by
  intro l hl
  simp only [Program.usedLabels, List.flatMap_append, List.mem_append] at hl
  rw [labels_append, List.mem_append]
  exact hl.imp (fun h => hp h) (fun h => hq h)

theorem closed_catAll : ∀ {cs : List Program}, (∀ c ∈ cs, Closed c) → Closed (catAll cs)
  | [], _ => fun _ h => by simp [catAll, Program.usedLabels] at h
  | [a], h => h a (by simp)
  | a :: b :: l, h => (h a (by simp)).append (closed_catAll fun c hc => h c (by simp_all))

/-! ## The layout induced on a chunk -/

/-- The layout that `l` induces on the `i`-th chunk of `catAll cs`. -/
@[instance_reducible]
def chunkWF : (cs : List Program) → WellFormedLayout (catAll cs) → (i : Nat) → (h : i < cs.length) →
    WellFormedLayout cs[i]
  | [_], l, 0, _ => l
  | a :: b :: rest, l, 0, _ => @WellFormedLayout.take _ _ a (catAll (b :: rest)) l
  | a :: b :: rest, l, i + 1, h => chunkWF (b :: rest)
      (@WellFormedLayout.drop _ _ a (catAll (b :: rest)) l) i (by simp at h ⊢; omega)
  | [_], _, _ + 1, h => absurd h (by simp)

/-- A proof about the `i`-th chunk, under the layout the whole program induces on it, is a proof
about the whole program, when every chunk is closed. -/
theorem eventually_chunk : (cs : List Program) → (l : WellFormedLayout (catAll cs)) →
    (∀ c ∈ cs, Closed c) → (i : Nat) → (h : i < cs.length) →
    (post : MachineState → Prop) → (init : MachineState) →
    (@Eventually _ (step1 (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i h).toLayout)) post
      init) →
    Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post init
  | [_], _, _, 0, _, _, _, hev => hev
  | a :: b :: rest, l, hc, 0, _, post, init, hev =>
    @Eventually.append_left a (catAll (b :: rest)) l (hc a (by simp)) post init hev
  | a :: b :: rest, l, hc, i + 1, h, post, init, hev =>
    @Eventually.append_right a (catAll (b :: rest)) l
      (closed_catAll fun c hc' => hc c (by simp_all)) post init
      (eventually_chunk (b :: rest) _ (fun c hc' => hc c (by simp_all)) i
        (by simp at h ⊢; omega) post init hev)
  | [_], _, _, _ + 1, h, _, _, _ => absurd h (by simp)

/-- The address of directive `k` of the `i`-th chunk is that of directive `off + k` of the
whole program, where `off` is the number of directives before the chunk. -/
theorem addrOf_chunk : (cs : List Program) → (l : WellFormedLayout (catAll cs)) → (i : Nat) →
    (h : i < cs.length) → (k : Nat) → k ≤ cs[i].length →
    (@Kraken.Layout.apply _ _ cs[i] (chunkWF cs l i h).toLayout).addrOf k =
      (@Kraken.Layout.apply _ _ (catAll cs) l.toLayout).addrOf
        (((cs.take i).map List.length).sum + k)
  | [_], _, 0, _, k, _ => by simp; rfl
  | a :: b :: rest, l, 0, _, k, hk => by
    rw [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
    exact @addrOf_append_left _ _ a (catAll (b :: rest)) l.toLayout k hk
  | a :: b :: rest, l, i + 1, h, k, hk => by
    have ih := addrOf_chunk (b :: rest) (@WellFormedLayout.drop _ _ a (catAll (b :: rest)) l) i
      (by simp at h ⊢; omega) k hk
    have := @addrOf_append_right _ _ a (catAll (b :: rest)) l.toLayout
      (((List.take i (b :: rest)).map List.length).sum + k)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc]
    exact ih.trans this
  | [_], _, _ + 1, h, _, _ => absurd h (by simp)

/-- The size of directive `j` of the `i`-th chunk is that of directive `off + j` of the whole
program. -/
theorem size_chunk : (cs : List Program) → (l : WellFormedLayout (catAll cs)) → (i : Nat) →
    (h : i < cs.length) → (j : Nat) → j < cs[i].length →
    (chunkWF cs l i h).toLayout.size j =
      l.toLayout.size (((cs.take i).map List.length).sum + j)
  | [_], _, 0, _, j, _ => by simp; rfl
  | a :: b :: rest, l, 0, _, j, hj => by
    rw [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
    exact @Kraken.Layout.size_take _ _ a (catAll (b :: rest)) l.toLayout j hj
  | a :: b :: rest, l, i + 1, h, j, hj => by
    have ih := size_chunk (b :: rest) (@WellFormedLayout.drop _ _ a (catAll (b :: rest)) l) i
      (by simp at h ⊢; omega) j hj
    have := @Kraken.Layout.size_drop _ _ a (catAll (b :: rest)) l.toLayout
      (((List.take i (b :: rest)).map List.length).sum + j)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [show a.length + ((List.take i (b :: rest)).map List.length).sum + j =
      ((List.take i (b :: rest)).map List.length).sum + j + a.length by omega]
    exact ih.trans this
  | [_], _, _ + 1, h, _, _ => absurd h (by simp)

theorem getElem?_catAll {α : Type} : ∀ (L : List (List α)) (i : Nat) (h : i < L.length) (j : Nat)
    (hj : j < L[i].length), (catAll L)[((L.take i).map List.length).sum + j]? = some L[i][j]
  | a :: L, 0, _, j, hj => by
    rw [catAll_eq_flatten, List.flatten_cons, List.getElem?_append_left (by simpa using hj)]
    simp
  | a :: L, i + 1, h, j, hj => by
    have ih := getElem?_catAll L i (by simpa using h) j hj
    rw [catAll_eq_flatten] at ih
    rw [catAll_eq_flatten, List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
      Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]
    rfl

/-- The start of the `i`-th chunk is the address of its first directive in the whole program. -/
theorem start_chunk (cs : List Program) (l : WellFormedLayout (catAll cs)) (i : Nat)
    (h : i < cs.length) :
    (chunkWF cs l i h).start =
      (@Kraken.Layout.apply _ _ (catAll cs) l.toLayout).addrOf ((cs.take i).map List.length).sum := by
  have := addrOf_chunk cs l i h 0 (Nat.zero_le _)
  simpa [Kraken.Layout.apply] using this

end Track4.Dense
