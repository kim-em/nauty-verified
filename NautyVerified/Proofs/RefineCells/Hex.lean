import NautyVerified.Proofs.RefineCells.Model
import NautyVerified.Spec.Setwords
import NautyVerified.Spec.NtcPlace
import NautyVerified.Spec.Fmptn
import HexGraphIso.Nauty.Spec.Equivariance

/-!
# The model of `refine_cells` against HexGraphIso

`run_refineNontrivial`: on the state a `refine` pass for a nontrivial splitter
has after building `workset` and mashing the splitter size into `longcode`,
`RefineCells.run` (the model of `refine_cells`) succeeds and leaves the state
of HexGraphIso's `refineNontrivial`. `refineNontrivial_bounds` gives the
bounds on that state the caller needs to continue.
-/

namespace NautyVerified.RefineCells

open NautyVerified.Spec Hex.GraphIso.Nauty

/-! ## Words -/

theorem bit_eq (c : Nat) : bit c = bitAt (c % 64) := by
  have h : ∀ j : Fin 64, (1#64 <<< 63) >>> j.val = BitVec.ofNat 64 (2 ^ (63 - j.val)) := by
    decide
  exact h ⟨c % 64, Nat.mod_lt _ (by decide)⟩

theorem mash_eq : RefineCells.mash = Hex.GraphIso.Nauty.mash := rfl

theorem mash_lt' (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 32768 := by
  unfold Hex.GraphIso.Nauty.mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem setRep_addElt {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) {c : Nat}
    (hc : c < n) : SetRep (addElt a c) M (s.insert c) := by
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_insert_of_lt s hc, ← h.2 u hu]
  simp only [SetwordsMem, addElt, upd, bit_eq]
  by_cases hw : u / 64 = c / 64
  · rw [ite_eq_left hw, BitVec.getMsbD_or,
      getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hw]
    by_cases huc : u = c
    · subst huc; simp
    · have : u % 64 ≠ c % 64 := fun h' => huc (by omega)
      simp [this, Ne.symm huc]
  · rw [ite_eq_right hw]
    have : c ≠ u := fun h' => hw (by rw [h'])
    simp [this]

theorem setRep_delElt {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) (c : Nat) :
    SetRep (delElt a c) M (s.erase c) := by
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_erase, ← h.2 u hu]
  simp only [SetwordsMem, delElt, upd, bit_eq]
  by_cases hw : u / 64 = c / 64
  · rw [ite_eq_left hw, BitVec.getMsbD_and, BitVec.getMsbD_not,
      getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hw]
    by_cases huc : u = c
    · subst huc; simp
    · have : u % 64 ≠ c % 64 := fun h' => huc (by omega)
      simp [this, Ne.symm huc, Nat.mod_lt u (by decide : 64 > 0)]
  · rw [ite_eq_right hw]
    have : c ≠ u := fun h' => hw (by rw [h'])
    simp [this]

theorem and_bitAt_ne (x : BitVec 64) {j : Nat} (hj : j < 64) :
    (x &&& bitAt j != 0) = x.getMsbD j := by
  by_cases hx : x.getMsbD j
  · rw [hx]
    have : x &&& bitAt j ≠ 0 := fun h0 => by
      have := congrArg (fun y => y.getMsbD j) h0
      simp [BitVec.getMsbD_and, getMsbD_bitAt hj hj, hx] at this
    simpa using this
  · simp only [Bool.not_eq_true] at hx
    rw [hx]
    have : x &&& bitAt j = 0 := by
      apply BitVec.eq_of_getMsbD_eq
      intro i hi
      rw [BitVec.getMsbD_and, getMsbD_bitAt hj hi]
      by_cases hij : i = j
      · subst hij; simp [hx]
      · simp [hij]
    simp [this]

theorem isElt_eq {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) {c : Nat}
    (hc : c < 64 * M) : isElt a c = s.mem c := by
  rw [← h.2 c hc]
  simp only [isElt, bit_eq, SetwordsMem]
  exact and_bitAt_ne _ (Nat.mod_lt _ (by decide))

/-! ## Counting common bits -/

theorem cpopNatRec_eq_countP (x : BitVec 64) :
    ∀ k acc, x.cpopNatRec k acc = acc + (List.range k).countP fun i => x.getLsbD i
  | 0, acc => by simp [BitVec.cpopNatRec]
  | k + 1, acc => by
    rw [BitVec.cpopNatRec_succ, cpopNatRec_eq_countP x k, List.range_succ, List.countP_append]
    cases hk : x.getLsbD k <;> simp [hk] <;> omega

theorem cpop_msb (x : BitVec 64) :
    x.cpop.toNat = (List.range 64).countP fun j => x.getMsbD j := by
  rw [BitVec.toNat_cpop, cpopNatRec_eq_countP, Nat.zero_add]
  have h1 : ((List.range 64).countP fun i => x.getLsbD i) =
      (List.range 64).countP ((fun j => x.getMsbD j) ∘ fun i => 0 + 64 - 1 - i) := by
    apply List.countP_congr
    intro i hi
    have hi := List.mem_range.mp hi
    simp only [BitVec.getLsbD_eq_getMsbD, Function.comp, hi, decide_true, Bool.true_and]
  rw [h1, ← List.countP_map, ← List.reverse_range', List.countP_reverse, ← List.range_eq_range']

theorem countP_words' (f : Nat → Bool) :
    ∀ M, (List.range (64 * M)).countP f =
      ((List.range M).map fun w => (List.range 64).countP fun j => f (64 * w + j)).sum
  | 0 => by simp
  | M + 1 => by
    rw [show 64 * (M + 1) = 64 * M + 64 by omega, List.range_add, List.countP_append,
      countP_words' f M, List.range_succ (n := M), List.map_append, List.sum_append, List.countP_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl

/-- The common bits of `k` words of `a` and `b`. -/
def wsum (a b : Nat → BitVec 64) (k : Nat) : Nat :=
  ((List.range k).map fun w => (a w &&& b w).cpop.toNat).sum

theorem wsum_cardInter {n M : Nat} {a b : Nat → BitVec 64} {s t : VSet n}
    (hs : SetRep a M s) (ht : SetRep b M t) : wsum a b M = s.cardInter t := by
  rw [wsum, VSet.cardInter_eq, VSet.card_eq_countBelow, VSet.countBelow]
  have hn := hs.1
  have hsplit : (List.range (64 * M)).countP (s.inter t).mem =
      (List.range n).countP (s.inter t).mem := by
    rw [show 64 * M = n + (64 * M - n) by omega, List.range_add, List.countP_append,
      List.countP_map]
    have h0 : List.countP ((s.inter t).mem ∘ fun x => n + x) (List.range (64 * M - n)) = 0 :=
      List.countP_eq_zero.mpr fun v _ hv => by
        rw [Function.comp_apply] at hv
        exact absurd (VSet.mem_lt hv) (by omega)
    rw [h0, Nat.add_zero]
  rw [← hsplit, countP_words']
  congr 1
  apply List.map_congr_left
  intro w hw
  have hw := List.mem_range.mp hw
  rw [cpop_msb]
  apply List.countP_congr
  intro j hj
  have hj := List.mem_range.mp hj
  have hv : 64 * w + j < 64 * M := by omega
  have e1 : (64 * w + j) / 64 = w := by omega
  have e2 : (64 * w + j) % 64 = j := by omega
  rw [VSet.mem_inter, ← hs.2 _ hv, ← ht.2 _ hv]
  simp only [SetwordsMem, e1, e2, BitVec.getMsbD_and]

theorem wsum_succ (a b : Nat → BitVec 64) (k : Nat) :
    wsum a b (k + 1) = wsum a b k + (a k &&& b k).cpop.toNat := by
  simp [wsum, List.range_succ]

theorem wsum_add (a b : Nat → BitVec 64) (lo : Nat) :
    ∀ w, wsum a b (lo + w) = wsum a b lo + wsum (fun j => a (lo + j)) (fun j => b (lo + j)) w
  | 0 => by simp [wsum]
  | w + 1 => by
    rw [← Nat.add_assoc, wsum_succ, wsum_add a b lo w, wsum_succ, Nat.add_assoc]

theorem wsum_zero {a b : Nat → BitVec 64} (lo : Nat) :
    ∀ w, (∀ j < w, a (lo + j) = 0) → wsum (fun j => a (lo + j)) (fun j => b (lo + j)) w = 0
  | 0, _ => by simp [wsum]
  | w + 1, h => by
    rw [wsum_succ, wsum_zero lo w fun j hj => h j (by omega), h w (by omega)]
    simp

/-- The common bits over the window `[lo, lo + w)` are those of the first `M`
words when `a` is zero outside the window. -/
theorem wsum_window {a b : Nat → BitVec 64} {lo w M : Nat} (hM : lo + w ≤ M)
    (hz : ∀ j < M, (j < lo ∨ lo + w ≤ j) → a j = 0) :
    wsum (fun j => a (lo + j)) (fun j => b (lo + j)) w = wsum a b M := by
  have e : M = lo + w + (M - (lo + w)) := by omega
  rw [e, wsum_add, wsum_add]
  have h1 : wsum a b lo = 0 := by
    have := wsum_zero (a := a) (b := b) 0 lo fun j hj => by simpa using hz j (by omega) (.inl (by omega))
    simpa using this
  have h2 := wsum_zero (a := a) (b := b) (lo + w) (M - (lo + w)) fun j hj =>
    hz _ (by omega) (.inr (by omega))
  rw [h1, h2]
  simp

/-! ## The fixed inputs -/

/-- What the model's read-only inputs represent: the graph rows, the splitter
set `ws` and its word window. -/
structure Hyp {n : Nat} (ctx : Ctx n) (ws : VSet n) (level : Nat) (P : Par) : Prop where
  n_eq : P.n = n
  level_eq : P.level = level
  graph : ∀ v < n, SetRep (fun w => P.g (v * P.m + w)) P.m ctx.g[v]!
  workset : SetRep P.ws P.m ws
  window : ∀ j < P.m, (j < P.wlo ∨ P.wlo + P.wn ≤ j) → P.ws j = 0
  wlo_wn : P.wlo + P.wn ≤ P.m

theorem rowCount_eq {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    (H : Hyp ctx ws level P) {v : Nat} (hv : v < n) : rowCount P v = ws.cardInter ctx.g[v]! := by
  have h1 : rowCount P v = wsum (fun j => P.ws (P.wlo + j))
      (fun j => (fun w => P.g (v * P.m + w)) (P.wlo + j)) P.wn := by
    simp only [rowCount, wsum, Nat.add_assoc]
  rw [h1]
  exact (wsum_window (b := fun w => P.g (v * P.m + w)) H.wlo_wn H.window).trans
    (wsum_cardInter H.workset (H.graph v hv))

/-- The model's state holds HexGraphIso's. -/
structure Rel {n : Nat} (P : Par) (s : St) (st : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = st.lab[i]!
  ptn : ∀ i < n, s.ptn i = st.ptn[i]!
  active : SetRep s.active P.m st.active
  numcells : s.numcells = st.numcells
  hint : s.hint = st.hint
  maxpos : s.maxpos = st.maxpos
  longcode : s.longcode = st.longcode

/-! ## Extrema -/

abbrev cmin (cs : List Nat) : Nat := cs.foldl Nat.min (cs.headD 0)
abbrev cmax (cs : List Nat) : Nat := cs.foldl Nat.max (cs.headD 0)

theorem foldl_min_le : ∀ (l : List Nat) (a : Nat), l.foldl Nat.min a ≤ a ∧
    ∀ x ∈ l, l.foldl Nat.min a ≤ x
  | [], a => ⟨Nat.le_refl _, by simp⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_min_le l (Nat.min a y)
    have e1 : Nat.min a y ≤ a := Nat.min_le_left a y
    have e2 : Nat.min a y ≤ y := Nat.min_le_right a y
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

theorem le_foldl_max : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl Nat.max a ∧
    ∀ x ∈ l, x ≤ l.foldl Nat.max a
  | [], a => ⟨Nat.le_refl _, by simp⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (Nat.max a y)
    have e1 : a ≤ Nat.max a y := Nat.le_max_left a y
    have e2 : y ≤ Nat.max a y := Nat.le_max_right a y
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

theorem foldl_max_le {B : Nat} : ∀ (l : List Nat) (a : Nat), a ≤ B → (∀ x ∈ l, x ≤ B) →
    l.foldl Nat.max a ≤ B
  | [], _, ha, _ => ha
  | y :: l, a, ha, hl => by
    simp only [List.foldl_cons]
    exact foldl_max_le l _ (Nat.max_le.2 ⟨ha, hl y (by simp)⟩) fun x hx => hl x (by simp [hx])

theorem cmin_le {cs : List Nat} {c : Nat} (h : c ∈ cs) : cmin cs ≤ c :=
  (foldl_min_le cs _).2 c h

theorem le_cmax {cs : List Nat} {c : Nat} (h : c ∈ cs) : c ≤ cmax cs :=
  (le_foldl_max cs _).2 c h

/-- The model's minimum, seeded with `n + 1`. -/
theorem foldl_min_seed {cs : List Nat} {n : Nat} (hne : cs ≠ []) (hle : ∀ x ∈ cs, x ≤ n) :
    cs.foldl min (n + 1) = cmin cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c l =>
    have hc : min (n + 1) c = c := Nat.min_eq_right (by have := hle c (by simp); omega)
    simp only [List.foldl_cons, List.headD_cons, Nat.min_self]
    rw [hc]

/-- The model's maximum, seeded with `0`. -/
theorem foldl_max_seed {cs : List Nat} (hne : cs ≠ []) : cs.foldl max 0 = cmax cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c l =>
    simp only [List.foldl_cons, List.headD_cons, Nat.max_self, Nat.zero_max]

/-! ## The member loop -/

theorem members_eq (P : Par) (lab : Nat → Int) :
    ∀ k i count bmin bmax, members P lab k i count bmin bmax =
      (fun j => if i ≤ j ∧ j < i + k then (rowCount P (lab j).toNat : Int) else count j,
       ((List.range k).map fun o => rowCount P (lab (i + o)).toNat).foldl min bmin,
       ((List.range k).map fun o => rowCount P (lab (i + o)).toNat).foldl max bmax)
  | 0, i, count, bmin, bmax => by
    simp only [members, List.range_zero, List.map_nil, List.foldl_nil, Prod.mk.injEq, and_true]
    funext j
    rw [ite_eq_right (by omega)]
  | k + 1, i, count, bmin, bmax => by
    rw [members, members_eq P lab k (i + 1)]
    have hr : (List.range (k + 1)).map (fun o => rowCount P (lab (i + o)).toNat) =
        rowCount P (lab i).toNat ::
          (List.range k).map (fun o => rowCount P (lab (i + 1 + o)).toNat) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      exact congrArg _ (List.map_congr_left fun o _ => by
        simp only [Function.comp]; rw [show i + (o + 1) = i + 1 + o by omega])
    rw [hr]
    simp only [List.foldl_cons, Prod.mk.injEq, and_true]
    funext j
    simp only [upd]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = i
      · subst h2; rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem counts_eq {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    (H : Hyp ctx ws level P) {s : St} {st : RefineSt n} (hr : Rel P s st)
    (hlab : ∀ i < n, st.lab[i]! < n) {cell1 cell2 : Nat} (h2n : cell2 < n) :
    ((List.range (cell2 + 1 - cell1)).map fun o => rowCount P (s.lab (cell1 + o)).toNat) =
      countsOf ctx st.lab ws cell1 cell2 := by
  rw [countsOf]
  apply List.map_congr_left
  intro o ho
  have ho := List.mem_range.mp ho
  rw [hr.lab _ (by omega), Int.toNat_natCast, rowCount_eq H (hlab _ (by omega))]

theorem countsOf_le' {n : Nat} (ctx : Ctx n) (lab : Array Nat) (ws : VSet n) (cell1 cell2 : Nat) :
    ∀ x ∈ countsOf ctx lab ws cell1 cell2, x ≤ n := by
  intro x hx
  simp only [countsOf, List.mem_map] at hx
  obtain ⟨o, _, rfl⟩ := hx
  rw [VSet.cardInter_eq]
  exact VSet.card_le _

/-! ## Zeroing and filling the buckets -/

theorem zero_eq : ∀ (bucket : Nat → Int) (k i : Nat),
    zero bucket k i = fun j => if i ≤ j ∧ j < i + k then 0 else bucket j
  | bucket, 0, i => by
    funext j; rw [zero, ite_eq_right (by omega)]
  | bucket, k + 1, i => by
    rw [zero, zero_eq _ k (i + 1)]
    funext j
    simp only [upd]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = i
      · subst h2; rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem fill_eq (count : Nat → Int) : ∀ (bucket : Nat → Int) (k i : Nat),
    fill count bucket k i = fun j =>
      bucket j + ((List.range k).countP fun o => (count (i + o)).toNat == j : Nat)
  | bucket, 0, i => by
    funext j; simp [fill]
  | bucket, k + 1, i => by
    rw [fill, fill_eq count _ k (i + 1)]
    funext j
    simp only [upd]
    rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
    have : (List.range k).countP ((fun o => (count (i + o)).toNat == j) ∘ Nat.succ) =
        (List.range k).countP fun o => (count (i + 1 + o)).toNat == j := by
      apply List.countP_congr
      intro o _
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show i + (o + 1) = i + 1 + o by omega]
    rw [this, Nat.add_zero]
    by_cases h : j = (count i).toNat
    · rw [ite_eq_left h, h]; simp; omega
    · rw [ite_eq_right h]
      have : ((count i).toNat == j) = false := by simp; omega
      simp [this]

end NautyVerified.RefineCells
