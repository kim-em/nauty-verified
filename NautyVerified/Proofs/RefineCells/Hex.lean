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

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Spec.Ntc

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

/-! ## The group scan -/

theorem scanStep_zero (level : Int) (cell1 cell2 i : Nat) (s : Scan) (h : s.bucket i = 0) :
    scanStep level cell1 cell2 i s = s := by
  simp [scanStep, h]

theorem scanStep_pos (level : Int) (cell1 cell2 i : Nat) (s : Scan) {m : Nat}
    (h : s.bucket i = (m : Int)) (hm : 0 < m) :
    let r := scanStep level cell1 cell2 i s
    r.c1 = s.c1 + m ∧
    r.maxcell = (if (m : Int) > s.maxcell then (m : Int) else s.maxcell) ∧
    r.bucket = upd s.bucket i s.c1 ∧
    r.longcode = RefineCells.mash s.longcode (i + s.c1.toNat) ∧
    r.maxpos = (if (m : Int) > s.maxcell then s.c1 else s.maxpos) ∧
    r.active = (if s.c1 ≠ (cell1 : Int) then addElt s.active s.c1.toNat else s.active) ∧
    r.hint = (if s.c1 ≠ (cell1 : Int) ∧ (m : Int) = 1 then s.c1 else s.hint) ∧
    r.numcells = (if s.c1 ≠ (cell1 : Int) then s.numcells + 1 else s.numcells) ∧
    r.ptn = (if s.c1 + m ≤ (cell2 : Int) then upd s.ptn (s.c1 + m - 1).toNat level else s.ptn) := by
  intro r
  have hm0 : ¬ (m : Int) = 0 := by omega
  have hsub : s.c1 + (m : Int) - s.c1 = m := by omega
  simp only [r, scanStep, h, hm0, ite_false, hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;>
    first | rfl | contradiction | (exfalso; omega) | simp_all

theorem windowStep_eq {n : Nat} (level cell1 cell2 v c1 k : Nat) (mc : Int) (s : RefineSt n) :
    let w := windowStep level cell1 cell2 v c1 (c1 + k) mc s
    w.lab = s.lab ∧
    w.longcode = Hex.GraphIso.Nauty.mash s.longcode (v + c1) ∧
    w.maxpos = (if Int.ofNat k > mc then c1 else s.maxpos) ∧
    w.active = (if (c1 != cell1) = true then s.active.insert c1 else s.active) ∧
    w.numcells = (if (c1 != cell1) = true then s.numcells + 1 else s.numcells) ∧
    w.hint = (if (c1 != cell1) = true ∧ (k == 1) = true then c1 else s.hint) ∧
    w.ptn = (if c1 + k ≤ cell2 then s.ptn.set! (c1 + k - 1) level else s.ptn) := by
  intro w
  have hk : c1 + k - c1 = k := by omega
  simp only [w, windowStep, hk]
  by_cases h1 : Int.ofNat k > mc <;> by_cases h2 : (c1 != cell1) = true <;>
    by_cases h3 : (k == 1) = true <;> by_cases h4 : c1 + k ≤ cell2 <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, Bool.false_eq_true, and_self, and_true,
      and_false] <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The scan against `windowScan` -/

theorem placed_full {cs : List Nat} {bmin : Nat} (hmin : ∀ x ∈ cs, bmin ≤ x) (k : Nat) :
    placed cs.toArray bmin cs.toArray.size k = multOf cs (bmin + k) := by
  rw [placed_eq_take_countP _ _ _ _ (Nat.le_refl _) (fun q hq => by
      simp only [List.size_toArray] at hq
      rw [show cs.toArray[q]! = cs[q]! by simp, getElem!_pos cs q hq]
      exact hmin _ (List.getElem_mem hq)),
    List.toList_toArray, List.take_of_length_le (by simp)]
  rfl

theorem baseOff_le (A : Array Nat) (bmin k : Nat) : baseOff A bmin k ≤ A.size := by
  rw [baseOff]
  exact Nat.le_trans List.countP_le_length (by simp)

theorem baseOff_zero (A : Array Nat) (bmin : Nat) : baseOff A bmin 0 = 0 := by
  simp [baseOff]

/-- The scan's state against `windowScan`'s, before the value `i`; `c1` and
`mc` are `windowScan`'s position and largest group so far. -/
structure SRel (n M level cell1 : Nat) (cs : List Nat) (bmin bmax : Nat) (st0 : RefineSt n)
    (i : Nat) (sc : Scan) (c1 : Nat) (mc : Int) (st : RefineSt n) : Prop where
  pos : sc.c1 = c1
  pos_eq : c1 = cell1 + baseOff cs.toArray bmin (i - bmin)
  maxcell : sc.maxcell = mc
  ptn : ∀ j < n, sc.ptn j = st.ptn[j]!
  psize : st.ptn.size = n
  active : SetRep sc.active M st.active
  numcells : sc.numcells = st.numcells
  hint : sc.hint = st.hint
  maxpos : sc.maxpos = st.maxpos
  longcode : sc.longcode = st.longcode
  todo : ∀ j, i ≤ j → j ≤ bmax → sc.bucket j = multOf cs j
  done : ∀ j, bmin ≤ j → j < i → 0 < multOf cs j →
    sc.bucket j = cell1 + baseOff cs.toArray bmin (j - bmin)
  lab : st.lab = st0.lab
  pkeep : ∀ j < n, st.ptn[j]! = st0.ptn[j]! ∨ st.ptn[j]! = level
  hint_lt : st.hint < n
  maxpos_lt : st.maxpos < n
  nc : st.numcells ≤ st0.numcells + (c1 - cell1)

theorem range_succ_map_add (i k : Nat) :
    (List.range (k + 1)).map (i + ·) = i :: (List.range k).map ((i + 1) + ·) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  exact congrArg _ (List.map_congr_left fun o _ => by simp only [Function.comp]; omega)

theorem scan_sim {n M level cell1 cell2 : Nat} {cs : List Nat} {bmin bmax : Nat} {st0 : RefineSt n}
    (hlen : cs.length = cell2 + 1 - cell1) (h12 : cell1 ≤ cell2) (h2n : cell2 < n)
    (hmin : ∀ x ∈ cs, bmin ≤ x) :
    ∀ (k i : Nat) (sc : Scan) (c1 : Nat) (mc : Int) (st : RefineSt n), bmin ≤ i →
      i + k = bmax + 1 → SRel n M level cell1 cs bmin bmax st0 i sc c1 mc st →
      ∃ c1' mc', SRel n M level cell1 cs bmin bmax st0 (i + k)
        (scan (level : Int) cell1 cell2 k i sc) c1' mc'
        (windowScan level cell1 cell2 cs ((List.range k).map (i + ·)) c1 mc st)
  | 0, i, sc, c1, mc, st, _, _, h => ⟨c1, mc, by simpa [scan, windowScan] using h⟩
  | k + 1, i, sc, c1, mc, st, hi, hk, h => by
    have hA : cs.toArray.size = cell2 + 1 - cell1 := by simp [hlen]
    have hb := h.todo i (Nat.le_refl _) (by omega)
    have hbo : baseOff cs.toArray bmin (i + 1 - bmin) = baseOff cs.toArray bmin (i - bmin) +
        multOf cs i := by
      rw [show i + 1 - bmin = (i - bmin) + 1 by omega, baseOff_succ, placed_full hmin,
        show bmin + (i - bmin) = i by omega]
    have hle := baseOff_le cs.toArray bmin (i + 1 - bmin)
    rw [scan, range_succ_map_add, windowScan, show i + (k + 1) = (i + 1) + k by omega]
    by_cases hm : multOf cs i > 0
    · rw [ite_eq_left hm]
      generalize hmv : multOf cs i = m at *
      have hc1 := h.pos_eq
      have hcm : c1 + m ≤ cell2 + 1 := by omega
      have hcn : c1 < n := by omega
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := scanStep_pos (level : Int) cell1 cell2 i sc hb hm
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := windowStep_eq level cell1 cell2 i c1 m mc st
      refine scan_sim hlen h12 h2n hmin k (i + 1) _ (c1 + m) _ _ (by omega) (by omega) ?_
      have hsc := h.pos
      have hmc := h.maxcell
      have hptn := h.ptn
      have hps := h.psize
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e1, hsc]; push_cast; rfl
      · omega
      · rw [e2, hmc, Int.ofNat_eq_natCast]
      · intro j hj
        rw [e9, f7, hsc]
        by_cases hc : c1 + m ≤ cell2
        · rw [ite_eq_left (by omega), ite_eq_left hc]
          simp only [upd]
          by_cases hjc : j = c1 + m - 1
          · rw [ite_eq_left (by omega), hjc, Array.getElem!_set!_self _ _ _ (by omega)]
          · rw [ite_eq_right (by omega), Array.getElem!_set!_ne _ _ _ _ (Ne.symm hjc), hptn j hj]
        · rw [ite_eq_right (by omega), ite_eq_right hc, hptn j hj]
      · rw [f7]; split
        · rw [Array.size_set!, hps]
        · exact hps
      · rw [e6, f4, hsc]
        by_cases hcc : c1 = cell1
        · rw [ite_eq_right (by omega), ite_eq_right (by simp [hcc])]; exact h.active
        · rw [ite_eq_left (by omega), ite_eq_left (by simpa using hcc), Int.toNat_natCast]
          exact setRep_addElt h.active hcn
      · rw [e8, f5, hsc, h.numcells]
        by_cases hcc : c1 = cell1
        · rw [ite_eq_right (by omega), ite_eq_right (by simp [hcc])]
        · rw [ite_eq_left (by omega), ite_eq_left (by simpa using hcc)]; push_cast; rfl
      · rw [e7, f6, hsc, h.hint]
        by_cases hcc : c1 = cell1
        · rw [ite_eq_right (by omega), ite_eq_right (by simp [hcc])]
        · by_cases h1 : m = 1
          · rw [ite_eq_left (by omega), ite_eq_left (by simp [hcc, h1])]
          · rw [ite_eq_right (by omega), ite_eq_right (by simp [h1])]
      · rw [e5, f3, hsc, hmc, h.maxpos, Int.ofNat_eq_natCast]
        split <;> rfl
      · rw [e4, f2, hsc, h.longcode, Int.toNat_natCast, mash_eq]
      · intro j hj1 hj2
        rw [e3]; simp only [upd]
        rw [ite_eq_right (by omega)]
        exact h.todo j (by omega) hj2
      · intro j hj1 hj2 hj3
        rw [e3]; simp only [upd]
        by_cases hji : j = i
        · rw [ite_eq_left hji, hsc, hji, hc1]; push_cast; rfl
        · rw [ite_eq_right hji]; exact h.done j hj1 (by omega) hj3
      · rw [f1]; exact h.lab
      · intro j hj
        rw [f7]; split
        · by_cases hjc : j = c1 + m - 1
          · right; rw [hjc, Array.getElem!_set!_self _ _ _ (by omega)]
          · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hjc)]; exact h.pkeep j hj
        · exact h.pkeep j hj
      · rw [f6]; split
        · exact hcn
        · exact h.hint_lt
      · rw [f3]; split
        · exact hcn
        · exact h.maxpos_lt
      · rw [f5]; have := h.nc; split <;> omega
    · rw [ite_eq_right hm]
      have hm0 : multOf cs i = 0 := by omega
      rw [hm0] at hb
      rw [scanStep_zero _ _ _ _ _ (by simpa using hb)]
      refine scan_sim hlen h12 h2n hmin k (i + 1) _ c1 _ _ (by omega) (by omega) ?_
      exact { h with
        pos_eq := by rw [hbo, hm0, Nat.add_zero]; exact h.pos_eq
        todo := fun j hj1 hj2 => h.todo j (by omega) hj2
        done := fun j hj1 hj2 hj3 => h.done j hj1 (by
          rcases Nat.lt_or_ge j i with h' | h'
          · exact h'
          · exfalso; rw [show j = i by omega, hm0] at hj3; omega) hj3 }

end NautyVerified.RefineCells
