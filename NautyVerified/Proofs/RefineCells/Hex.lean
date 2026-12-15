import NautyVerified.Proofs.RefineCells.Corr
import NautyVerified.Proofs.RefineCells.Posp
import NautyVerified.Spec.Setwords
import NautyVerified.Spec.NtcPlace
import NautyVerified.Spec.Fmptn
import HexGraphIso.Nauty.Spec.Equivariance

/-!
# The model of `refine_cells` against HexGraphIso

`plain_refineNontrivial : RunPlainHex` (`Corr.lean`): on the state a `refine` pass for
a nontrivial splitter has after building `workset` and mashing the splitter size
into `longcode`, the plain walk `RefineCells.cellsPlain` succeeds on the model's domain and
leaves the state of HexGraphIso's `refineNontrivial`.
`refineNontrivial_bounds : BoundsHex` gives the bounds on that state the caller
needs to continue; it runs the same simulation on a model built from the state.

The proof follows the model loop by loop: the member loop computes `countsOf`
(`rowCount_eq`, the window holding all of the splitter's words), its extrema
seeded with `n + 1` and `0` are HexGraphIso's (`foldl_min_seed`), the bucket
scan replays `windowScan` (`scan_sim`), and placement plus copy-back give
`writeSegment ∘ segmentOf` (`place_sim`, `seg_at`). The walk on the current
`ptn` matches HexGraphIso's walk on the snapshot because a cell only writes
positions before its end (`COut.pout`).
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

/-- The model's state holds HexGraphIso's, with `P.m` words per set. -/
abbrev Rel {n : Nat} (P : Par) (s : St) (st : RefineSt n) : Prop := Corr P.m s st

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
    r.ptn = (if s.c1 + m ≤ (cell2 : Int) then upd s.ptn (s.c1 + m - 1).toNat level else s.ptn) ∧
    r.posp = upd s.posp s.c1.toNat (s.c1 + m - 1) := by
  intro r
  have hm0 : ¬ (m : Int) = 0 := by omega
  have hsub : s.c1 + (m : Int) - s.c1 = m := by omega
  simp only [r, scanStep, h, hm0, ite_false, hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;>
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
structure SRel (n M level cell1 cell2 : Nat) (cs : List Nat) (bmin bmax : Nat) (st0 : RefineSt n)
    (p0 : Nat → Int) (i : Nat) (sc : Scan) (c1 : Nat) (mc : Int) (st : RefineSt n) : Prop where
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
  pout : ∀ j < n, cell2 < j → st.ptn[j]! = st0.ptn[j]!
  hint_lt : st0.hint < n → st.hint < n
  maxpos_lt : st0.maxpos < n → st.maxpos < n
  nc : st.numcells ≤ st0.numcells + (c1 - cell1)
  code : st.longcode < 32768
  /-- On a cell `[cell1, cell2]` of `st0`, the cell ends the scan has recorded in `posp`. -/
  spos : Proofs.Refine.CellList.IsEnd st0.ptn level cell1 cell2 →
    ScanPosI st.ptn level cell1 cell2 c1 sc.posp
  pfix : ∀ c, (c < cell1 ∨ cell2 < c) → sc.posp c = p0 c

theorem range_succ_map_add (i k : Nat) :
    (List.range (k + 1)).map (i + ·) = i :: (List.range k).map ((i + 1) + ·) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  exact congrArg _ (List.map_congr_left fun o _ => by simp only [Function.comp]; omega)

theorem scan_sim {n M level cell1 cell2 : Nat} {cs : List Nat} {bmin bmax : Nat} {st0 : RefineSt n}
    {p0 : Nat → Int} (hlen : cs.length = cell2 + 1 - cell1) (h12 : cell1 ≤ cell2) (h2n : cell2 < n)
    (hmin : ∀ x ∈ cs, bmin ≤ x) :
    ∀ (k i : Nat) (sc : Scan) (c1 : Nat) (mc : Int) (st : RefineSt n), bmin ≤ i →
      i + k = bmax + 1 → SRel n M level cell1 cell2 cs bmin bmax st0 p0 i sc c1 mc st →
      ∃ c1' mc', SRel n M level cell1 cell2 cs bmin bmax st0 p0 (i + k)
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
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
        scanStep_pos (level : Int) cell1 cell2 i sc hb hm
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := windowStep_eq level cell1 cell2 i c1 m mc st
      refine scan_sim hlen h12 h2n hmin k (i + 1) _ (c1 + m) _ _ (by omega) (by omega) ?_
      have hsc := h.pos
      have hmc := h.maxcell
      have hptn := h.ptn
      have hps := h.psize
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · intro j hj hj2
        rw [f7]; split
        · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact h.pout j hj hj2
        · exact h.pout j hj hj2
      · intro h0; rw [f6]; split
        · exact hcn
        · exact h.hint_lt h0
      · intro h0; rw [f3]; split
        · exact hcn
        · exact h.maxpos_lt h0
      · rw [f5]; have := h.nc; split <;> omega
      · rw [f2]; exact mash_lt' _ _
      · intro hE
        rw [f7, e10, hsc]
        have := (h.spos hE).step (c2 := c1 + m) (by omega) (by omega) hcm
        rw [show ((c1 : Int) + (m : Int) - 1) = ((c1 + m - 1 : Nat) : Int) by omega, Int.toNat_natCast]
        exact this
      · intro c hc
        rw [e10, hsc]; simp only [upd]
        rw [ite_eq_right (by omega)]; exact h.pfix c hc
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

/-! ## Placement and copy-back -/

theorem copy_eq (workperm : Nat → Int) : ∀ (k i : Nat) (lab : Nat → Int),
    copy workperm k i lab = fun j => if i ≤ j ∧ j < i + k then workperm j else lab j
  | 0, i, lab => by funext j; rw [copy, ite_eq_right (by omega)]
  | k + 1, i, lab => by
    rw [copy, copy_eq workperm k (i + 1)]
    funext j
    simp only [upd]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = i
      · subst h2; rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem toArray_get (cs : List Nat) (o : Nat) : cs.toArray[o]! = cs[o]! := by simp

theorem multOf_pos {cs : List Nat} {o : Nat} (ho : o < cs.length) : 0 < multOf cs cs[o]! := by
  rw [multOf, List.countP_pos_iff]
  exact ⟨cs[o], List.getElem_mem ho, by rw [getElem!_pos cs o ho]; simp⟩

/-- The placement after `o` members. -/
structure PInv (cell1 : Nat) (cs : List Nat) (bmin bmax : Nat) (lab : Nat → Int) (o : Nat)
    (bucket workperm : Nat → Int) : Prop where
  bucket : ∀ v, bmin ≤ v → v ≤ bmax → 0 < multOf cs v →
    bucket v = (cell1 + baseOff cs.toArray bmin (v - bmin) + placed cs.toArray bmin o (v - bmin) : Nat)
  wp : ∀ o' < o, workperm (cell1 + destOff cs.toArray bmin o') = lab (cell1 + o')

theorem place_sim {cell1 : Nat} {cs : List Nat} {bmin bmax : Nat} {count lab : Nat → Int}
    (hmin : ∀ x ∈ cs, bmin ≤ x) (hmax : ∀ x ∈ cs, x ≤ bmax)
    (hcount : ∀ o < cs.length, count (cell1 + o) = (cs[o]! : Int)) :
    ∀ (k o : Nat) (bucket workperm : Nat → Int), o + k = cs.length →
      PInv cell1 cs bmin bmax lab o bucket workperm →
      PInv cell1 cs bmin bmax lab cs.length (place count lab k (cell1 + o) bucket workperm).1
        (place count lab k (cell1 + o) bucket workperm).2
  | 0, o, bucket, workperm, hk, h => by rw [Nat.add_zero] at hk; subst hk; exact h
  | k + 1, o, bucket, workperm, hk, h => by
    have ho : o < cs.length := by omega
    rw [place, show cell1 + o + 1 = cell1 + (o + 1) by omega]
    have hb : (count (cell1 + o)).toNat = cs[o]! := by rw [hcount o ho, Int.toNat_natCast]
    simp only [hb]
    have hmem : cs[o]! ∈ cs := by rw [getElem!_pos cs o ho]; exact List.getElem_mem ho
    have hp := h.bucket cs[o]! (hmin _ hmem) (hmax _ hmem) (multOf_pos ho)
    have hdo : cell1 + baseOff cs.toArray bmin (cs[o]! - bmin) +
        placed cs.toArray bmin o (cs[o]! - bmin) = cell1 + destOff cs.toArray bmin o := by
      rw [destOff, toArray_get]; omega
    rw [hdo] at hp
    refine place_sim hmin hmax hcount k (o + 1) _ _ (by omega) ⟨fun v hv1 hv2 hv3 => ?_, fun o' ho' => ?_⟩
    · simp only [upd]
      by_cases hv : v = cs[o]!
      · subst hv
        rw [ite_eq_left rfl, hp, placed_succ, toArray_get, ite_eq_left (by simp), hdo.symm]
        push_cast; omega
      · rw [ite_eq_right hv, h.bucket v hv1 hv2 hv3, placed_succ, toArray_get,
          ite_eq_right (by have := hmin _ hmem; simp only [beq_iff_eq]; omega), Nat.add_zero]
    · simp only [upd]
      rw [hp, Int.toNat_natCast]
      by_cases he : o' = o
      · subst he; rw [ite_eq_left rfl]
      · have hne := destOff_inj cs.toArray bmin (o := o') (o' := o) (by simp; omega) (by simp; omega) he
        rw [ite_eq_right (by omega)]
        exact h.wp o' (by omega)

/-! ## One cell -/

theorem nontrivialCell_eqc {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) {cell1 cell2 : Nat}
    (st : RefineSt n) (h12 : cell1 < cell2)
    (he : cmin (countsOf ctx st.lab ws cell1 cell2) = cmax (countsOf ctx st.lab ws cell1 cell2)) :
    nontrivialCell ctx level ws cell1 cell2 st =
      { st with longcode := (Hex.GraphIso.Nauty.mash st.longcode
          (cmin (countsOf ctx st.lab ws cell1 cell2) + cell1)) } := by
  rw [nontrivialCell, ite_eq_right (by simp; omega), ite_eq_left (by simp only [beq_iff_eq]; exact he)]

theorem nontrivialCell_nec {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) {cell1 cell2 : Nat}
    (st : RefineSt n) (h12 : cell1 < cell2)
    (he : cmin (countsOf ctx st.lab ws cell1 cell2) ≠ cmax (countsOf ctx st.lab ws cell1 cell2)) :
    nontrivialCell ctx level ws cell1 cell2 st =
      nontrivialFix cell1
        { windowScan level cell1 cell2 (countsOf ctx st.lab ws cell1 cell2)
            (countValues (countsOf ctx st.lab ws cell1 cell2)) cell1 (-1) st with
          lab := writeSegment st.lab cell1 (segmentOf st.lab cell1 (countsOf ctx st.lab ws cell1 cell2)
            (countValues (countsOf ctx st.lab ws cell1 cell2))) } := by
  rw [nontrivialCell, ite_eq_right (by simp; omega), ite_eq_right (by simp only [beq_iff_eq]; exact he)]
  simp only [windowScan_lab]

/-- The bounds one cell keeps, against the state `st0` before it. -/
structure COut (n level : Nat) (st0 st : RefineSt n) (cell2 k : Nat) : Prop where
  pkeep : ∀ j < n, st.ptn[j]! = st0.ptn[j]! ∨ st.ptn[j]! = level
  pout : ∀ j < n, cell2 < j → st.ptn[j]! = st0.ptn[j]!
  hint_lt : st0.hint < n → st.hint < n
  maxpos_lt : st0.maxpos < n → st.maxpos < n
  nc : st.numcells ≤ st0.numcells + k
  code : st.longcode < 32768

/-- On the cell's positions, the segment write-back is the placement. -/
theorem seg_at {lab : Array Nat} {cs : List Nat} {cell1 n : Nat} (hls : lab.size = n)
    (hc : cell1 + cs.length ≤ n) {o : Nat} (ho : o < cs.length) :
    (writeSegment lab cell1 (segmentOf lab cell1 cs (countValues cs)))[cell1 +
        destOff cs.toArray (cmin cs) o]! = lab[cell1 + o]! := by
  have hsz : cs.toArray.size = cs.length := by simp
  have hmem : ∀ q, q < cs.toArray.size → cmin cs ≤ cs.toArray[q]! := fun q hq => by
    rw [toArray_get, getElem!_pos cs q (by omega)]; exact cmin_le (List.getElem_mem _)
  have hbd : ∀ q, q < cs.toArray.size → cs.toArray[q]! - cmin cs < cmax cs + 1 - cmin cs :=
    fun q hq => by
      have h1 := hmem q hq
      rw [toArray_get, getElem!_pos cs q (by omega)] at h1 ⊢
      have := le_cmax (List.getElem_mem (l := cs) (by omega : q < cs.length))
      omega
  have hcv : countValues cs.toArray.toList =
      (List.range (cmax cs + 1 - cmin cs)).map (cmin cs + ·) := by
    rw [List.toList_toArray]; rfl
  have hlen := seg_length lab cs.toArray cell1 (cmin cs) _ hmem hbd hcv
  rw [List.toList_toArray] at hlen
  have hlt := destOff_lt cs.toArray (cmin cs) _ hbd o (by omega)
  have hw := writeSegment_getElem! (segmentOf lab cell1 cs (countValues cs)) lab cell1
    (destOff cs.toArray (cmin cs) o) (by omega) (by omega)
  rw [hw]
  have hp := segmentOf_getElem!_placement lab cs.toArray cell1 (cmin cs) _ o hcv hmem (by omega)
    (hbd o (by omega))
  rw [List.toList_toArray] at hp
  exact hp

/-- `windowScan` writes `ptn` only on `[cell1, cell2)`. -/
theorem windowScan_ptn_out3 {n : Nat} (level cell1 cell2 : Nat) (counts : List Nat) {j : Nat} :
    ∀ (vs : List Nat) (c1 : Nat) (mc : Int) (s : RefineSt n), cell1 ≤ c1 →
      (j < cell1 ∨ cell2 ≤ j) →
      (windowScan level cell1 cell2 counts vs c1 mc s).ptn[j]! = s.ptn[j]!
  | [], _, _, _, _, _ => rfl
  | v :: vs, c1, mc, s, h1, hj => by
    rw [windowScan]
    split
    · rw [windowScan_ptn_out3 level cell1 cell2 counts vs _ _ _ (by omega) hj]
      obtain ⟨-, -, -, -, -, -, e7⟩ := windowStep_eq level cell1 cell2 v c1 (multOf counts v) mc s
      rw [e7]; split
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
      · rfl
    · exact windowScan_ptn_out3 level cell1 cell2 counts vs c1 mc s h1 hj

theorem cell_sim {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    (H : Hyp ctx ws level P) {s : St} {st : RefineSt n} (hr : Rel P s st) (hok : StOk n level st)
    {cell1 cell2 : Nat} (h12 : cell1 < cell2) (h2n : cell2 < n)
    (hc : st.longcode < 32768) :
    ∃ s', cell P cell1 cell2 s = some s' ∧ Rel P s' (nontrivialCell ctx level ws cell1 cell2 st) ∧
      COut n level st (nontrivialCell ctx level ws cell1 cell2 st) cell2 (cell2 + 1 - cell1) ∧
      (Proofs.Refine.CellList.IsEnd st.ptn level cell1 cell2 →
        Proofs.Refine.CellList.Start st.ptn level cell1 → PospI s.posp st.ptn level n →
        PospI s'.posp (nontrivialCell ctx level ws cell1 cell2 st).ptn level n) := by
  have hlab : ∀ i < n, st.lab[i]! < n := fun i hi =>
    hok.labOk i (by rw [hok.labSize]; exact hi)
  have hL := counts_eq H hr hlab (cell1 := cell1) h2n
  generalize hcs : countsOf ctx st.lab ws cell1 cell2 = cs at hL
  have hlen : cs.length = cell2 + 1 - cell1 := by rw [← hcs, countsOf_length]
  have hne : cs ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
  have hcle : ∀ x ∈ cs, x ≤ n := by rw [← hcs]; exact countsOf_le' ctx st.lab ws cell1 cell2
  have hBn : cmax cs ≤ n := foldl_max_le cs _ (by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c l => exact hcle c (by simp)) hcle
  have hAB : cmin cs ≤ cmax cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c l => exact Nat.le_trans (cmin_le (by simp)) (le_cmax (c := c) (by simp))
  have hcount : ∀ o < cs.length,
      (fun j => if cell1 ≤ j ∧ j < cell1 + (cell2 + 1 - cell1) then
        ((rowCount P (s.lab j).toNat : Nat) : Int) else s.count j) (cell1 + o) = (cs[o]! : Int) := by
    intro o ho
    simp only
    rw [ite_eq_left (by omega), ← hL, getElem!_pos _ o (by simp; omega)]
    simp
  unfold cell
  dsimp only
  rw [members_eq]
  dsimp only
  rw [hL, H.n_eq, foldl_min_seed hne hcle, foldl_max_seed hne]
  generalize (fun j => if cell1 ≤ j ∧ j < cell1 + (cell2 + 1 - cell1) then
      ((rowCount P (s.lab j).toNat : Nat) : Int) else s.count j) = count at hcount ⊢
  by_cases hE : cmin cs = cmax cs
  · rw [ite_eq_left hE]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [nontrivialCell_eqc ctx level ws st h12 (hcs ▸ hE), hcs]
      exact { hr with longcode := by simp only; rw [hr.longcode, mash_eq] }
    · rw [nontrivialCell_eqc ctx level ws st h12 (hcs ▸ hE)]
      exact ⟨fun j _ => .inl rfl, fun j _ _ => rfl, id, id, Nat.le_add_right _ _, mash_lt' _ _⟩
    · intro _ _ hP
      rw [nontrivialCell_eqc ctx level ws st h12 (hcs ▸ hE)]
      exact hP
  · rw [ite_eq_right hE, ite_eq_right (by omega)]
    refine ⟨_, rfl, ?_⟩
    have hmin : ∀ x ∈ cs, cmin cs ≤ x := fun x hx => cmin_le hx
    have hmax : ∀ x ∈ cs, x ≤ cmax cs := fun x hx => le_cmax hx
    -- the scan
    have hS0 : SRel n P.m level cell1 cell2 cs (cmin cs) (cmax cs) st s.posp (cmin cs)
        { c1 := cell1, maxcell := -1,
          bucket := fill count (zero s.bucket (cmax cs + 1 - cmin cs) (cmin cs))
            (cell2 + 1 - cell1) cell1,
          ptn := s.ptn, active := s.active, numcells := s.numcells, hint := s.hint,
          maxpos := s.maxpos, longcode := s.longcode, posp := s.posp } cell1 (-1) st :=
      { pos := rfl
        pos_eq := by rw [Nat.sub_self, baseOff_zero, Nat.add_zero]
        maxcell := rfl
        ptn := hr.ptn
        psize := hok.ptnSize
        active := hr.active
        numcells := hr.numcells
        hint := hr.hint
        maxpos := hr.maxpos
        longcode := hr.longcode
        todo := fun j hj1 hj2 => by
          simp only
          rw [fill_eq, zero_eq]
          dsimp only
          rw [ite_eq_left (by omega), Int.zero_add]
          have : ((List.range (cell2 + 1 - cell1)).countP fun o => (count (cell1 + o)).toNat == j) =
              (List.range cs.length).countP fun o => cs[o]! == j := by
            rw [hlen]
            apply List.countP_congr
            intro o ho
            rw [hcount o (by simp at ho; omega), Int.toNat_natCast]
          rw [this, countP_range_getElem! cs (· == j) cs.length (Nat.le_refl _),
            List.take_of_length_le (Nat.le_refl _)]
          rfl
        done := fun j hj1 hj2 _ => absurd hj2 (by omega)
        lab := rfl
        pkeep := fun j _ => .inl rfl
        pout := fun j _ _ => rfl
        hint_lt := id
        maxpos_lt := id
        nc := by omega
        code := hc
        spos := ScanPosI.init
        pfix := fun _ _ => rfl }
    obtain ⟨c1', mc', hS⟩ := scan_sim (M := P.m) (level := level) hlen (by omega) h2n hmin
      (cmax cs + 1 - cmin cs) (cmin cs) _ cell1 (-1) st (Nat.le_refl _) (by omega) hS0
    rw [H.level_eq]
    generalize scan (level : Int) cell1 cell2 (cmax cs + 1 - cmin cs) (cmin cs) _ = r at hS
    have hcv : (List.range (cmax cs + 1 - cmin cs)).map (cmin cs + ·) = countValues cs := rfl
    rw [hcv] at hS
    generalize hst1 : windowScan level cell1 cell2 cs (countValues cs) cell1 (-1) st = st1 at hS
    -- the placement
    have hP0 : PInv cell1 cs (cmin cs) (cmax cs) s.lab 0 r.bucket s.workperm :=
      ⟨fun v hv1 hv2 hv3 => by
        rw [placed_zero, Nat.add_zero]; exact hS.done v hv1 (by omega) hv3,
       fun o' ho' => absurd ho' (by omega)⟩
    have hP := place_sim hmin hmax hcount (cs.length) 0 r.bucket s.workperm (by omega) hP0
    simp only [Nat.add_zero] at hP
    rw [hlen] at hP
    generalize place count s.lab (cell2 + 1 - cell1) cell1 r.bucket s.workperm = pr at hP
    have hnc := nontrivialCell_nec ctx level ws st h12 (hcs ▸ hE)
    rw [hcs, hst1] at hnc
    rw [hnc]
    have hfx : ∀ s : RefineSt n, (nontrivialFix cell1 s).ptn = s.ptn ∧
        (nontrivialFix cell1 s).numcells = s.numcells ∧ (nontrivialFix cell1 s).hint = s.hint ∧
        (nontrivialFix cell1 s).maxpos = s.maxpos ∧ (nontrivialFix cell1 s).longcode = s.longcode ∧
        (nontrivialFix cell1 s).lab = s.lab ∧
        (nontrivialFix cell1 s).active = if ¬ s.active.mem cell1 = true then
          (s.active.insert cell1).erase s.maxpos else s.active :=
      fun s => by simp only [nontrivialFix]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hfx { st1 with
      lab := writeSegment st.lab cell1 (segmentOf st.lab cell1 cs (countValues cs)) }
    have hlab1 : ∀ i < n, (copy pr.2 (cell2 + 1 - cell1) cell1 s.lab) i =
        (writeSegment st.lab cell1 (segmentOf st.lab cell1 cs (countValues cs)))[i]! := by
      intro i hi
      rw [copy_eq]
      simp only
      by_cases hin : cell1 ≤ i ∧ i < cell1 + (cell2 + 1 - cell1)
      · rw [ite_eq_left hin]
        have hsz : cs.toArray.size = cs.length := by simp
        have hbd : ∀ q, q < cs.toArray.size → cs.toArray[q]! - cmin cs < cmax cs + 1 - cmin cs :=
          fun q hq => by
            rw [toArray_get, getElem!_pos cs q (by omega)]
            have := le_cmax (List.getElem_mem (l := cs) (by omega : q < cs.length))
            omega
        obtain ⟨o, ho, hoj⟩ := destOff_surj cs.toArray (cmin cs) _ hbd (i - cell1) (by omega)
        have hi' : i = cell1 + destOff cs.toArray (cmin cs) o := by omega
        rw [hi', hP.wp o (by omega), seg_at hok.labSize (by omega) (by omega),
          hr.lab _ (by omega)]
      · rw [ite_eq_right hin, writeSegment_outside _ _ _ _ (by
          rw [seg_length st.lab cs.toArray cell1 (cmin cs) (cmax cs + 1 - cmin cs)]
          · simp; omega
          · intro q hq; rw [toArray_get, getElem!_pos cs q (by simp at hq; omega)]
            exact cmin_le (List.getElem_mem _)
          · intro q hq; simp only [List.size_toArray] at hq
            rw [toArray_get, getElem!_pos cs q hq]
            have := le_cmax (List.getElem_mem (l := cs) hq)
            have := cmin_le (List.getElem_mem (l := cs) hq)
            omega
          · rw [List.toList_toArray]; rfl), hr.lab i hi]
    have hcm : cell1 < 64 * P.m := by have := hS.active.1; omega
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi; rw [g6]; exact hlab1 i hi
    · intro i hi; rw [g1]; exact hS.ptn i hi
    · rw [g7]
      simp only
      rw [isElt_eq hS.active hcm]
      by_cases hmem : st1.active.mem cell1 = true
      · rw [ite_eq_left hmem, ite_eq_right (by simp [hmem])]; exact hS.active
      · rw [ite_eq_right hmem, ite_eq_left hmem, hS.maxpos, Int.toNat_natCast]
        exact setRep_delElt (setRep_addElt hS.active (by omega)) _
    · rw [g2]; exact hS.numcells
    · rw [g3]; exact hS.hint
    · rw [g4]; exact hS.maxpos
    · rw [g5]; exact hS.longcode
    · have hc1' := hS.pos_eq
      have := baseOff_le cs.toArray (cmin cs) (cmin cs + (cmax cs + 1 - cmin cs) - cmin cs)
      simp only [List.size_toArray] at this
      refine ⟨fun j hj => ?_, fun j hj hj2 => ?_, ?_, ?_, ?_, ?_⟩
      · rw [g1]; exact hS.pkeep j hj
      · rw [g1]; exact hS.pout j hj hj2
      · intro h0; rw [g3]; exact hS.hint_lt h0
      · intro h0; rw [g4]; exact hS.maxpos_lt h0
      · rw [g2]; have := hS.nc; simp only at this ⊢; omega
      · rw [g5]; exact hS.code
    · intro hE hs hP
      have hfull : baseOff cs.toArray (cmin cs) (cmin cs + (cmax cs + 1 - cmin cs) - cmin cs) =
          cs.length := by
        unfold baseOff
        rw [List.countP_eq_length.mpr (fun o ho => ?_)]
        · simp
        · have ho' : o < cs.length := by simpa using ho
          rw [toArray_get, getElem!_pos cs o ho']
          have := le_cmax (List.getElem_mem (l := cs) ho')
          have := cmin_le (List.getElem_mem (l := cs) ho')
          simp only [decide_eq_true_eq]; omega
      have hc1' : c1' = cell2 + 1 := by have := hS.pos_eq; omega
      have hsp := hS.spos hE
      rw [hc1'] at hsp
      rw [g1]
      refine hP.cell hs (by rw [hS.psize, hok.ptnSize]) (fun i hi => ?_) (fun c _ hc => hS.pfix c hc)
        hsp.all
      rw [← hst1]
      exact windowScan_ptn_out3 level cell1 cell2 cs _ cell1 (-1) st (Nat.le_refl _) hi

/-! ## The cell walk -/

theorem cellEnd_eq {n : Nat} (f : Nat → Int) (ptn0 : Array Nat) (level c1 : Nat)
    (hf : ∀ j, c1 ≤ j → j < n → f j = (ptn0[j]! : Int)) :
    ∀ fuel j, c1 ≤ j → j + fuel ≤ n →
      RefineCells.cellEnd f (level : Int) fuel j = Hex.GraphIso.Nauty.cellEnd.go ptn0 level fuel j
  | 0, j, _, _ => rfl
  | fuel + 1, j, hj, hjn => by
    rw [RefineCells.cellEnd, Hex.GraphIso.Nauty.cellEnd.go, hf j hj (by omega)]
    by_cases h : ptn0[j]! > level
    · rw [ite_eq_left (by omega), ite_eq_left h]
      exact cellEnd_eq f ptn0 level c1 hf fuel (j + 1) (by omega) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The bounds the walk keeps, against the state `st0` before the pass. -/
structure WBnd (n level : Nat) (st0 st : RefineSt n) (c : Nat) : Prop where
  ok : StOk n level st
  pkeep : ∀ j < n, st.ptn[j]! = st0.ptn[j]! ∨ st.ptn[j]! = level
  hint_lt : st0.hint < n → st.hint < n
  maxpos_lt : st0.maxpos < n → st.maxpos < n
  nc : st.numcells ≤ st0.numcells + c
  code : st.longcode < 32768

theorem cells_sim {n : Nat} {ctx : Ctx n} {ws : VSet n} {level : Nat} {P : Par}
    (H : Hyp ctx ws level P) {ptn0 : Array Nat} (hp0 : ptn0.size = n)
    (hend : ptn0[n - 1]! ≤ level) {st0 : RefineSt n} :
    ∀ (k c1 : Nat) (s : St) (st : RefineSt n), c1 ≤ n → Rel P s st →
      (∀ j, c1 ≤ j → j < n → st.ptn[j]! = ptn0[j]!) → WBnd n level st0 st c1 →
      ∃ s', cellsPlain P k c1 s = some s' ∧
        Rel P s' (refineNontrivial.go ctx level ws (cells.go ptn0 level n k c1) st) ∧
        WBnd n level st0 (refineNontrivial.go ctx level ws (cells.go ptn0 level n k c1) st) n
  | 0, c1, s, st, hc, hr, _, hb => by
    rw [cells.go, refineNontrivial.go]
    exact ⟨s, rfl, hr, { hb with nc := by have := hb.nc; omega }⟩
  | k + 1, c1, s, st, hc, hr, hag, hb => by
    rw [RefineCells.cellsPlain, cells.go, H.n_eq]
    by_cases hcn : c1 < n
    · rw [ite_eq_left hcn, ite_eq_left hcn, refineNontrivial.go]
      have hspec := Spec.cellEnd_spec hp0 hcn hend
      have hce : RefineCells.cellEnd s.ptn P.level (n - c1) c1 =
          Hex.GraphIso.Nauty.cellEnd ptn0 level c1 := by
        rw [H.level_eq, Hex.GraphIso.Nauty.cellEnd, hp0]
        exact cellEnd_eq s.ptn ptn0 level c1 (fun j h1 h2 => by rw [hr.ptn j h2, hag j h1 h2])
          _ _ (Nat.le_refl _) (by omega)
      rw [hce]
      obtain ⟨h1, h2, -, -⟩ := hspec
      generalize Hex.GraphIso.Nauty.cellEnd ptn0 level c1 = c2 at h1 h2 ⊢
      by_cases he : c1 = c2
      · rw [ite_eq_left he]
        subst he
        have hself : nontrivialCell ctx level ws c1 c1 st = st := by simp [nontrivialCell]
        rw [hself]
        exact cells_sim H hp0 hend k (c1 + 1) s st (by omega) hr
          (fun j hj1 hj2 => hag j (by omega) hj2) { hb with nc := by have := hb.nc; omega }
      · rw [ite_eq_right he]
        obtain ⟨s', hs', hr', hco, -⟩ := cell_sim H hr hb.ok (cell1 := c1) (cell2 := c2) (by omega) h2 hb.code
        rw [hs']
        refine cells_sim H hp0 hend k (c2 + 1) s' _ (by omega) hr' (fun j hj1 hj2 => ?_) ?_
        · rw [hco.pout j hj2 (by omega)]; exact hag j (by omega) hj2
        · refine ⟨nontrivialCell_stOk hb.ok h2, fun j hj => ?_, fun h0 => hco.hint_lt (hb.hint_lt h0),
            fun h0 => hco.maxpos_lt (hb.maxpos_lt h0), by have := hco.nc; have := hb.nc; omega,
            hco.code⟩
          rcases hco.pkeep j hj with h | h
          · rw [h]; exact hb.pkeep j hj
          · exact .inr h
    · rw [ite_eq_right hcn, ite_eq_right hcn, refineNontrivial.go]
      exact ⟨s, rfl, hr, { hb with nc := by have := hb.nc; omega }⟩

/-! ## The pass -/

/-- The cell walk of `refineNontrivial`, from the state after the splitter mash. -/
theorem pass_sim {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {st : RefineSt n} {P : Par}
    {s : St} (H : Hyp ctx (worksetOf n st.lab split1 split2) level P) (hok : StOk n level st)
    (hr : Rel P s { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) }) :
    ∃ s', cellsPlain P n 0 s = some s' ∧ Rel P s' (refineNontrivial ctx level split1 split2 st) ∧
      WBnd n level { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) }
        (refineNontrivial ctx level split1 split2 st) n := by
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  exact cells_sim H hok.ptnSize hend n 0 s _ (Nat.zero_le _) hr (fun _ _ _ => rfl)
    ⟨⟨hok.labSize, hok.labOk, hok.ptnSize, hok.ptnEnd⟩, fun _ _ => .inl rfl, id, id,
      Nat.le_add_right _ _, mash_lt' _ _⟩

/-- The rows' symmetry in the model's form, from the graph's (`GSymm`) through the rows. -/
theorem symm_of_gsymm {n : Nat} {ctx : Ctx n} {P : Par} (hn : P.n = n)
    (hg : ∀ v < n, SetRep (fun k => P.g (v * P.m + k)) P.m ctx.g[v]!)
    (hsym : NautyVerified.Proofs.Refine.GSymm ctx) :
    ∀ u < P.n, ∀ v < P.n,
      isElt (fun k => P.g (u * P.m + k)) v = isElt (fun k => P.g (v * P.m + k)) u := by
  intro u hu v hv
  rw [hn] at hu hv
  have hnM := (hg u hu).1
  rw [isElt_eq (hg u hu) (by omega), isElt_eq (hg v hv) (by omega)]
  exact hsym u v hu hv

theorem plain_refineNontrivial : RunPlainHex := by
  intro n ctx level split1 split2 st P s hn hl _ hm31 hn30 hg hsym hws hwin hwn hwm hok hnc h12 h2n hr
  have H : Hyp ctx (worksetOf n st.lab split1 split2) level P := ⟨hn, hl, hg, hws, hwin, hwm⟩
  obtain ⟨s', hs', hr', -⟩ := pass_sim H hok hr
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  have hdom : Dom P s :=
    { n_pos := by omega
      n_le := by rw [hn]; exact hws.1
      m_lt := hm31
      wn_pos := hwn
      window := hwm
      last := by rw [hn, hr.ptn _ (by omega), hl]; exact_mod_cast hend
      lab := fun i hi => by
        rw [hn] at hi
        rw [hr.lab i hi, hn]
        have := hok.labOk i (by rw [hok.labSize]; exact hi)
        exact ⟨by omega, by exact_mod_cast this⟩
      numcells := by rw [hr.numcells, hn]; simp only; omega
      longcode := by rw [hr.longcode]; exact mash_lt' _ _
      symm := symm_of_gsymm hn hg hsym }
  exact ⟨hdom, s', by rw [hn]; exact hs', hr'⟩

/-! ## The bounds, through a model of the state -/

/-- A setword from its bits, most significant first. -/
def wordOf (f : Nat → Bool) : BitVec 64 :=
  (BitVec.ofBoolListBE ((List.range 64).map f)).cast (by simp)

theorem getMsbD_wordOf (f : Nat → Bool) {j : Nat} (hj : j < 64) : (wordOf f).getMsbD j = f j := by
  simp [wordOf, hj]

theorem setRep_of {n M : Nat} (s : VSet n) (hn : n ≤ 64 * M) (ws : Nat → BitVec 64)
    (hw : ∀ k < M, ws k = wordOf fun j => s.mem (64 * k + j)) : SetRep ws M s :=
  ⟨hn, fun v hv => by
    rw [SetwordsMem, hw _ (by omega), getMsbD_wordOf _ (Nat.mod_lt _ (by decide))]
    congr 1; omega⟩

theorem refineNontrivial_bounds : BoundsHex := by
  intro n ctx level split1 split2 st hok hps hlv hnc hh hm h12 h2n
  intro st'
  let ws := worksetOf n st.lab split1 split2
  let wd := fun (t : VSet n) (k : Nat) => wordOf fun j => t.mem (64 * k + j)
  let gw : Nat → BitVec 64 := fun k => wd (ctx.g[k / n]!) (k % n)
  let P : Par := ⟨n, n, 0, n, (level : Int), gw, wd ws⟩
  let s : St := ⟨fun i => (st.lab[i]! : Int), fun i => (st.ptn[i]! : Int), fun _ => 0,
    fun _ => 0, fun _ => 0, wd st.active, st.numcells, st.hint, st.maxpos,
    Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1), fun _ => 0⟩
  have hn64 : n ≤ 64 * n := by omega
  have H : Hyp ctx ws level P :=
    { n_eq := rfl
      level_eq := rfl
      graph := fun v hv => setRep_of _ hn64 _ fun k hk => by
        show wd (ctx.g[(v * n + k) / n]!) ((v * n + k) % n) = _
        rw [show (v * n + k) / n = v by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk]; omega,
            show (v * n + k) % n = k by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]]
      workset := setRep_of _ hn64 _ fun _ _ => rfl
      window := fun j hj h => by change j < n at hj; change j < 0 ∨ 0 + n ≤ j at h; omega
      wlo_wn := show 0 + n ≤ n by omega }
  have hr : Rel P s { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, setRep_of _ hn64 _ fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, -, hb⟩ := pass_sim H hok hr
  refine ⟨hb.ok, fun i hi => ?_, ?_, hb.hint_lt hh, hb.maxpos_lt hm, hb.code⟩
  · rcases hb.pkeep i hi with h | h
    · rw [h]; exact hps i hi
    · rw [h]; exact hlv
  · have := hb.nc; change _ ≤ st.numcells + n at this
    show (refineNontrivial ctx level split1 split2 st).numcells < 2 * n; omega

end NautyVerified.RefineCells
