import Track4.Sp.Fn.T3Targetcell.PureCount
import Track4.Shared.Lib.NautyState
import Track4.Shared.Lib.Target

/-!
# `t3s_targetcell`'s model computes HexGraphIso's `Sparse.targetcell`

* `loop_sim`: the cell loop (`cellLoop`) is `bestAt` over the counts (`countAt`): a cell skipped by
  the degree bound (`di <= maxcnt`) or cut by the stop (`maxcnt >= nnt`) cannot become the best
  (`countAt_le`, `bestAt_skip`); `HITS` is `0` on the cells at every head.
* `first_eq`: F is `((List.range n).find? (ptn[·] > level)).getD 0`.
* `run_targetcell`: on the domain `TargetcellSgC` provides (`PartOk`, `TBounds`, the graph arrays
  `v`, `d`, `e` as `SgAt` holds them, `lab`, `ptn` as `PartAt` holds them), the model returns
  `some` of HexGraphIso's `Sparse.targetcell`, from any work-array contents, and the final `HITS`
  block (`w3`) is, at every index, unchanged or a value in `[0, 2^31)`.
-/

namespace Track3.SpTargetcell

open Hex.GraphIso.Nauty (cellEnd)
open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Proofs.Sparse.Bestcell
open Track4.Sp.Fn.TargetcellSg.JP (offLe offLast nbLt degLe)

/-- The scan's results in the state, with `HITS` zero on the cells (the invariant of `.Lsc_C`). -/
structure Inv (n : Nat) (lab : Array Nat) (c : Cells) (s : St) : Prop where
  w1 : ∀ k < c.starts.size, s.w1 k = (c.starts[k]! : Int) ∧ s.w1 (n / 2 + k) = (c.sizes[k]! : Int)
  w2 : ∀ v < n, s.w2 v = (c.nntcell[v]! : Int)
  w3 : ∀ x < c.starts.size, s.w3 x = 0
  w4 : ∀ k < c.starts.size, s.w4 k = (lab[c.starts[k]!]! : Int)

/-- `w3'` agrees with `w3` above the cells except for values in `[0, K)`. -/
def Kept3 (K : Nat) (w3 w3' : Nat → Int) : Prop :=
  ∀ y, K ≤ y → w3' y = w3 y ∨ (0 ≤ w3' y ∧ w3' y < K)

theorem Kept3.refl (K : Nat) (w3 : Nat → Int) : Kept3 K w3 w3 := fun _ _ => .inl rfl

theorem Kept3.trans {K : Nat} {a b c : Nat → Int} (h1 : Kept3 K a b) (h2 : Kept3 K b c) :
    Kept3 K a c := fun y hy => by
  rcases h2 y hy with e | e
  · rw [e]; exact h1 y hy
  · exact .inr e

section
variable {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par}

theorem loop_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) :
    ∀ r q (bm : Nat × Int) (s : St), q + r = c.starts.size →
      bm = bestAt (countAt (Graph.ofGraph G) lab c) q → Inv n lab c s →
      (cellLoop P c.starts.size r q bm s).1 = bestAt (countAt (Graph.ofGraph G) lab c) c.starts.size ∧
        (cellLoop P c.starts.size r q bm s).2.w1 = s.w1 ∧
        Inv n lab c (cellLoop P c.starts.size r q bm s).2 ∧
        Kept3 c.starts.size s.w3 (cellLoop P c.starts.size r q bm s).2.w3 := by
  intro r
  induction r with
  | zero =>
    intro q bm s hq hbm hI; rw [Nat.add_zero] at hq; subst hq
    exact ⟨hbm, rfl, hI, Kept3.refl _ _⟩
  | succ r ih =>
    intro q bm s hq hbm hI
    have hqK : q < c.starts.size := by omega
    have hcb := fun i (hi : i < c.starts.size) => countAt_le (G := G) hg h.lab_lt hi
    rw [cellLoop]
    by_cases hb : bm.2 ≥ (c.starts.size : Int)
    · rw [if_pos hb]
      refine ⟨?_, rfl, hI, Kept3.refl _ _⟩
      rw [hbm] at hb ⊢
      exact (bestAt_skip _ q _ (by omega) fun i h1 h2 => by
        have := (hcb i h2).2; omega).symm
    · rw [if_neg hb]
      have hst := hg.startLt q hqK
      have hu : (s.w4 q).toNat = lab[c.starts[q]!]! := by
        rw [hI.w4 q hqK, Int.toNat_natCast]
      have hun := h.lab_lt _ hst
      unfold cellStep
      rw [hu]
      dsimp only
      have hsucc := bestAt_succ (countAt (Graph.ofGraph G) lab c) q
      by_cases hd : P.d lab[c.starts[q]!]! > bm.2
      · rw [if_pos hd]
        let Pq := ((List.range q).foldl (pick (Graph.ofGraph G) lab c)
          (Array.replicate c.starts.size 0, 0, 0)).1
        have hZ : Zero c.starts.size Pq := zero_pick _ lab c _ _ (zero_init _)
        obtain ⟨c1, c2, c3, c4⟩ :=
          count_sim h hg hK (fun k hk => (hI.w1 k hk).2) hI.w2 hI.w3 hZ hun
        have hcnt : (joins (Graph.ofGraph G) c.nntcell c.sizes Pq lab[c.starts[q]!]!).2 =
            countAt (Graph.ofGraph G) lab c q := rfl
        rw [hcnt] at c1
        generalize hph : hitPhase P s.w2 s.w3 (P.d lab[c.starts[q]!]!).toNat
          (P.v lab[c.starts[q]!]!) = ph at c1 c2 c3 c4
        obtain ⟨w3a, hc⟩ := ph
        generalize hkl : kLoop P s.w1 hc 0 (w3a, 0) = kl at c1 c2 c3 c4
        obtain ⟨w3b, k⟩ := kl
        simp only at c1 c2 c3 c4 ⊢
        subst c1
        have hI' : Inv n lab c { s with w3 := w3b } :=
          ⟨hI.w1, hI.w2, c2, hI.w4⟩
        have hk3 : Kept3 c.starts.size s.w3 w3b := fun y hy => by
          by_cases hy2 : n / 2 ≤ y ∧ y < n / 2 + c.starts.size
          · rcases c4 y hy2.1 hy2.2 with e | e
            · exact .inl e
            · exact .inr ⟨e.1, e.2⟩
          · exact .inl (c3 y hy hy2)
        by_cases hgt : (countAt (Graph.ofGraph G) lab c q : Int) > bm.2
        · rw [if_pos hgt]
          obtain ⟨e1, e2, e3, e4⟩ := ih (q + 1) _ { s with w3 := w3b } (by omega)
            (by rw [hsucc, ← hbm, if_pos hgt]) hI'
          exact ⟨e1, e2, e3, hk3.trans e4⟩
        · rw [if_neg hgt]
          obtain ⟨e1, e2, e3, e4⟩ := ih (q + 1) _ { s with w3 := w3b } (by omega)
            (by rw [hsucc, ← hbm, if_neg hgt]) hI'
          exact ⟨e1, e2, e3, hk3.trans e4⟩
      · rw [if_neg hd]
        have := (hcb q hqK).1
        rw [h.dEq _ hun] at hd
        exact ih (q + 1) _ s (by omega) (by rw [hsucc, ← hbm, if_neg (by omega)]) hI

/-- `bestcell_sg` (the scan, Z and the cell loop) from any contents `s`: the model's value is
`Sparse.bestcell`, and `HITS` ends unchanged above the cells except for values in `[0, nnt)`,
and `0` on the cells. -/
theorem bestcell_sim (h : Inputs G lab ptn level P) (s : St) :
    ∃ s', (match scan P P.n 0 0 s with
      | none => none
      | some (nnt, s) =>
        if nnt = 0 then some ((P.n : Int), s)
        else
          match cellLoop P nnt nnt 0 (0, -1) { s with w3 := zero nnt 0 s.w3 } with
          | ((best, _), s) => some (s.w1 best, s)) =
        some (((Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level : Nat) : Int),
          s') ∧
      ∀ y, s'.w3 y = s.w3 y ∨ (0 ≤ s'.w3 y ∧ s'.w3 y < n) := by
  rw [h.n_eq]
  let c0 : Cells := ⟨#[], #[], Array.replicate n n, 0⟩
  obtain ⟨s1, e1, r1, g1, f1, w31⟩ := scan_sim h n c0 s (good_start h.lab_lt)
    ⟨fun k hk => absurd hk (by simp [c0]), fun p hp => absurd hp (by simp [c0])⟩ (by simp [c0])
  have e1' : scan P n 0 0 s = some ((cells n lab ptn level).starts.size, s1) := e1
  have r1' : ScanRel n lab (cells n lab ptn level) s1 := r1
  have g1' : Good n lab (cells n lab ptn level) := g1
  have f1' : n ≤ (cells n lab ptn level).first := f1
  clear e1 r1 g1 f1
  rw [e1']
  dsimp only
  generalize hc : cells n lab ptn level = c at r1' g1' f1'
  have hbe := bestcell_eq (Graph.ofGraph G) lab ptn level
  rw [hc] at hbe
  by_cases hK0 : c.starts.size = 0
  · rw [if_pos hK0, hbe, if_pos (by simp [Array.isEmpty, hK0])]
    exact ⟨_, rfl, fun y => .inl (by rw [w31])⟩
  · rw [if_neg hK0]
    have hK : 2 * c.starts.size ≤ n := by have := g1'.half; have := g1'.fle; omega
    have z3 := zero_spec c.starts.size 0 s1.w3
    have hI : Inv n lab c { s1 with w3 := zero c.starts.size 0 s1.w3 } :=
      ⟨fun k hk => ⟨(r1'.1 k hk).1, (r1'.1 k hk).2.1⟩,
       fun v hv => by
         obtain ⟨p, hp, rfl⟩ := h.lab_onto v hv
         exact r1'.2 p (by omega),
       fun x hx => by simp only; rw [z3, if_pos (by omega)],
       fun k hk => (r1'.1 k hk).2.2⟩
    obtain ⟨l1, l2, l3, l4⟩ := loop_sim h g1' hK c.starts.size 0 (0, -1) _ (by omega)
      (by simp [bestAt]) hI
    generalize hL : cellLoop P c.starts.size c.starts.size 0 (0, -1)
      { s1 with w3 := zero c.starts.size 0 s1.w3 } = L at l1 l2 l3 l4
    obtain ⟨⟨j, mx⟩, s3⟩ := L
    simp only at l1 l2 l3 l4 ⊢
    refine ⟨s3, ?_, fun y => ?_⟩
    · have hjK : j < c.starts.size := by
        rcases bestAt_bound (countAt (Graph.ofGraph G) lab c) c.starts.size with ⟨h0, -⟩ | ⟨-, h1, -⟩
        · exact absurd h0 hK0
        · rw [← l1] at h1; exact h1
      have hj : (bestAt (countAt (Graph.ofGraph G) lab c) c.starts.size).1 = j := by rw [← l1]
      rw [hbe, if_neg (by simp [Array.isEmpty, hK0]), bestAt_choose _ lab c (by omega), hj, l2,
        (r1'.1 j hjK).1]
    · by_cases hy : y < c.starts.size
      · right; rw [l3.w3 y hy]; omega
      · rcases l4 y (by omega) with e | e
        · left; rw [e, z3, if_neg (by omega), w31]
        · right; omega


/-- F: `first` from `i` (with `ptn[0 .. i)` closed) finds the first position at or after `i`
whose `ptn` exceeds `level`, or `n`. -/
theorem first_eq {ptnv : Array Nat} (hn : P.n = n) (hlev : P.level = (level : Int))
    (hptn : ∀ i < n, P.ptn i = (ptnv[i]! : Int)) :
    ∀ k i, i ≤ n → n - i ≤ k →
      (if first P k i = n then (0 : Nat) else first P k i) =
        ((List.range' i (n - i)).find? fun j => decide (ptnv[j]! > level)).getD 0
  | 0, i, hi, hk => by
    rw [show n - i = 0 by omega, first, if_pos (by omega)]; rfl
  | k + 1, i, hi, hk => by
    have e : first P (k + 1) i = if i < n ∧ P.ptn i ≤ P.level then first P k (i + 1) else i := by
      rw [first, hn]
    rw [e]
    by_cases hin : i < n
    · by_cases hp : P.ptn i ≤ P.level
      · have hp' : decide (ptnv[i]! > level) = false := by
          rw [hptn i hin, hlev] at hp
          simp only [decide_eq_false_iff_not]; omega
        simp only [hin, hp, and_self, ↓reduceIte]
        rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.find?_cons, hp']
        dsimp only
        exact first_eq hn hlev hptn k (i + 1) (by omega) (by omega)
      · have hp' : decide (ptnv[i]! > level) = true := by
          rw [hptn i hin, hlev] at hp
          simp only [decide_eq_true_eq]; omega
        have hin' : i ≠ n := by omega
        simp only [hin, hp, and_false, ↓reduceIte, hin']
        rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.find?_cons, hp']
        rfl
    · have hin' : i = n := by omega
      subst hin'
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte, Nat.sub_self]
      rfl

/-- **The model computes HexGraphIso's `Sparse.targetcell`.** On `TargetcellSgC`'s domain, with
the model's read-only inputs those of `SgAt`/`PartAt`/the arguments, the model returns `some` of
`Sparse.targetcell`, from any work-array contents `s`; the final `work3` contents are, at every
index, unchanged or in `[0, n)` (so `HitsAt` is kept). -/
theorem run_targetcell {n M level tcLevel : Nat} {hint : Int} (G : Hex.SparseGraph n)
    (labv ptnv : Array Nat) (P : Par) (s : St)
    (hpart : Track4.NautyState.PartOk n level labv ptnv)
    (hb : Track4.NautyState.TBounds n M level tcLevel hint)
    (hn : P.n = n) (hlev : P.level = level) (htc : P.tcLevel = tcLevel) (hh : P.hint = hint)
    (hv : ∀ k < n, P.v k = (Graph.ofGraph G).offsets[k]!)
    (hd : ∀ k < n, P.d k = ((Graph.ofGraph G).degree k : Int))
    (he : ∀ j < G.neighbors.size, P.e j = ((Graph.ofGraph G).neighbor j : Int))
    (hlab : ∀ i < n, P.lab i = (labv[i]! : Int)) (hptn : ∀ i < n, P.ptn i = (ptnv[i]! : Int)) :
    ∃ s', run P s = some (((Hex.GraphIso.Nauty.Sparse.targetcell (Graph.ofGraph G) labv ptnv
        level tcLevel hint : Nat) : Int), s') ∧
      ∀ y, s'.w3 y = s.w3 y ∨ (0 ≤ s'.w3 y ∧ s'.w3 y < n) := by
  have hI : Inputs G labv ptnv level P :=
    ⟨hn, hlev, hb.n0, hb.nlt, hv, hd, he, hlab, hpart.labSmall, hpart.labSurj, hpart.ptnSize,
      hptn, hpart.ptnLast⟩
  have hhn := hb.hintlt
  have hiff : hintOk P ↔
      (hint ≥ 0 ∧ ptnv[hint.toNat]! > level ∧ (hint == 0 ∨ ptnv[hint.toNat - 1]! ≤ level)) := by
    unfold hintOk
    rw [hh]
    by_cases h0 : hint ≥ 0
    · have h1 : hint.toNat < n := by omega
      rw [hptn _ h1, hptn _ (by omega), hlev]
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨a, by omega, ?_⟩
        rcases c with c | c
        · exact .inl (by simp [c])
        · exact .inr (by omega)
      · rintro ⟨a, b, c⟩
        refine ⟨a, by omega, ?_⟩
        rcases c with c | c
        · exact .inl (by simpa using c)
        · exact .inr (by omega)
    · constructor
      · rintro ⟨a, -⟩; exact absurd a h0
      · rintro ⟨a, -⟩; exact absurd a h0
  unfold run Hex.GraphIso.Nauty.Sparse.targetcell
  by_cases hH : hintOk P
  · refine ⟨s, ?_, fun _ => .inl rfl⟩
    rw [if_pos hH, if_pos (by simpa [and_assoc] using hiff.1 hH), hh]
    have := (hiff.1 hH).1
    congr 2
    omega
  have hc : ¬ ((decide (hint ≥ 0) && decide (ptnv[hint.toNat]! > level) &&
      (hint == 0 || decide (ptnv[hint.toNat - 1]! ≤ level))) = true) :=
    fun h => hH (hiff.2 (by simpa [and_assoc] using h))
  rw [if_neg hH, if_neg hc]
  by_cases hF : P.level > P.tcLevel
  · rw [if_pos hF, if_neg (by rw [hlev, htc] at hF; omega)]
    refine ⟨s, ?_, fun _ => .inl rfl⟩
    have := first_eq (P := P) (level := level) hn hlev hptn P.n 0 (by omega) (by omega)
    rw [Nat.sub_zero, ← List.range_eq_range'] at this
    rw [← this, hn]
    dsimp only
    by_cases hf : first P n 0 = n
    · rw [if_pos hf, if_pos hf]; rfl
    · rw [if_neg hf, if_neg hf]
  · rw [if_neg hF, if_pos (by rw [hlev, htc] at hF; omega)]
    exact bestcell_sim hI s

end

end Track3.SpTargetcell
