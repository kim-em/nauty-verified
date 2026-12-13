import NautyVerified.Proofs.Sparse.RefineSg.HexCount
import NautyVerified.Proofs.Sparse.Refine.Count.Model

/-!
# The nontrivial division's loops against `splitCounts`'s

`sameRun_spec`: the model's first run stops where track 1's `firstRun` does
(`firstRun_spec`). `divScan_rep`: the three-way insertion `divScan` is the fold of
`minStep` (`minima_eq`), the model's `w2 = NAUTY_INFINITY` standing for HexGraphIso's cap
`n + 2` (`cw`): every key is below `n + 2`, so the comparisons agree. `setRun_rep`: the
second fragment's cell starts are `startsLit`'s.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph perm_bound)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep)

variable {n : Nat}

theorem LR.get {lab : Nat → Int} {x : Array Nat} (h : LR n lab x) {i : Nat} (hi : i < n) :
    lab i = (x[i]! : Int) := h i hi

theorem LR.upd {lab : Nat → Int} {x : Array Nat} (h : LR n lab x) {i : Nat} (hi : i < x.size) {y : Int}
    {v : Nat} (hv : y = (v : Int)) : LR n (upd lab i y) (x.set! i v) := hv ▸ h.set hi v

/-! ## The first run -/

theorem sameRun_spec (P : Par) (lab ptn hits : Nat → Int) (w1 : Int) : ∀ (f v : Nat),
    v ≤ sameRun P lab ptn hits w1 f v ∧ sameRun P lab ptn hits w1 f v ≤ v + f ∧
      (∀ q, v ≤ q → q < sameRun P lab ptn hits w1 f v → ptn (q - 1) > P.level ∧ hits (lab q).toNat = w1) ∧
      (sameRun P lab ptn hits w1 f v = v + f ∨
        ¬ (ptn (sameRun P lab ptn hits w1 f v - 1) > P.level ∧ hits (lab (sameRun P lab ptn hits w1 f v)).toNat = w1))
  | 0, v => ⟨Nat.le_refl _, by simp [sameRun], fun q h1 h2 => by simp [sameRun] at h2; omega, .inl (by simp [sameRun])⟩
  | f + 1, v => by
    simp only [sameRun]
    split
    · rename_i h
      obtain ⟨h1, h2, h3, h4⟩ := sameRun_spec P lab ptn hits w1 f (v + 1)
      refine ⟨by omega, by omega, fun q hq1 hq2 => ?_, h4.imp_left (fun e => by omega)⟩
      by_cases e : q = v
      · subst e; exact h
      · exact h3 q (by omega) hq2
    · rename_i h
      exact ⟨Nat.le_refl _, by omega, fun q h1 h2 => by omega, .inr h⟩

/-- The model's first run of the cell `[first, e]` is `firstRun`. -/
theorem sameRun_eq {P : Par} {lab ptn hits : Nat → Int} {la pt H : Array Nat} {level first e : Nat}
    (hn : P.n = n) (hlev : P.level = (level : Int)) (hl : LR n lab la) (hla : ∀ i < n, la[i]! < n)
    (hp : ∀ i < n, ptn i = (pt[i]! : Int)) (hh : ∀ v < n, hits v = (H[v]! : Int)) (hen : e < n)
    (hfe : first < e) (hin : ∀ q, first ≤ q → q < e → pt[q]! > level) (hend : pt[e]! ≤ level) :
    sameRun P lab ptn hits (H[la[first]!]! : Int) (P.n - first) (first + 1) =
      Hex.GraphIso.Nauty.Sparse.CountSort.firstRun la H first (e + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := sameRun_spec P lab ptn hits (H[la[first]!]! : Int) (P.n - first) (first + 1)
  generalize sameRun P lab ptn hits (H[la[first]!]! : Int) (P.n - first) (first + 1) = u at h1 h2 h3 h4
  have hkey : ∀ q < n, hits (lab q).toNat = (H[la[q]!]! : Int) := fun q hq => by
    rw [hl.get hq, Int.toNat_natCast, hh _ (hla q hq)]
  have hue : u ≤ e + 1 := by
    apply Classical.byContradiction; intro hc
    have := (h3 (e + 1) (by omega) (by omega)).1
    rw [show e + 1 - 1 = e by omega, hp e hen, hlev] at this
    omega
  symm
  apply NautyVerified.Proofs.Sparse.Refine.Count.firstRun_spec
  · omega
  · omega
  · intro q hq1 hq2
    have := (h3 q hq1 hq2).2
    rw [hkey q (by omega)] at this
    exact_mod_cast this
  · rcases h4 with h | h
    · rw [hn] at h; omega
    · by_cases hu : u = e + 1
      · exact .inl hu
      · right
        intro hk
        apply h
        refine ⟨?_, by rw [hkey u (by omega)]; exact_mod_cast hk⟩
        rw [hp _ (by omega), hlev]
        have := hin (u - 1) (by omega) (by omega)
        omega

/-! ## The three-way insertion -/

/-- `w2` as the model holds it: the cap `n + 2` is `NAUTY_INFINITY`. -/
def cw (n w : Nat) : Int := if w = n + 2 then infinity else (w : Int)

/-- One step of `divScan`. -/
def divStep (hits : Nat → Int) (s : Div) (j : Nat) : Div :=
  let lj := s.lab j
  let w3 := hits lj.toNat
  if w3 = s.w1 then
    let lab := upd s.lab j (s.lab s.v3)
    let lab := upd lab s.v3 (lab s.v2)
    { s with lab := upd lab s.v2 lj, v2 := s.v2 + 1, v3 := s.v3 + 1 }
  else if w3 = s.w2 then
    { s with lab := upd (upd s.lab j (s.lab s.v3)) s.v3 lj, v3 := s.v3 + 1 }
  else if w3 < s.w1 then
    let lab := upd s.lab j (s.lab s.v2)
    let lab := upd lab s.v2 (lab s.v1)
    { s with lab := upd lab s.v1 lj, v3 := s.v2 + 1, v2 := s.v1 + 1, w2 := s.w1, w1 := w3 }
  else if w3 < s.w2 then
    { s with lab := upd (upd s.lab j (s.lab s.v2)) s.v2 lj, v3 := s.v2 + 1, w2 := w3 }
  else s

theorem divScan_succ (P : Par) (ptn hits : Nat → Int) (f j : Nat) (s : Div) :
    divScan P ptn hits (f + 1) j s =
      if ptn j > P.level then divScan P ptn hits f (j + 1) (divStep hits s j) else (divStep hits s j, j + 1) := rfl

/-- The insertion's state against `minStep`'s `(w1, v2, w2, v3, lab)` before position `j`. -/
structure DRel (n first : Nat) (la0 : Array Nat) (D : Div) (st : Nat × Nat × Nat × Nat × Array Nat) (j : Nat) :
    Prop where
  lab : LR n D.lab st.2.2.2.2
  size : st.2.2.2.2.size = n
  suf : ∀ q, j ≤ q → st.2.2.2.2[q]! = la0[q]!
  v1 : D.v1 = first
  v2 : D.v2 = st.2.1
  v3 : D.v3 = st.2.2.2.1
  w1 : D.w1 = (st.1 : Int)
  w2 : D.w2 = cw n st.2.2.1
  o12 : first + 1 ≤ st.2.1
  o23 : st.2.1 ≤ st.2.2.2.1
  o3j : st.2.2.2.1 ≤ j
  kw1 : st.1 < n + 2
  kw2 : st.2.2.1 ≤ n + 2
  bnd : ∀ i < n, st.2.2.2.2[i]! < n

theorem bnd_set {a : Array Nat} (h : ∀ i < n, a[i]! < n) {x v : Nat} (hv : v < n) :
    ∀ i < n, (a.set! x v)[i]! < n := by
  intro i hi
  by_cases hx : x < a.size
  · by_cases e : i = x
    · subst e; rw [getElem!_set!_eq _ _ hx]; exact hv
    · rw [getElem!_set!_ne _ _ e]; exact h i hi
  · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_neg hx]; exact h i hi

theorem minStep_rep {hits : Nat → Int} {H la0 : Array Nat} {first j : Nat} (hn30 : n < 2 ^ 30)
    (hh : ∀ v < n, hits v = (H[v]! : Int)) (hla : la0[j]! < n) (hjn : j < n) (hk : H[la0[j]!]! < n + 2)
    {D : Div} {st : Nat × Nat × Nat × Nat × Array Nat} (h : DRel n first la0 D st j) :
    DRel n first la0 (divStep hits D j) (minStep H first st j) (j + 1) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  obtain ⟨lab, v1, v2', v3', w1', w2'⟩ := D
  obtain ⟨hL, hs, hsuf, e1, e2, e3, e4, e5, o12, o23, o3j, kw1, kw2, hbd⟩ := h
  simp only at hL hs hsuf e1 e2 e3 e4 e5 o12 o23 o3j kw1 kw2 hbd
  subst v1 v2' v3' w1' w2'
  have hlj : l[j]! = la0[j]! := hsuf j (Nat.le_refl _)
  have hlabj : lab j = (l[j]! : Int) := hL.get hjn
  have hW : hits (lab j).toNat = (H[l[j]!]! : Int) := by
    rw [hlabj, Int.toNat_natCast, hh _ (by rw [hlj]; exact hla)]
  rw [← hlj] at hk
  have hsz : ∀ (a : Array Nat) (i v : Nat), (a.set! i v).size = a.size := fun a i v => size_set! a i v
  have hout : ∀ (a : Array Nat) (x y : Nat), x ≤ j → (∀ q, j + 1 ≤ q → a[q]! = la0[q]!) →
      ∀ q, j + 1 ≤ q → (a.set! x y)[q]! = la0[q]! := fun a x y hx ha q hq => by
    rw [getElem!_set!_ne _ _ (by omega)]; exact ha q hq
  have hl1 : ∀ q, j + 1 ≤ q → l[q]! = la0[q]! := fun q hq => hsuf q (by omega)
  -- the comparisons
  have c1 : (H[l[j]!]! : Int) = (w1 : Int) ↔ H[l[j]!]! = w1 := Int.ofNat_inj
  have c2 : (H[l[j]!]! : Int) = cw n w2 ↔ H[l[j]!]! = w2 := by
    unfold cw infinity; split <;> omega
  have c3 : (H[l[j]!]! : Int) < (w1 : Int) ↔ H[l[j]!]! < w1 := Int.ofNat_lt
  have c4 : (H[l[j]!]! : Int) < cw n w2 ↔ H[l[j]!]! < w2 := by
    unfold cw infinity; split <;> omega
  unfold divStep minStep
  simp only [hW]
  have hv3 : v3 < n := by omega
  have hv2 : v2 < n := by omega
  have hf : first < n := by omega
  have hjs : j < l.size := by omega
  by_cases h1 : H[l[j]!]! = w1
  · rw [if_pos (c1.mpr h1), if_pos (show (H[l[j]!]! == w1) = true by simpa using h1)]
    have L1 := hL.upd (i := j) hjs (hL.get hv3)
    have L2 := L1.upd (i := v3) (by rw [hsz]; omega) (L1.get hv2)
    have L3 := L2.upd (i := v2) (by rw [hsz, hsz]; omega) hlabj
    have B1 := bnd_set (x := j) hbd (hbd v3 hv3)
    have B2 := bnd_set (x := v3) B1 (B1 v2 hv2)
    have B3 := bnd_set (x := v2) B2 (hbd j hjn)
    exact ⟨L3, by simp [hs], hout _ _ _ (by omega) (hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1)),
      rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, kw1, kw2, B3⟩
  · rw [if_neg (fun e => h1 (c1.mp e)), if_neg (show ¬ (H[l[j]!]! == w1) = true by simpa using h1)]
    by_cases h2 : H[l[j]!]! = w2
    · rw [if_pos (c2.mpr h2), if_pos (show (H[l[j]!]! == w2) = true by simpa using h2)]
      have L1 := hL.upd (i := j) hjs (hL.get hv3)
      have L2 := L1.upd (i := v3) (by rw [hsz]; omega) hlabj
      have B1 := bnd_set (x := j) hbd (hbd v3 hv3)
      have B2 := bnd_set (x := v3) B1 (hbd j hjn)
      exact ⟨L2, by simp [hs], hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1),
        rfl, rfl, rfl, rfl, rfl, o12, by dsimp only; omega, by dsimp only; omega, kw1, kw2, B2⟩
    · rw [if_neg (fun e => h2 (c2.mp e)), if_neg (show ¬ (H[l[j]!]! == w2) = true by simpa using h2)]
      by_cases h3 : H[l[j]!]! < w1
      · rw [if_pos (c3.mpr h3), if_pos (show H[l[j]!]! < w1 from h3)]
        have L1 := hL.upd (i := j) hjs (hL.get hv2)
        have L2 := L1.upd (i := v2) (by rw [hsz]; omega) (L1.get hf)
        have L3 := L2.upd (i := first) (by rw [hsz, hsz]; omega) hlabj
        have B1 := bnd_set (x := j) hbd (hbd v2 hv2)
        have B2 := bnd_set (x := v2) B1 (B1 first hf)
        have B3 := bnd_set (x := first) B2 (hbd j hjn)
        refine ⟨L3, by simp [hs], hout _ _ _ (by omega) (hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1)),
          rfl, rfl, rfl, rfl, ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, B3⟩
        show (w1 : Int) = cw n w1
        unfold cw; rw [if_neg (by omega)]
      · rw [if_neg (fun e => h3 (c3.mp e)), if_neg (show ¬ H[l[j]!]! < w1 from h3)]
        by_cases h4 : H[l[j]!]! < w2
        · rw [if_pos (c4.mpr h4), if_pos (show H[l[j]!]! < w2 from h4)]
          have L1 := hL.upd (i := j) hjs (hL.get hv2)
          have L2 := L1.upd (i := v2) (by rw [hsz]; omega) hlabj
          have B1 := bnd_set (x := j) hbd (hbd v2 hv2)
          have B2 := bnd_set (x := v2) B1 (hbd j hjn)
          refine ⟨L2, by simp [hs], hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1),
            rfl, rfl, rfl, rfl, ?_, o12, by dsimp only; omega, by dsimp only; omega, kw1, by dsimp only; omega, B2⟩
          show (H[l[j]!]! : Int) = cw n H[l[j]!]!
          unfold cw; rw [if_neg (by omega)]
        · rw [if_neg (fun e => h4 (c4.mp e)), if_neg (show ¬ H[l[j]!]! < w2 from h4)]
          exact ⟨hL, hs, hl1, rfl, rfl, rfl, rfl, rfl, o12, o23, by dsimp only; omega, kw1, kw2, hbd⟩

/-- `divScan` over `[j, e]` is the fold of `minStep`. -/
theorem divScan_rep {P : Par} {ptn hits : Nat → Int} {pt H la0 : Array Nat} {level first e : Nat}
    (hn30 : n < 2 ^ 30) (hlev : P.level = (level : Int)) (hp : ∀ i < n, ptn i = (pt[i]! : Int))
    (hh : ∀ v < n, hits v = (H[v]! : Int)) (hla : ∀ i < n, la0[i]! < n) (hen : e < n)
    (hin : ∀ q, first ≤ q → q < e → pt[q]! > level) (hend : pt[e]! ≤ level)
    (hk : ∀ q, first ≤ q → q ≤ e → H[la0[q]!]! < n + 2) :
    ∀ (f j : Nat) (D : Div) (st : Nat × Nat × Nat × Nat × Array Nat), first < j → j ≤ e → e + 1 ≤ j + f →
      DRel n first la0 D st j →
      ∃ D', divScan P ptn hits f j D = (D', e + 1) ∧
        DRel n first la0 D' ((List.range' j (e + 1 - j)).foldl (minStep H first) st) (e + 1)
  | 0, j, _, _, _, h2, h3, _ => by omega
  | f + 1, j, D, st, h1, h2, h3, hD => by
    have hjn : j < n := by omega
    have hD' := minStep_rep hn30 hh (hla j hjn) hjn (hk j (by omega) h2) hD
    rw [divScan_succ, show e + 1 - j = (e - j) + 1 by omega, List.range'_succ, List.foldl_cons]
    by_cases hje : j < e
    · rw [if_pos (by rw [hp j hjn, hlev]; have := hin j (by omega) hje; omega)]
      have := divScan_rep hn30 hlev hp hh hla hen hin hend hk f (j + 1) _ _ (by omega) (by omega) (by omega) hD'
      rwa [show e + 1 - (j + 1) = e - j by omega] at this
    · have : j = e := by omega
      subst this
      rw [if_neg (by rw [hp j hjn, hlev]; omega)]
      simp only [Nat.sub_self, List.range'_zero, List.foldl_nil]
      exact ⟨_, rfl, hD'⟩

/-! ## The second fragment's cell starts -/

theorem setRun_rep {lab : Nat → Int} {la : Array Nat} (hl : LR n lab la) (hla : ∀ i < n, la[i]! < n)
    (v2 v3 : Nat) (hv3 : v3 ≤ n) :
    ∀ (f k : Nat) (cst : Nat → Int) (st : Array Nat), v3 ≤ k + f → st.size = n → (∀ v < n, cst v = (st[v]! : Int)) →
      ((List.range' k (v3 - k)).foldl (fun a k => a.set! la[k]! v2) st).size = n ∧
      ∀ v < n, setRun lab v2 v3 f k cst v = (((List.range' k (v3 - k)).foldl (fun a k => a.set! la[k]! v2) st)[v]! : Int)
  | 0, k, cst, st, h1, hs, hc => by
    rw [show v3 - k = 0 by omega]; exact ⟨hs, hc⟩
  | f + 1, k, cst, st, h1, hs, hc => by
    simp only [setRun]
    by_cases hk : k < v3
    · rw [if_pos hk, show v3 - k = (v3 - (k + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]
      have hkn : k < n := by omega
      rw [hl.get hkn, Int.toNat_natCast]
      exact setRun_rep hl hla v2 v3 hv3 f (k + 1) _ _ (by omega) (by rw [size_set!, hs])
        (cst_set hc hs (hla k hkn) v2)
    · rw [if_neg hk, show v3 - k = 0 by omega]; exact ⟨hs, hc⟩

end NautyVerified.Sparse.RefineSg
