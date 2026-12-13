import Track4.Fn.T3Refine.PureList
import Track4.Fn.T3Refine.PureCount

/-!
# One nonsingleton cell of the nontrivial pass against track 2's `Cells.cell`

`ntCell` (members with the bucket kept incrementally, scan, place, copy, active fix) computes
track 2's `Cells.cell` on the same state when the member counts agree with track 2's `rowCount`
and are at most `n`: every field is equal, `bucket` too when the cell splits (ours zeroes and
fills exactly the window `[bmin, bmax]` that track 2's `zero`/`fill` write); when it does not
split only `bucket` differs.
-/

namespace Track3.Refine.Pure

open NautyVerified.Spec Hex.GraphIso.Nauty

/-- Our state without `ws`, as track 2's. -/
def prj (s : St) : Cells.St :=
  ⟨s.lab, s.ptn, s.count, s.bucket, s.workperm, s.active, s.numcells, s.hint, s.maxpos,
    s.longcode⟩

theorem mash_eq' : @mash = @Cells.mash := rfl
theorem addElt_eq : @addElt = @Cells.addElt := rfl
theorem delElt_eq : @delElt = @Cells.delElt := rfl
theorem isElt_eq' : @isElt = @Cells.isElt := rfl

def toCS (s : Scan) : Cells.Scan :=
  ⟨s.c1, s.maxcell, s.bucket, s.ptn, s.active, s.numcells, s.hint, s.maxpos, s.longcode⟩

theorem scanStep_eq (L : Int) (c e i : Nat) (s : Scan) :
    toCS (scanStep L c e i s) = Cells.scanStep L c e i (toCS s) := by
  unfold scanStep Cells.scanStep toCS
  by_cases h0 : s.bucket i = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.c1 + s.bucket i - s.c1 > s.maxcell <;>
      by_cases h2 : s.c1 ≠ (c : Int) <;> by_cases h3 : s.c1 + s.bucket i ≤ (e : Int) <;>
      all_goals
        (first | simp only [ite_eq_left h1] | simp only [ite_eq_right h1]) <;>
        (first | simp only [ite_eq_left h2] | simp only [ite_eq_right h2]) <;>
        (first | simp only [ite_eq_left h3] | simp only [ite_eq_right h3]) <;> rfl

theorem scan_eq (L : Int) (c e : Nat) :
    ∀ k i (s : Scan), toCS (scan L c e k i s) = Cells.scan L c e k i (toCS s)
  | 0, _, _ => rfl
  | k + 1, i, s => by
    rw [scan, Cells.scan, scan_eq L c e k, scanStep_eq]

theorem place_eq : @place = @Cells.place := by
  funext count lab k
  induction k with
  | zero => funext i b w; rfl
  | succ k ih => funext i b w; simp only [place, Cells.place, ih, upd_eq]

theorem copy_eq : @copy = @Cells.copy := by
  funext wp k
  induction k with
  | zero => funext i l; rfl
  | succ k ih => funext i l; simp only [copy, Cells.copy, ih, upd_eq]


/-! ## The member loop -/

/-- `#{o < k : count (i + o) = j}`. -/
abbrev mult (count : Nat → Int) (i k j : Nat) : Nat :=
  (List.range k).countP fun o => (count (i + o)).toNat == j

theorem mult_succ (count : Nat → Int) (i k j : Nat) :
    mult count i (k + 1) j = (if (count i).toNat = j then 1 else 0) + mult count (i + 1) k j := by
  simp only [mult]
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  have : (List.range k).countP ((fun o => (count (i + o)).toNat == j) ∘ Nat.succ) =
      (List.range k).countP fun o => (count (i + 1 + o)).toNat == j := by
    apply List.countP_congr
    intro o _
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [show i + (o + 1) = i + 1 + o by omega]
  rw [this, Nat.add_zero]
  by_cases h : (count i).toNat = j
  · simp [h]; omega
  · simp [h]

theorem foldl_min_le' : ∀ (l : List Nat) (a : Nat), l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x
  | [], a => ⟨Nat.le_refl _, by simp⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_min_le' l (min a y)
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

theorem le_foldl_max' : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨Nat.le_refl _, by simp⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max' l (max a y)
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

/-- The member loop after the first member, in closed form. -/
theorem members_rest (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (lab : Nat → Int) (cell1 : Nat) :
    ∀ k i (count bucket : Nat → Int) (bmin bmax : Nat), cell1 < i → bmin ≤ bmax →
      (∀ o < k, vcount P ws sp (lab (i + o)).toNat ≤ P.n + 1) →
      let C' : Nat → Int := fun j => if i ≤ j ∧ j < i + k then (vcount P ws sp (lab j).toNat : Int)
        else count j
      let L := (List.range k).map fun o => vcount P ws sp (lab (i + o)).toNat
      members P ws sp lab cell1 k i count bucket bmin bmax =
        some (C', fun j => if L.foldl min bmin ≤ j ∧ j ≤ L.foldl max bmax then
            (if bmin ≤ j ∧ j ≤ bmax then bucket j else 0) + (mult C' i k j : Int) else bucket j,
          L.foldl min bmin, L.foldl max bmax)
  | 0, i, count, bucket, bmin, bmax, _, _, _ => by
    simp only [members, List.range_zero, List.map_nil, List.foldl_nil, Option.some.injEq,
      Prod.mk.injEq, and_true]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · rw [ite_eq_right (by omega)]
    · simp only [mult, List.range_zero, List.countP_nil]
      by_cases h : bmin ≤ j ∧ j ≤ bmax
      · rw [ite_eq_left h, ite_eq_left h]; omega
      · rw [ite_eq_right h]
  | k + 1, i, count, bucket, bmin, bmax, hi, hmm, hle => by
    intro C' L
    have hc := hle 0 (by omega)
    rw [Nat.add_zero] at hc
    rw [members, ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    rw [members_rest P ws sp lab cell1 k (i + 1) _ _ _ _ (by omega) (by omega)
      (fun o ho => by have := hle (o + 1) (by omega); rwa [show i + (o + 1) = i + 1 + o by omega] at this)]
    generalize hcv : vcount P ws sp (lab i).toNat = c at hc
    have hL : L = c :: (List.range k).map fun o => vcount P ws sp (lab (i + 1 + o)).toNat := by
      simp only [L]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, hcv]
      exact congrArg _ (List.map_congr_left fun o _ => by
        simp only [Function.comp]; rw [show i + (o + 1) = i + 1 + o by omega])
    generalize (List.range k).map (fun o => vcount P ws sp (lab (i + 1 + o)).toNat) = L' at hL
    have hC : (fun j => if i + 1 ≤ j ∧ j < i + 1 + k then (vcount P ws sp (lab j).toNat : Int)
        else upd count i (c : Int) j) = C' := by
      funext j
      simp only [C', upd]
      by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : j = i
        · subst h2; rw [ite_eq_left rfl, ite_eq_left (by omega), hcv]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    rw [hC, hL]
    simp only [List.foldl_cons, Option.some.injEq, Prod.mk.injEq, and_true, true_and]
    funext j
    have hCi : (C' i).toNat = c := by
      simp only [C']; rw [ite_eq_left (by omega), hcv, Int.toNat_natCast]
    rw [mult_succ, hCi]
    obtain ⟨m1, -⟩ := foldl_min_le' L' (min bmin c)
    obtain ⟨m2, -⟩ := le_foldl_max' L' (max bmax c)
    simp only [members.zeroDown, members.zeroUp, upd]
    rw [Int.natCast_add]
    by_cases hcj : c = j
    · subst hcj; simp only [ite_true]
      repeat' split
      all_goals omega
    · rw [ite_eq_right hcj]
      repeat' split
      all_goals omega

/-! ## One cell -/

theorem ntCell_cell (P : Par) (sp : Spl) (s : St) {c e : Nat} (hce : c < e)
    (hcnt : ∀ j, c ≤ j → j ≤ e →
      vcount P s.ws sp (s.lab j).toNat = Cells.rowCount (toC P sp.wlo sp.wn s.ws) (s.lab j).toNat)
    (hle : ∀ j, c ≤ j → j ≤ e → vcount P s.ws sp (s.lab j).toNat ≤ P.n) :
    ∃ s1, Cells.cell (toC P sp.wlo sp.wn s.ws) c e (prj s) = some s1 ∧
      ∃ s', ntCell P sp c e s = some (s', Cells.splits (toC P sp.wlo sp.wn s.ws) c e (prj s)) ∧
        s'.ws = s.ws ∧ prj s' = { s1 with bucket := s'.bucket } := by
  obtain ⟨k, hk⟩ : ∃ k, e + 1 - c = k + 1 := ⟨e - c, by omega⟩
  have hc0 := hle c (Nat.le_refl _) (by omega)
  have hrest := members_rest P s.ws sp s.lab c k (c + 1) (upd s.count c
    (vcount P s.ws sp (s.lab c).toNat : Int)) (upd s.bucket (vcount P s.ws sp (s.lab c).toNat) 1)
    (vcount P s.ws sp (s.lab c).toNat) (vcount P s.ws sp (s.lab c).toNat) (by omega) (Nat.le_refl _)
    (fun o ho => by have := hle (c + 1 + o) (by omega) (by omega); omega)
  generalize hc0v : vcount P s.ws sp (s.lab c).toNat = c0 at hrest hc0
  dsimp only at hrest
  generalize hLd : (List.range k).map (fun o => vcount P s.ws sp (s.lab (c + 1 + o)).toNat) = L
    at hrest
  have hLm : ∀ x ∈ L, x ≤ P.n := by
    intro x hx; rw [← hLd] at hx; simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨o, ho, rfl⟩ := hx; exact hle _ (by omega) (by omega)
  have hmem : Cells.members (toC P sp.wlo sp.wn s.ws) (prj s).lab (k + 1) c (prj s).count
      ((toC P sp.wlo sp.wn s.ws).n + 1) 0 =
      ((fun j => if c + 1 ≤ j ∧ j < c + 1 + k then (vcount P s.ws sp (s.lab j).toNat : Int)
        else upd s.count c (c0 : Int) j), L.foldl min c0, L.foldl max c0) := by
    rw [Cells.members_eq]
    have hl : ((List.range (k + 1)).map fun o =>
        Cells.rowCount (toC P sp.wlo sp.wn s.ws) ((prj s).lab (c + o)).toNat) = c0 :: L := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, ← hLd]
      simp only [prj]
      rw [← hcnt c (Nat.le_refl _) (by omega), hc0v]
      exact congrArg _ (List.map_congr_left fun o ho => by
        have ho := List.mem_range.mp ho
        simp only [Function.comp]; rw [show c + (o + 1) = c + 1 + o by omega,
          ← hcnt _ (by omega) (by omega)])
    have htn : (toC P sp.wlo sp.wn s.ws).n = P.n := rfl
    rw [hl, htn]
    simp only [List.foldl_cons, Prod.mk.injEq]
    refine ⟨funext fun j => ?_, by rw [Nat.min_eq_right (by omega)], by rw [Nat.zero_max]⟩
    simp only [prj, upd]
    by_cases h1 : c + 1 ≤ j ∧ j < c + 1 + k
    · rw [ite_eq_left (by omega), ite_eq_left h1, hcnt _ (by omega) (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = c
      · subst h2; rw [ite_eq_left (by omega), ite_eq_left rfl, ← hcnt _ (Nat.le_refl _) (by omega), hc0v]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  unfold ntCell Cells.cell Cells.splits
  rw [hk, members, hc0v, ite_eq_right (by omega), ite_eq_left rfl, hrest]
  dsimp only
  simp only [hmem]
  obtain ⟨mn1, mn2⟩ := foldl_min_le' L c0
  obtain ⟨mx1, mx2⟩ := le_foldl_max' L c0
  generalize hC' : (fun j => if c + 1 ≤ j ∧ j < c + 1 + k then (vcount P s.ws sp (s.lab j).toNat : Int)
        else upd s.count c (c0 : Int) j) = C'
  by_cases hE : L.foldl min c0 = L.foldl max c0
  · rw [ite_eq_left hE, ite_eq_left hE]
    exact ⟨_, rfl, _, congrArg some (Prod.ext rfl (by simp [hE])), rfl, rfl⟩
  · rw [ite_eq_right hE, ite_eq_right hE]
    have hmx : L.foldl max c0 ≤ P.n := Cells.foldl_max_le L c0 hc0 hLm
    have htn : (toC P sp.wlo sp.wn s.ws).n = P.n := rfl
    rw [htn, ite_eq_right (by omega)]
    have hCv : ∀ o < k, (C' (c + 1 + o)).toNat ∈ L := fun o ho => by
      rw [← hC', ← hLd]; simp only
      rw [ite_eq_left (by omega), Int.toNat_natCast]
      exact List.mem_map.mpr ⟨o, List.mem_range.mpr ho, rfl⟩
    have hC0 : (C' c).toNat = c0 := by
      rw [← hC']; simp only [upd]; rw [ite_eq_right (by omega)]; simp
    have hB : (fun j => if L.foldl min c0 ≤ j ∧ j ≤ L.foldl max c0 then
          (if c0 ≤ j ∧ j ≤ c0 then upd s.bucket c0 1 j else 0) + (mult C' (c + 1) k j : Int)
        else upd s.bucket c0 1 j) =
        Cells.fill C' (Cells.zero (prj s).bucket (L.foldl max c0 + 1 - L.foldl min c0)
          (L.foldl min c0)) (k + 1) c := by
      rw [Cells.fill_eq, Cells.zero_eq]
      funext j
      show _ = _ + ((mult C' c (k + 1) j : Nat) : Int)
      rw [mult_succ, hC0, Int.natCast_add]
      have h0 : ¬ (L.foldl min c0 ≤ j ∧ j ≤ L.foldl max c0) → mult C' (c + 1) k j = 0 := by
        intro hw
        apply List.countP_eq_zero.mpr
        intro o ho hb
        have h1 := hCv o (List.mem_range.mp ho)
        simp only [beq_iff_eq] at hb
        rw [hb] at h1
        have := mn2 _ h1; have := mx2 _ h1; omega
      have hci : ((if c0 = j then 1 else 0 : Nat) : Int) = if c0 = j then 1 else 0 := by
        split <;> rfl
      rw [hci]
      simp only [prj, upd]
      by_cases hw : L.foldl min c0 ≤ j ∧ j ≤ L.foldl max c0
      · repeat' split
        all_goals omega
      · rw [h0 hw]
        repeat' split
        all_goals omega
    rw [hB]
    have hS := scan_eq P.level c e (L.foldl max c0 + 1 - L.foldl min c0) (L.foldl min c0)
      ⟨c, -1, Cells.fill C' (Cells.zero (prj s).bucket (L.foldl max c0 + 1 - L.foldl min c0)
          (L.foldl min c0)) (k + 1) c, s.ptn, s.active, s.numcells, s.hint, s.maxpos, s.longcode⟩
    have htl : (toC P sp.wlo sp.wn s.ws).level = P.level := rfl
    simp only [prj, htl] at hS ⊢
    rw [← place_eq, ← copy_eq, ← isElt_eq', ← addElt_eq, ← delElt_eq]
    dsimp only [toCS] at hS
    rw [← hS]
    dsimp only
    exact ⟨_, rfl, _, congrArg some (Prod.ext rfl (by simp [hE])), rfl, rfl⟩

end Track3.Refine.Pure
