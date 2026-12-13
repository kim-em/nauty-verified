import BcBits

/-!
# Facts about the `bestcell_core` model

What the Kraken proof needs of `BestcellCore`'s loops: the scans end inside `[0, n)`, the
starts are `nnt ≤ n / 2` cell starts `i` with `i + 1 < n`, the cache holds rows `< n`, the clear
is a closed form, the pair and window loops bump `bucket[v1]` for the `v1 < v2` passing a test
that does not depend on `bucket` and `bucket[v2]` by their count (`addT`, `cntT`), which keeps
every count in `[0, v2)`, and the argmax returns an index below its range's end.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit addElt)

/-! ## The scans of `ptn` -/

theorem skip_spec (P : Par) : ∀ k i j, skip P k i = some j →
    i ≤ j ∧ P.ptn j ≤ P.level ∧ ∀ t, i ≤ t → t < j → P.level < P.ptn t
  | 0, _, _, h => by cases h
  | k + 1, i, j, h => by
    simp only [skip] at h
    split at h
    · obtain ⟨h1, h2, h3⟩ := skip_spec P k (i + 1) j h
      refine ⟨by omega, h2, fun t ht1 ht2 => ?_⟩
      by_cases e : t = i
      · subst e; omega
      · exact h3 t (by omega) ht2
    · cases h
      exact ⟨Nat.le_refl _, by omega, fun t h1 h2 => by omega⟩

/-- A scan from below `n` ends below `n`, as `ptn[n - 1] ≤ level`. -/
theorem skip_lt {P : Par} (hD : Dom P) {k i j : Nat} (hi : i < P.n) (h : skip P k i = some j) : j < P.n := by
  obtain ⟨h1, h2, h3⟩ := skip_spec P k i j h
  have := hD.last
  by_cases hj : j < P.n
  · exact hj
  · have := h3 (P.n - 1) (by omega) (by omega); omega

/-- The starts recorded in `workperm[0 .. nnt)`: cell starts `i` with `i + 1 < n`. -/
def Starts (P : Par) (nnt : Nat) (wp : Nat → Int) : Prop :=
  ∀ t < nnt, 0 ≤ wp t ∧ wp t + 1 < P.n ∧ P.level < P.ptn (wp t).toNat

theorem starts_upd {P : Par} {nnt : Nat} {wp : Nat → Int} (h : Starts P nnt wp) (j : Nat) (hj : nnt ≤ j) (x : Int) :
    Starts P nnt (upd wp j x) := by
  intro t ht
  simp only [upd, show t ≠ j by omega, if_false]
  exact h t ht

theorem starts_spec {P : Par} (hD : Dom P) : ∀ k i nnt (s : St) nnt' (s' : St),
    starts P k i nnt s = some (nnt', s') → 2 * nnt ≤ i → i ≤ P.n → Starts P nnt s.workperm →
    2 * nnt' ≤ P.n ∧ Starts P nnt' s'.workperm ∧ s'.workset = s.workset ∧ s'.bucket = s.bucket
  | 0, i, nnt, s, nnt', s', h, h1, h2, h3 => by
    simp only [starts] at h
    split at h
    · cases h
    · cases h; exact ⟨by omega, h3, rfl, rfl⟩
  | k + 1, i, nnt, s, nnt', s', h, h1, h2, h3 => by
    simp only [starts] at h
    split at h
    · rename_i hi
      split at h
      · rename_i hp
        split at h
        · rename_i j hj
          obtain ⟨j1, j2, -⟩ := skip_spec P P.n i j hj
          have jn := skip_lt hD hi hj
          have hij : i ≠ j := fun e => by subst e; omega
          have hs : Starts P (nnt + 1) (upd s.workperm nnt i) := by
            intro t ht
            simp only [upd]
            split
            · simp only [Int.toNat_natCast]; exact ⟨by omega, by omega, hp⟩
            · exact h3 t (by omega)
          exact starts_spec hD k (j + 1) (nnt + 1) { s with workperm := upd s.workperm nnt i } nnt' s' h (by omega) (by omega) hs
        · cases h
      · exact starts_spec hD k (i + 1) nnt s nnt' s' h (by omega) (by omega) h3
    · cases h; exact ⟨by omega, h3, rfl, rfl⟩

/-! ## The clear and the cache -/

theorem zeroDown_eq : ∀ k (s : St), zeroDown k s = { s with bucket := fun j => if j < k then 0 else s.bucket j }
  | 0, s => by simp [zeroDown]
  | k + 1, s => by
    rw [zeroDown, zeroDown_eq k]
    congr 1
    funext j
    simp only [upd]
    by_cases h1 : j < k
    · simp [h1, show j ≠ k by omega, show j < k + 1 by omega]
    · by_cases h2 : j = k
      · simp [h2]
      · simp [h1, h2, show ¬ j < k + 1 by omega]

/-- The cached rows `workperm[nnt .. 2nnt)`. -/
def Cached (P : Par) (nnt : Nat) (wp : Nat → Int) : Prop := ∀ t < nnt, 0 ≤ wp (nnt + t) ∧ wp (nnt + t) < P.n

theorem cache_spec {P : Par} (hD : Dom P) (nnt : Nat) : ∀ k i (s : St), i + k = nnt → Starts P nnt s.workperm →
    (∀ t < i, 0 ≤ s.workperm (nnt + t) ∧ s.workperm (nnt + t) < P.n) →
    Starts P nnt (cache P nnt k i s).workperm ∧ Cached P nnt (cache P nnt k i s).workperm ∧
      (cache P nnt k i s).workset = s.workset ∧ (cache P nnt k i s).bucket = s.bucket
  | 0, i, s, hk, h1, h2 => ⟨h1, fun t ht => h2 t (by omega), rfl, rfl⟩
  | k + 1, i, s, hk, h1, h2 => by
    simp only [cache]
    obtain ⟨a0, a1, -⟩ := h1 i (by omega)
    have hl := hD.lab (s.workperm i).toNat (by omega)
    refine cache_spec hD nnt k (i + 1) _ (by omega) (starts_upd h1 _ (by omega) _) ?_
    intro t ht
    simp only [upd]
    split
    · exact hl
    · exact h2 t (by omega)

/-! ## Loops that bump `bucket[v1]` and `bucket[v2]` -/

/-- `bucket[j] + 1` for the `j` in `[lo, lo + k)` passing `T`. -/
def addT (T : Nat → Bool) (b : Nat → Int) (lo k : Nat) : Nat → Int :=
  fun j => if lo ≤ j ∧ j < lo + k ∧ T j = true then b j + 1 else b j

/-- The number of `j` in `[lo, lo + k)` passing `T`. -/
def cntT (T : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cntT T lo k + if T (lo + k) then 1 else 0

theorem cntT_le (T : Nat → Bool) (lo : Nat) : ∀ k, cntT T lo k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by have := cntT_le T lo k; simp only [cntT]; split <;> omega

theorem addT_zero (T : Nat → Bool) (b : Nat → Int) (lo : Nat) : addT T b lo 0 = b := by
  funext j; simp only [addT]; split <;> omega

theorem addT_succ (T : Nat → Bool) (b : Nat → Int) (lo k : Nat) :
    addT T b lo (k + 1) = upd (addT T b lo k) (lo + k) (addT T b lo k (lo + k) + if T (lo + k) then 1 else 0) := by
  funext j
  simp only [addT, upd]
  by_cases e : j = lo + k
  · subst e; simp only [ite_true]; split <;> split <;> simp_all
  · simp only [e, if_false]
    split <;> split <;> (try simp_all) <;> omega

theorem cntT_lo (T : Nat → Bool) : ∀ k lo, cntT T lo (k + 1) = (if T lo then 1 else 0) + cntT T (lo + 1) k
  | 0, lo => by simp [cntT]
  | k + 1, lo => by
    rw [cntT, cntT_lo T k lo, cntT, show lo + (k + 1) = lo + 1 + k by omega]
    omega

/-- One row's bumps: `bucket[j] + 1` for the `j ∈ [lo, lo + k)` passing `T`, and
    `bucket[v2]` plus their number. -/
def rowB (T : Nat → Bool) (b : Nat → Int) (lo k v2 : Nat) : Nat → Int :=
  upd (addT T b lo k) v2 (b v2 + cntT T lo k)

/-- The pair test of the row of `v1`. -/
def pairT (P : Par) (nnt a b : Nat) (wp : Nat → Int) (j : Nat) : Bool := pairTest (row P (wp (nnt + j)).toNat) a b

theorem pairs_eq (P : Par) (nnt v2 a b : Nat) (wp : Nat → Int) :
    ∀ k v1 (s : St), s.workperm = wp → v1 + k ≤ v2 →
    pairs P nnt v2 a b k v1 s = { s with bucket := rowB (pairT P nnt a b wp) s.bucket v1 k v2 }
  | 0, v1, s, _, _ => by
    simp only [pairs, rowB, addT_zero, cntT, Int.natCast_zero, Int.add_zero]
    obtain ⟨w, ws, bk⟩ := s
    simp only [St.mk.injEq, true_and]
    funext j; simp only [upd]; split <;> simp_all
  | k + 1, v1, s, hw, hk => by
    simp only [pairs]
    rw [pairs_eq P nnt v2 a b wp k (v1 + 1) _ (by split <;> simp [bump, hw]) (by omega)]
    subst hw
    simp only [rowB]
    rw [cntT_lo]
    obtain ⟨w, ws, bk⟩ := s
    dsimp only at hk ⊢
    by_cases hT : pairT P nnt a b w v1 = true
    · have hT' : pairTest (row P (w (nnt + v1)).toNat) a b = true := hT
      simp only [hT', hT, ↓reduceIte, bump, St.mk.injEq, true_and]
      funext j
      simp only [upd, addT]
      by_cases e2 : j = v2
      · subst e2; simp only [↓reduceIte]; push_cast; omega
      · by_cases e1 : j = v1
        · subst e1; simp [e2, hT]; intro; omega
        · by_cases t : pairT P nnt a b w j = true <;>
            by_cases r : (v1 + 1 ≤ j ∧ j < v1 + 1 + k) <;> simp [e1, e2, t, r] <;> omega
    · have hT' : ¬ pairTest (row P (w (nnt + v1)).toNat) a b = true := hT
      simp only [hT', hT, Bool.false_eq_true, ↓reduceIte, St.mk.injEq, true_and]
      funext j
      simp only [upd, addT]
      by_cases e2 : j = v2
      · subst e2; simp only [↓reduceIte]; push_cast; omega
      · by_cases e1 : j = v1
        · subst e1; simp [e2, hT]
        · by_cases t : pairT P nnt a b w j = true <;>
            by_cases r : (v1 + 1 ≤ j ∧ j < v1 + 1 + k) <;> simp [e1, e2, t, r] <;> omega

/-- The window test of the row of `v1`. -/
def winT (P : Par) (nnt wlo wn : Nat) (ws : Nat → BitVec 64) (wp : Nat → Int) (j : Nat) : Bool :=
  let r := orDown ws (row P (wp (nnt + j)).toNat) wlo (wn - wlo) (0#64, 0#64)
  r.1 != 0#64 && r.2 != 0#64

theorem pairsW_eq (P : Par) (nnt v2 wlo wn : Nat) (wp : Nat → Int) (ws : Nat → BitVec 64) :
    ∀ k v1 (s : St), s.workperm = wp → s.workset = ws → v1 + k ≤ v2 →
    pairsW P nnt v2 wlo wn k v1 s = { s with bucket := rowB (winT P nnt wlo wn ws wp) s.bucket v1 k v2 }
  | 0, v1, s, _, _, _ => by
    simp only [pairsW, rowB, addT_zero, cntT, Int.natCast_zero, Int.add_zero]
    obtain ⟨w, ws, bk⟩ := s
    simp only [St.mk.injEq, true_and]
    funext j; simp only [upd]; split <;> simp_all
  | k + 1, v1, s, hw, hws, hk => by
    simp only [pairsW]
    rw [pairsW_eq P nnt v2 wlo wn wp ws k (v1 + 1) _ (by split <;> simp [bump, hw])
      (by split <;> simp [bump, hws]) (by omega)]
    subst hw hws
    simp only [rowB]
    rw [cntT_lo]
    obtain ⟨w, ws, bk⟩ := s
    dsimp only at hk ⊢
    by_cases hT : winT P nnt wlo wn ws w v1 = true
    · have hT' : (let r := orDown ws (row P (w (nnt + v1)).toNat) wlo (wn - wlo) (0#64, 0#64); r.1 != 0#64 && r.2 != 0#64) = true := hT
      simp only [hT', hT, ↓reduceIte, bump, St.mk.injEq, true_and]
      funext j
      simp only [upd, addT]
      by_cases e2 : j = v2
      · subst e2; simp only [↓reduceIte]; push_cast; omega
      · by_cases e1 : j = v1
        · subst e1; simp [e2, hT]; intro; omega
        · by_cases t : winT P nnt wlo wn ws w j = true <;>
            by_cases r : (v1 + 1 ≤ j ∧ j < v1 + 1 + k) <;> simp [e1, e2, t, r] <;> omega
    · have hT' : ¬ (let r := orDown ws (row P (w (nnt + v1)).toNat) wlo (wn - wlo) (0#64, 0#64); r.1 != 0#64 && r.2 != 0#64) = true := hT
      simp only [hT', hT, Bool.false_eq_true, ↓reduceIte, St.mk.injEq, true_and]
      funext j
      simp only [upd, addT]
      by_cases e2 : j = v2
      · subst e2; simp only [↓reduceIte]; push_cast; omega
      · by_cases e1 : j = v1
        · subst e1; simp [e2, hT]
        · by_cases t : winT P nnt wlo wn ws w j = true <;>
            by_cases r : (v1 + 1 ≤ j ∧ j < v1 + 1 + k) <;> simp [e1, e2, t, r] <;> omega

/-! ## Rounds and counts -/

/-- The counts at the start of round `v2`: in `[0, v2)`, and `0` from `v2` on. -/
def Bnd (nnt v2 : Nat) (b : Nat → Int) : Prop := ∀ i < nnt, 0 ≤ b i ∧ b i < v2 ∧ (v2 ≤ i → b i = 0)

theorem bnd_init (nnt : Nat) (b : Nat → Int) : Bnd nnt 1 (fun j => if j < nnt then 0 else b j) := by
  intro i hi
  refine ⟨?_, ?_, ?_⟩ <;> simp [hi]

theorem bnd_rowB {nnt v2 : Nat} {b : Nat → Int} (h : Bnd nnt v2 b) (hv : v2 < nnt) (T : Nat → Bool) :
    Bnd nnt (v2 + 1) (rowB T b 0 v2 v2) := by
  intro i hi
  have hc := cntT_le T 0 v2
  obtain ⟨h1, h2, h3⟩ := h i hi
  simp only [rowB, upd, addT]
  by_cases e : i = v2
  · subst e
    have := (h i hi).2.2 (Nat.le_refl _)
    simp only [↓reduceIte]
    omega
  · simp only [e, ↓reduceIte]
    split <;> omega

theorem clear_wp_bk : ∀ k i (s : St), (clear k i s).workperm = s.workperm ∧ (clear k i s).bucket = s.bucket
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, i, s => clear_wp_bk k (i + 1) _

theorem addCell_wp_bk (P : Par) : ∀ k i (s s' : St), addCell P k i s = some s' →
    s'.workperm = s.workperm ∧ s'.bucket = s.bucket
  | 0, _, _, _, h => by cases h
  | k + 1, i, s, s', h => by
    simp only [addCell] at h
    split at h
    · exact addCell_wp_bk P k (i + 1) { s with workset := addElt s.workset (P.lab i).toNat } s' h
    · cases h; exact ⟨rfl, rfl⟩

/-- A round keeps `workperm` and bumps the counts as one row. -/
theorem round_spec (P : Par) (nnt v2 : Nat) (s s' : St) (h : round P nnt v2 s = some s') :
    s'.workperm = s.workperm ∧ ∃ T, s'.bucket = rowB T s.bucket 0 v2 v2 := by
  unfold round at h
  dsimp only at h
  split at h
  · cases h
    rw [pairs_eq P nnt v2 _ _ s.workperm v2 0 s rfl (by omega)]
    exact ⟨rfl, _, rfl⟩
  · split at h
    · cases h
    · rename_i s1 h1
      split at h
      · rename_i wlo wn _ _
        cases h
        obtain ⟨c1, c2⟩ := clear_wp_bk P.m 0 s
        obtain ⟨a1, a2⟩ := addCell_wp_bk P P.n _ _ s1 h1
        rw [pairsW_eq P nnt v2 wlo wn s1.workperm s1.workset v2 0 s1 rfl rfl (by omega)]
        refine ⟨by rw [a1, c1], winT P nnt wlo wn s1.workset s1.workperm, ?_⟩
        dsimp only
        rw [a2, c2]
      · cases h

theorem rows_spec (P : Par) (nnt : Nat) : ∀ k v2 (s s' : St), rows P nnt k v2 s = some s' → v2 + k = nnt →
    Bnd nnt v2 s.bucket → s'.workperm = s.workperm ∧ Bnd nnt nnt s'.bucket
  | 0, v2, s, s', h, hk, hb => by
    cases h; obtain rfl : v2 = nnt := by omega
    exact ⟨rfl, hb⟩
  | k + 1, v2, s, s', h, hk, hb => by
    simp only [rows] at h
    split at h
    · rename_i s1 h1
      obtain ⟨w1, T, b1⟩ := round_spec P nnt v2 s s1 h1
      have hb1 : Bnd nnt (v2 + 1) s1.bucket := by rw [b1]; exact bnd_rowB hb (by omega) T
      obtain ⟨w2, b2⟩ := rows_spec P nnt k (v2 + 1) s1 s' h (by omega) hb1
      exact ⟨w2.trans w1, b2⟩
    · cases h

theorem argmax_lt (b : Nat → Int) : ∀ k i v1 (best : Int), v1 < i → argmax b k i v1 best < i + k
  | 0, i, v1, _, h => by simp only [argmax]; omega
  | k + 1, i, v1, best, h => by
    simp only [argmax]
    split
    · have := argmax_lt b k (i + 1) i (b i) (by omega); omega
    · have := argmax_lt b k (i + 1) v1 best (by omega); omega

end NautyVerified.Hybrid.BcAsm
