import Track4.Sp.Fn.T3Targetcell.Model
import Track4.Sp.Fn.T3Targetcell.PureLib
import NautyVerified.Spec.Processnode

/-!
# `t3s_targetcell`'s model: the inputs, the scan and the zeroing

`Inputs`: the model's read-only inputs hold the graph `G`, `lab` (a permutation) and `ptn`
(closed at `level`). `scan_sim`: the scan (`scan`, `fill`) is `cellRun`: `START`, `SIZE`
(`w1`, `w1 + n/2`) hold the starts and sizes of the nonsingleton cells, `FIRST` (`w4`) their first
vertices, `NNTCELL` (`w2`) the vertex-to-cell indices at every scanned position (`ScanRel`); `HITS`
(`w3`) is untouched. `zero_spec`: `zero` clears `HITS[0 .. nnt)` and nothing else.
Adapted from track 2's `BestcellSgCore/Hex.lean` (`fill_sim`, `scan_sim`), with `FIRST`.
-/

namespace Track3.SpTargetcell

open Hex.GraphIso.Nauty (cellEnd)
open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Proofs.Sparse.Bestcell
open Track4.Sp.Fn.TargetcellSg.JP (offLe offLast nbLt degLe)

/-- The model inputs `P` hold the graph `G`, `lab` and `ptn` on `n` vertices at `level`. -/
structure Inputs {n : Nat} (G : Hex.SparseGraph n) (lab ptn : Array Nat) (level : Nat) (P : Par) :
    Prop where
  n_eq : P.n = n
  level_eq : P.level = (level : Int)
  n_pos : 0 < n
  n_lt : n < 2 ^ 30
  vEq : ∀ k < n, P.v k = (Graph.ofGraph G).offsets[k]!
  dEq : ∀ k < n, P.d k = ((Graph.ofGraph G).degree k : Int)
  eEq : ∀ j < G.neighbors.size, P.e j = ((Graph.ofGraph G).neighbor j : Int)
  labEq : ∀ i < n, P.lab i = (lab[i]! : Int)
  lab_lt : ∀ i < n, lab[i]! < n
  lab_onto : ∀ p < n, ∃ j < n, lab[j]! = p
  ptn_size : ptn.size = n
  ptnEq : ∀ i < n, P.ptn i = (ptn[i]! : Int)
  last : ptn[n - 1]! ≤ level

section
open Classical
variable {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par}

theorem Inputs.row_le (_h : Inputs G lab ptn level P) {k : Nat} (hk : k < n) :
    (Graph.ofGraph G).offsets[k]! + (Graph.ofGraph G).degree k ≤ G.neighbors.size := by
  have h1 := offLast G (show k + 1 ≤ n by omega)
  have h2 := offLe G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
  unfold Graph.degree
  omega

theorem Inputs.inj (h : Inputs G lab ptn level P) :
    ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b :=
  NautyVerified.Spec.surj_inj (f := fun j => lab[j]!) h.lab_lt fun v hv => by
    obtain ⟨j, hj, he⟩ := h.lab_onto v hv
    exact ⟨j, hj, he⟩

theorem Inputs.ptn_gt (h : Inputs G lab ptn level P) {i : Nat} (hi : i < n) :
    P.ptn i > P.level ↔ level < ptn[i]! := by
  rw [h.ptnEq i hi, h.level_eq]; omega

theorem Inputs.lab_nat (h : Inputs G lab ptn level P) {i : Nat} (hi : i < n) :
    (P.lab i).toNat = lab[i]! := by
  rw [h.labEq i hi, Int.toNat_natCast]

/-! ## The scan -/

/-- The fill loop of the cell at `c` (nonsingleton), from position `j` of it. -/
theorem fill_sim (h : Inputs G lab ptn level P) {c : Nat} (hc : c < n) (nnt : Nat) :
    ∀ k j (w2 : Nat → Int), c ≤ j → j ≤ cellEnd ptn level c → cellEnd ptn level c - j < k →
      ∃ w2', fill P nnt k j w2 = some (cellEnd ptn level c + 1, w2') ∧
        ∀ v, w2' v = if ∃ i, j ≤ i ∧ i ≤ cellEnd ptn level c ∧ lab[i]! = v then (nnt : Int)
          else w2 v := by
  have sp := NautyVerified.Spec.cellEnd_spec h.ptn_size hc h.last
  intro k
  induction k with
  | zero => intro j s _ _ hk; omega
  | succ k ih =>
    intro j s h1 h2 hk
    have hj : j < n := by omega
    rw [fill, h.lab_nat hj]
    by_cases he : j = cellEnd ptn level c
    · subst he
      rw [ite_eq_right (by rw [h.ptn_gt hj]; omega)]
      refine ⟨_, rfl, fun v => ?_⟩
      simp only [upd]
      by_cases hv : v = lab[cellEnd ptn level c]!
      · rw [ite_eq_left hv, ite_eq_left ⟨_, Nat.le_refl _, Nat.le_refl _, hv.symm⟩]
      · rw [ite_eq_right hv, ite_eq_right]
        rintro ⟨i, hi1, hi2, hi3⟩
        exact hv (by rw [← hi3, show i = cellEnd ptn level c by omega])
    · rw [ite_eq_left (by rw [h.ptn_gt hj]; exact sp.2.2.2 j h1 (by omega))]
      obtain ⟨w2, e, hw⟩ := ih (j + 1) _ (by omega) (by omega) (by omega)
      refine ⟨w2, e, fun v => ?_⟩
      rw [hw v]
      simp only [upd]
      by_cases h3 : ∃ i, j + 1 ≤ i ∧ i ≤ cellEnd ptn level c ∧ lab[i]! = v
      · obtain ⟨i, hi1, hi2, hi3⟩ := h3
        rw [ite_eq_left ⟨i, hi1, hi2, hi3⟩, ite_eq_left ⟨i, by omega, hi2, hi3⟩]
      · rw [ite_eq_right h3]
        by_cases hv : v = lab[j]!
        · rw [ite_eq_left hv, ite_eq_left ⟨j, Nat.le_refl _, by omega, hv.symm⟩]
        · rw [ite_eq_right hv, ite_eq_right]
          rintro ⟨i, hi1, hi2, hi3⟩
          by_cases hij : i = j
          · exact hv (by rw [← hi3, hij])
          · exact h3 ⟨i, by omega, hi2, hi3⟩

/-- The scan's state against `Cells`: the starts, sizes and first vertices in `w1`, `w1 + n/2`
and `w4`, and `NNTCELL` at every scanned position's label. -/
def ScanRel (n : Nat) (lab : Array Nat) (c : Cells) (s : St) : Prop :=
  (∀ k < c.starts.size, s.w1 k = (c.starts[k]! : Int) ∧ s.w1 (n / 2 + k) = (c.sizes[k]! : Int) ∧
    s.w4 k = (lab[c.starts[k]!]! : Int)) ∧
  ∀ p < c.first, s.w2 lab[p]! = (c.nntcell[lab[p]!]! : Int)

theorem scan_sim (h : Inputs G lab ptn level P) :
    ∀ k (c : Cells) (s : St), Good n lab c → ScanRel n lab c s → n - c.first ≤ k →
      ∃ s', scan P k c.first c.starts.size s =
          some ((cellRun n lab ptn level (n - c.first) c).starts.size, s') ∧
        ScanRel n lab (cellRun n lab ptn level (n - c.first) c) s' ∧
        Good n lab (cellRun n lab ptn level (n - c.first) c) ∧
        n ≤ (cellRun n lab ptn level (n - c.first) c).first ∧
        s'.w3 = s.w3 := by
  intro k
  induction k with
  | zero =>
    intro c s hg hr hk
    rw [scan, h.n_eq, if_neg (by omega), show n - c.first = 0 by omega]
    exact ⟨s, rfl, hr, hg, by simp only [cellRun]; omega, rfl⟩
  | succ k ih =>
    intro c s hg hr hk
    rw [scan, h.n_eq]
    by_cases hf : c.first < n
    · rw [ite_eq_left hf]
      have hfst := cellStep_first lab h.ptn_size h.last hf
      have hrun : cellRun n lab ptn level (n - c.first) c =
          cellRun n lab ptn level (n - (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c).first)
            (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c) := by
        rw [show n - c.first = (n - c.first - 1) + 1 by omega, cellRun_succ _ hf]
        exact cellRun_fuel h.ptn_size h.last _ _ _ (by omega) (Nat.le_refl _)
      have hgs := hg.sizes
      by_cases hp : level < ptn[c.first]!
      · rw [ite_eq_left ((h.ptn_gt hf).2 hp)]
        have hstep := cellStep_nontriv (lab := lab) h.ptn_size hf h.last hp
        have hg' := good_nontriv hg h.ptn_size hf h.last hp h.lab_lt h.inj
        have sp := NautyVerified.Spec.cellEnd_spec h.ptn_size hf h.last
        have hgt := cellEnd_gt h.ptn_size hf h.last hp
        obtain ⟨w2, e, hw⟩ := fill_sim h hf c.starts.size P.n c.first s.w2
          (Nat.le_refl _) (by omega) (by rw [h.n_eq]; omega)
        rw [h.n_eq] at e
        dsimp only
        rw [e]
        dsimp only
        have hhalf := hg'.half
        rw [hstep] at hhalf
        simp only [Array.size_push] at hhalf
        let s1 : St := { s with
          w1 := (upd (upd s.w1 c.starts.size c.first) (n / 2 + c.starts.size)
            ((cellEnd ptn level c.first + 1 - c.first : Nat) : Int)),
          w2 := w2, w4 := upd s.w4 c.starts.size (P.lab c.first) }
        have hr' : ScanRel n lab (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 := by
          rw [hstep]
          refine ⟨fun k hk => ?_, fun p hp' => ?_⟩
          · simp only [Array.size_push] at hk
            simp only [s1, upd]
            rw [push_get, push_get, hgs]
            have hK1 : c.starts.size < n / 2 := by omega
            by_cases hk' : k < c.starts.size
            · have a1 : k ≠ n / 2 + c.starts.size := by omega
              have a2 : k ≠ c.starts.size := by omega
              have a3 : n / 2 + k ≠ n / 2 + c.starts.size := by omega
              have a4 : n / 2 + k ≠ c.starts.size := by omega
              simp only [a1, a2, a3, a4, hk', ↓reduceIte]
              exact hr.1 k hk'
            · have hkK : k = c.starts.size := by omega
              subst hkK
              have a1 : c.starts.size ≠ n / 2 + c.starts.size := by omega
              simp only [a1, Nat.lt_irrefl, ↓reduceIte]
              exact ⟨trivial, by congr 1; omega, h.labEq _ hf⟩
          · simp only at hp' ⊢
            have hpn : p < n := by omega
            show w2 lab[p]! = _
            rw [hw, mark_get _ _ _ _ _ (by rw [hg.nsize]; exact h.lab_lt p hpn)]
            by_cases hp1 : c.first ≤ p
            · rw [ite_eq_left ⟨p, hp1, by omega, rfl⟩,
                ite_eq_left ⟨p, List.mem_range'_1.2 ⟨hp1, by omega⟩, rfl⟩]
            · have hn1 : ¬ ∃ i, c.first ≤ i ∧ i ≤ cellEnd ptn level c.first ∧
                  lab[i]! = lab[p]! := by
                rintro ⟨i, hi1, hi2, hi3⟩
                have := h.inj i p (by omega) hpn hi3
                omega
              have hn2 : ¬ ∃ j ∈ List.range' c.first (cellEnd ptn level c.first + 1 - c.first),
                  lab[j]! = lab[p]! := by
                rintro ⟨i, hi, hi3⟩
                rw [List.mem_range'_1] at hi
                exact hn1 ⟨i, hi.1, by omega, hi3⟩
              rw [ite_eq_right hn1, ite_eq_right hn2]
              exact hr.2 p (by omega)
        obtain ⟨s', e', r1, r2, r3, r4⟩ := ih (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 hg' hr'
          (by rw [hstep]; simp only; omega)
        have hfs : (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c).first = cellEnd ptn level c.first + 1 ∧
            (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c).starts.size = c.starts.size + 1 := by
          rw [hstep]; simp
        rw [← hrun] at e' r1 r2 r3
        rw [hfs.1, hfs.2] at e'
        refine ⟨s', ?_, r1, r2, r3, r4⟩
        rw [← e']
      · rw [ite_eq_right (by rw [h.ptn_gt hf]; exact hp)]
        have hp' : ptn[c.first]! ≤ level := by omega
        have hstep := cellStep_single (lab := lab) h.ptn_size hf h.last hp'
        have hg' := good_single hg h.ptn_size hf h.last hp'
        let s1 : St := { s with w2 := upd s.w2 (P.lab c.first).toNat n }
        have hr' : ScanRel n lab (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 := by
          rw [hstep]
          refine ⟨hr.1, fun p hp1 => ?_⟩
          simp only at hp1 ⊢
          simp only [s1, upd, h.lab_nat hf]
          by_cases hpf : p = c.first
          · subst hpf
            rw [ite_eq_left rfl, hg.rest _ (Nat.le_refl _) hf]
          · rw [ite_eq_right (fun e => hpf (h.inj p c.first (by omega) hf e))]
            exact hr.2 p (by omega)
        obtain ⟨s', e', r1, r2, r3, r4⟩ := ih (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 hg' hr'
          (by rw [hstep]; simp only; omega)
        have hfs : (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c).first = c.first + 1 ∧
            (NautyVerified.Proofs.Sparse.Bestcell.cellStep lab ptn level c).starts.size = c.starts.size := by
          rw [hstep]; simp
        rw [← hrun] at e' r1 r2 r3
        rw [hfs.1, hfs.2] at e'
        exact ⟨s', e', r1, r2, r3, r4⟩
    · rw [ite_eq_right hf]
      rw [show n - c.first = 0 by omega]
      exact ⟨s, rfl, hr, hg, by simp only [cellRun]; omega, rfl⟩

/-! ## `HITS[i] = 0` -/

theorem zero_spec : ∀ k i (w3 : Nat → Int) (j : Nat),
    zero k i w3 j = if i ≤ j ∧ j < i + k then 0 else w3 j
  | 0, i, w3, j => by rw [ite_eq_right (by omega)]; rfl
  | k + 1, i, w3, j => by
    rw [zero, zero_spec k (i + 1)]
    simp only [upd]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = i
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

end

end Track3.SpTargetcell
