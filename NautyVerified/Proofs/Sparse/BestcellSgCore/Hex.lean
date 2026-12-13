import NautyVerified.Proofs.Sparse.BestcellSgCore.Corr
import NautyVerified.Proofs.Sparse.Bestcell.Count
import NautyVerified.Spec.Processnode

/-!
# The model of `bestcell_sg_core` against HexGraphIso's `Sparse.bestcell`

`run_bestcell : RunHex` (`Corr.lean`). The proof follows the model loop by loop, against
the step-by-step form of `Sparse.bestcell` in `Proofs/Sparse/Bestcell/Model.lean`
(`bestcell_eq`, `cells`, `joins`, `bestAt`), reusing the Clight proof's pure lemmas:

* `Inputs.dom`: the inputs are in `Dom` (rows within `e` by `offsets_le`/`offsets_last`,
  neighbours below `n` by `neighbor_lt`);
* the scan (`scan_sim`, with `fill_sim` for a nonsingleton cell) is `cellRun`: `START`,
  `SIZE` (`w1`, `w1 + n/2`) hold the starts and sizes and `NNTCELL` (`w2`) the
  vertex-to-cell indices at every scanned position, `Good` kept (`good_single`,
  `good_nontriv`, `lab` injective by `Spec.surj_inj`);
* `zero_spec`: `HITS` is zero on the cells;
* a count (`count_sim`) is the hit pass with a list (`hitPass_sim` against `hitL`) and the
  list pass (`stackPass_sim` against `listStep`), which from all-zero hits is `joins`
  (`list_joins`) and leaves the hits zero (`joins_zero`); so each count is `countAt`;
* the cell loop (`loop_sim`) is `bestAt` over the counts: a skipped cell's count is at most
  its degree and a stop's at most `nnt` (`countAt_le`), so neither changes the best
  (`bestAt_succ`, `bestAt_skip`); the result is `bestcell_eq`'s by `bestAt_choose`.
-/

namespace NautyVerified.Sparse.BestcellSgCore

open Hex.GraphIso.Nauty (cellEnd)
open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Sparse.RefineSg (upd i32)
open NautyVerified.Proofs.Sparse (offsets_le offsets_last neighbor_lt degree_lt)
open NautyVerified.Proofs.Sparse.Bestcell

section
open Classical
variable {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par}

/-! ## The domain -/

theorem Inputs.row_le (_h : Inputs G lab ptn level P) {k : Nat} (hk : k < n) :
    (Graph.ofGraph G).offsets[k]! + (Graph.ofGraph G).degree k ≤ G.neighbors.size := by
  have h1 := offsets_last G (show k + 1 ≤ n by omega)
  have h2 := offsets_le G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
  unfold Graph.degree
  omega

theorem Inputs.dom (h : Inputs G lab ptn level P) : Dom P where
  n_pos := by rw [h.n_eq]; exact h.n_pos
  n_lt := by rw [h.n_eq]; exact h.n_lt
  last := by
    have := h.n_pos
    rw [h.n_eq, h.ptnEq _ (by omega), h.level_eq]
    exact_mod_cast h.last
  lab := fun i hi => by
    rw [h.n_eq] at hi ⊢
    rw [h.labEq i hi]
    have := h.lab_lt i hi
    omega
  onto := fun p hp => by
    rw [h.n_eq] at hp ⊢
    obtain ⟨j, hj, he⟩ := h.lab_onto p hp
    exact ⟨j, hj, by rw [h.labEq j hj, he]⟩
  deg := fun k hk => by
    rw [h.n_eq] at hk
    rw [h.dEq k hk, h.vEq k hk, Int.toNat_natCast]
    have := h.row_le hk
    have := h.elen_ge
    omega
  e := fun k hk j hj => by
    rw [h.n_eq] at hk ⊢
    rw [h.dEq k hk, Int.toNat_natCast] at hj
    rw [h.vEq k hk]
    have := h.row_le hk
    rw [h.eEq _ (by omega)]
    have := neighbor_lt G (show (Graph.ofGraph G).offsets[k]! + j < G.neighbors.size by omega)
    omega

/-! ## The scan -/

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

/-- The fill loop of the cell at `c` (nonsingleton), from position `j` of it. -/
theorem fill_sim (h : Inputs G lab ptn level P) {c : Nat} (hc : c < n) (nnt : Nat) :
    ∀ k j (s : St), c ≤ j → j ≤ cellEnd ptn level c → cellEnd ptn level c - j < k →
      ∃ w2, fill P nnt k j s = some (cellEnd ptn level c + 1, { s with w2 := w2 }) ∧
        ∀ v, w2 v = if ∃ i, j ≤ i ∧ i ≤ cellEnd ptn level c ∧ lab[i]! = v then (nnt : Int)
          else s.w2 v := by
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

/-- The scan's state against `Cells`: the starts and sizes in `w1`, and `NNTCELL` at every
scanned position's label. -/
def ScanRel (n : Nat) (lab : Array Nat) (c : Cells) (s : St) : Prop :=
  (∀ k < c.starts.size, s.w1 k = (c.starts[k]! : Int) ∧ s.w1 (n / 2 + k) = (c.sizes[k]! : Int)) ∧
  ∀ p < c.first, s.w2 lab[p]! = (c.nntcell[lab[p]!]! : Int)

theorem scan_sim (h : Inputs G lab ptn level P) :
    ∀ k (c : Cells) (s : St), Good n lab c → ScanRel n lab c s → n - c.first < k →
      ∃ s', scan P k c.first c.starts.size s =
          some ((cellRun n lab ptn level (n - c.first) c).starts.size, s') ∧
        ScanRel n lab (cellRun n lab ptn level (n - c.first) c) s' ∧
        Good n lab (cellRun n lab ptn level (n - c.first) c) ∧
        n ≤ (cellRun n lab ptn level (n - c.first) c).first ∧
        s'.w3 = s.w3 ∧ s'.w4 = s.w4 := by
  intro k
  induction k with
  | zero => intro c s _ _ hk; omega
  | succ k ih =>
    intro c s hg hr hk
    rw [scan, h.n_eq]
    by_cases hf : c.first < n
    · rw [ite_eq_left hf]
      have hfst := cellStep_first lab h.ptn_size h.last hf
      have hrun : cellRun n lab ptn level (n - c.first) c =
          cellRun n lab ptn level (n - (Proofs.Sparse.Bestcell.cellStep lab ptn level c).first) (Proofs.Sparse.Bestcell.cellStep lab ptn level c) := by
        rw [show n - c.first = (n - c.first - 1) + 1 by omega, cellRun_succ _ hf]
        exact cellRun_fuel h.ptn_size h.last _ _ _ (by omega) (Nat.le_refl _)
      have hgs := hg.sizes
      by_cases hp : level < ptn[c.first]!
      · rw [ite_eq_left ((h.ptn_gt hf).2 hp)]
        have hstep := cellStep_nontriv (lab := lab) h.ptn_size hf h.last hp
        have hg' := good_nontriv hg h.ptn_size hf h.last hp h.lab_lt h.inj
        have sp := NautyVerified.Spec.cellEnd_spec h.ptn_size hf h.last
        have hgt := cellEnd_gt h.ptn_size hf h.last hp
        obtain ⟨w2, e, hw⟩ := fill_sim h hf c.starts.size P.n c.first
          { s with w1 := upd s.w1 c.starts.size c.first } (Nat.le_refl _) (by omega) (by rw [h.n_eq]; omega)
        rw [h.n_eq] at e
        rw [e]
        dsimp only
        have hhalf := hg'.half
        rw [hstep] at hhalf
        simp only [Array.size_push] at hhalf
        let s1 : St := { s with
          w1 := (upd (upd s.w1 c.starts.size c.first) (n / 2 + c.starts.size)
            ((cellEnd ptn level c.first + 1 - c.first : Nat) : Int)),
          w2 := w2 }
        have hr' : ScanRel n lab (Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 := by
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
              exact ⟨trivial, by congr 1; omega⟩
          · simp only at hp' ⊢
            have hpn : p < n := by omega
            show w2 lab[p]! = _
            rw [hw, mark_get _ _ _ _ _ (by rw [hg.nsize]; exact h.lab_lt p hpn)]
            by_cases hp1 : c.first ≤ p
            · rw [ite_eq_left ⟨p, hp1, by omega, rfl⟩, ite_eq_left ⟨p, List.mem_range'_1.2 ⟨hp1, by omega⟩, rfl⟩]
            · have hn1 : ¬ ∃ i, c.first ≤ i ∧ i ≤ cellEnd ptn level c.first ∧ lab[i]! = lab[p]! := by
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
        obtain ⟨s', e', r1, r2, r3, r4, r5⟩ := ih (Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 hg' hr'
          (by rw [hstep]; simp only; omega)
        have hfs : (Proofs.Sparse.Bestcell.cellStep lab ptn level c).first = cellEnd ptn level c.first + 1 ∧
            (Proofs.Sparse.Bestcell.cellStep lab ptn level c).starts.size = c.starts.size + 1 := by
          rw [hstep]; simp
        rw [← hrun] at e' r1 r2 r3
        rw [hfs.1, hfs.2] at e'
        exact ⟨s', e', r1, r2, r3, r4, r5⟩
      · rw [ite_eq_right (by rw [h.ptn_gt hf]; exact hp)]
        have hp' : ptn[c.first]! ≤ level := by omega
        have hstep := cellStep_single (lab := lab) h.ptn_size hf h.last hp'
        have hg' := good_single hg h.ptn_size hf h.last hp'
        let s1 : St := { s with w2 := upd s.w2 (P.lab c.first).toNat n }
        have hr' : ScanRel n lab (Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 := by
          rw [hstep]
          refine ⟨hr.1, fun p hp1 => ?_⟩
          simp only at hp1 ⊢
          simp only [s1, upd, h.lab_nat hf]
          by_cases hpf : p = c.first
          · subst hpf
            rw [ite_eq_left rfl, hg.rest _ (Nat.le_refl _) hf]
          · rw [ite_eq_right (fun e => hpf (h.inj p c.first (by omega) hf e))]
            exact hr.2 p (by omega)
        obtain ⟨s', e', r1, r2, r3, r4, r5⟩ := ih (Proofs.Sparse.Bestcell.cellStep lab ptn level c) s1 hg' hr'
          (by rw [hstep]; simp only; omega)
        have hfs : (Proofs.Sparse.Bestcell.cellStep lab ptn level c).first = c.first + 1 ∧
            (Proofs.Sparse.Bestcell.cellStep lab ptn level c).starts.size = c.starts.size := by
          rw [hstep]; simp
        rw [← hrun] at e' r1 r2 r3
        rw [hfs.1, hfs.2] at e'
        exact ⟨s', e', r1, r2, r3, r4, r5⟩
    · rw [ite_eq_right hf]
      rw [show n - c.first = 0 by omega]
      exact ⟨s, rfl, hr, hg, by simp only [cellRun]; omega, rfl, rfl⟩

/-! ## `HITS[i] = COUNT[i] = 0` -/

theorem zero_spec : ∀ k i (s : St), (zero k i s).w1 = s.w1 ∧ (zero k i s).w2 = s.w2 ∧
    ∀ j, (zero k i s).w3 j = if i ≤ j ∧ j < i + k then 0 else s.w3 j
  | 0, i, s => ⟨rfl, rfl, fun j => by rw [ite_eq_right (by omega)]; rfl⟩
  | k + 1, i, s => by
    obtain ⟨a, b, c⟩ := zero_spec k (i + 1) { s with w3 := upd s.w3 i 0, w4 := upd s.w4 i 0 }
    refine ⟨a, b, fun j => ?_⟩
    rw [zero, c j]
    simp only [upd]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = i
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-! ## `bestcell_sg_count` -/

theorem i32_id {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : i32 x = x := by
  unfold i32
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The hit pass is `hitL` over the row: `HITS` on the cells, the stack (`w3 + n/2`) the
listed cells. -/
theorem hitPass_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {w2 : Nat → Int} (W2 : ∀ v < n, w2 v = (c.nntcell[v]! : Int)) :
    ∀ (t p : Nat) (w3 : Nat → Int) (H : Array Nat) (L : List Nat), p + t ≤ G.neighbors.size →
      H.size = c.starts.size → (∀ x < c.starts.size, w3 x = (H[x]! : Int)) →
      (∀ i < L.length, w3 (n / 2 + i) = (L[i]! : Int)) → (∀ x : Nat, H[x]! + t < 2 ^ 31) →
      (∀ x ∈ L, x < c.starts.size) →
      (hitPass P w2 t p (w3, L.length)).2 =
          ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2.length ∧
        (∀ x < c.starts.size, (hitPass P w2 t p (w3, L.length)).1 x =
          (((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).1[x]! : Int)) ∧
        (∀ i < ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2.length,
          (hitPass P w2 t p (w3, L.length)).1 (n / 2 + i) =
            (((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2[i]! : Int)) ∧
        (∀ x ∈ ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2,
          x < c.starts.size) ∧
        ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).1.size = c.starts.size := by
  intro t
  induction t with
  | zero => intro p w3 H L _ hs h3 hl _ hm; exact ⟨rfl, h3, hl, hm, hs⟩
  | succ t ih =>
    intro p w3 H L hp hs h3 hl hb hm
    have hpn : p < G.neighbors.size := by omega
    have hnb := neighbor_lt G hpn
    rw [List.range'_succ, List.foldl_cons, hitPass, h.eEq p hpn, Int.toNat_natCast,
      W2 _ hnb, h.n_eq]
    generalize hx : c.nntcell[(Graph.ofGraph G).neighbor p]! = x
    by_cases hxn : x = n
    · rw [ite_eq_right (by rw [hxn]; exact fun e => e rfl)]
      have e : hitL (Graph.ofGraph G) c.nntcell (H, L) p = (H, L) := by
        unfold hitL; rw [hx, ite_eq_right (by simp [hxn])]
      rw [e]
      exact ih (p + 1) w3 H L (by omega) hs h3 hl (fun y => by have := hb y; omega) hm
    · rw [ite_eq_left (by exact_mod_cast hxn), Int.toNat_natCast]
      have hxK : x < c.starts.size := by
        rcases hg.idx _ hnb with e | e
        · rw [hx] at e; exact absurd e hxn
        · rw [← hx]; exact e
      have hxs : x < H.size := by omega
      have hw3x := h3 x hxK
      have hbx := hb x
      have e : hitL (Graph.ofGraph G) c.nntcell (H, L) p =
          (H.set! x (H[x]! + 1), if H[x]! = 0 then L ++ [x] else L) := by
        unfold hitL; rw [hx, ite_eq_left (by simp [hxn])]
      rw [e]
      -- the bound and the updated hits
      have hH' : ∀ y, (H.set! x (H[x]! + 1))[y]! + t < 2 ^ 31 := fun y => by
        rw [get_set]; split
        · omega
        · have := hb y; omega
      have hs' : (H.set! x (H[x]! + 1)).size = c.starts.size := by rw [size_set, hs]
      by_cases hz : H[x]! = 0
      · rw [ite_eq_left (by rw [hw3x, hz]; rfl), ite_eq_left hz]
        have hne : ∀ i, n / 2 + i ≠ x := fun i => by omega
        have := ih (p + 1) (upd (upd w3 (n / 2 + L.length) x) x
            (i32 (upd w3 (n / 2 + L.length) x x + 1))) (H.set! x (H[x]! + 1)) (L ++ [x])
          (by omega) hs' (fun y hy => by
            simp only [upd]
            rw [get_set]
            by_cases hyx : y = x
            · subst hyx
              rw [ite_eq_left rfl, ite_eq_right (hne _).symm, hw3x, ite_eq_left ⟨rfl, hxs⟩,
                i32_id (by omega) (by omega)]
              push_cast; rfl
            · have a1 : ¬ (x = y ∧ x < H.size) := fun e => hyx e.1.symm
              have a2 : ¬ y = n / 2 + L.length := by omega
              simp only [hyx, a1, a2, ↓reduceIte]
              exact h3 y hy)
          (fun i hi => by
            simp only [upd, List.length_append, List.length_singleton] at hi ⊢
            rw [ite_eq_right (hne i), get_concat]
            by_cases hi' : i < L.length
            · rw [ite_eq_right (by omega), ite_eq_left hi']; exact hl i hi'
            · rw [ite_eq_left (by omega), ite_eq_right hi', ite_eq_left (by omega)])
          hH' (fun y hy => by
            rcases List.mem_append.1 hy with hy | hy
            · exact hm y hy
            · rw [List.mem_singleton.1 hy]; exact hxK)
        simpa only [List.length_append, List.length_singleton] using this
      · rw [ite_eq_right (by rw [hw3x]; exact_mod_cast hz), ite_eq_right hz]
        have hne : ∀ i, n / 2 + i ≠ x := fun i => by omega
        exact ih (p + 1) (upd w3 x (i32 (w3 x + 1))) (H.set! x (H[x]! + 1)) L (by omega) hs'
          (fun y hy => by
            simp only [upd]
            rw [get_set]
            by_cases hyx : y = x
            · subst hyx
              rw [ite_eq_left rfl, hw3x, ite_eq_left ⟨rfl, hxs⟩, i32_id (by omega) (by omega)]
              push_cast; rfl
            · rw [ite_eq_right hyx, ite_eq_right (fun e => hyx e.1.symm)]
              exact h3 y hy)
          (fun i hi => by simp only [upd]; rw [ite_eq_right (hne i)]; exact hl i hi) hH' hm

/-- The stack pass is `listStep` over the listed cells. -/
theorem stackPass_sim (h : Inputs G lab ptn level P) {c : Cells} (hK : 2 * c.starts.size ≤ n)
    {w1 : Nat → Int} (W1 : ∀ k < c.starts.size, w1 (n / 2 + k) = (c.sizes[k]! : Int)) :
    ∀ (L : List Nat) (hh : Nat) (w3 : Nat → Int) (A : Array Nat) (cnt : Nat),
      A.size = c.starts.size → (∀ x < c.starts.size, w3 x = (A[x]! : Int)) →
      (∀ i < L.length, w3 (n / 2 + hh + i) = (L[i]! : Int)) → (∀ x ∈ L, x < c.starts.size) →
      (stackPass P w1 L.length hh (w3, cnt)).2 = (L.foldl (listStep c.sizes) (A, cnt)).2 ∧
        ∀ x < c.starts.size, (stackPass P w1 L.length hh (w3, cnt)).1 x =
          ((L.foldl (listStep c.sizes) (A, cnt)).1[x]! : Int)
  | [], _, _, _, _, _, h3, _, _ => ⟨rfl, h3⟩
  | y :: L, hh, w3, A, cnt, hs, h3, hl, hm => by
    have hyK := hm y (.head _)
    have hy : w3 (n / 2 + hh) = (y : Int) := by simpa using hl 0 (by simp)
    rw [List.length_cons, stackPass, List.foldl_cons, h.n_eq, hy, Int.toNat_natCast, h3 y hyK,
      W1 y hyK]
    have e : listStep c.sizes (A, cnt) y =
        (A.set! y 0, if A[y]! < c.sizes[y]! then cnt + 1 else cnt) := rfl
    rw [e]
    have ec : ((if (A[y]! : Int) < (c.sizes[y]! : Int) then cnt + 1 else cnt) =
        if A[y]! < c.sizes[y]! then cnt + 1 else cnt) := by
      by_cases hc : A[y]! < c.sizes[y]!
      · rw [ite_eq_left (by exact_mod_cast hc), ite_eq_left hc]
      · rw [ite_eq_right (by exact_mod_cast hc), ite_eq_right hc]
    rw [ec]
    exact stackPass_sim h hK W1 L (hh + 1) (upd w3 y 0) (A.set! y 0) _ (by rw [size_set, hs])
      (fun x hx => by
        simp only [upd]
        rw [get_set]
        by_cases hxy : x = y
        · rw [ite_eq_left hxy, ite_eq_left ⟨hxy.symm, by omega⟩]; rfl
        · rw [ite_eq_right hxy, ite_eq_right (fun e => hxy e.1.symm)]; exact h3 x hx)
      (fun i hi => by
        simp only [upd]
        rw [ite_eq_right (by omega), show n / 2 + (hh + 1) + i = n / 2 + hh + (i + 1) by omega]
        simpa using hl (i + 1) (by simp; omega))
      (fun x hx => hm x (.tail _ hx))

/-- A count from all-zero hits is `joins`'s, and leaves the hits zero. -/
theorem count_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {s : St}
    (W1 : ∀ k < c.starts.size, s.w1 (n / 2 + k) = (c.sizes[k]! : Int))
    (W2 : ∀ v < n, s.w2 v = (c.nntcell[v]! : Int)) (W3 : ∀ x < c.starts.size, s.w3 x = 0)
    {H : Array Nat} (hH : Zero c.starts.size H) {u : Nat} (hu : u < n) :
    (count P s (P.v u) (P.d u).toNat).2 = (joins (Graph.ofGraph G) c.nntcell c.sizes H u).2 ∧
      (count P s (P.v u) (P.d u).toNat).1.w1 = s.w1 ∧
      (count P s (P.v u) (P.d u).toNat).1.w2 = s.w2 ∧
      ∀ x < c.starts.size, (count P s (P.v u) (P.d u).toNat).1.w3 x = 0 := by
  let g := Graph.ofGraph G
  have hrow := h.row_le hu
  rw [h.vEq u hu, h.dEq u hu, Int.toNat_natCast]
  obtain ⟨a1, a2, a3, a4, a5⟩ := hitPass_sim h hg hK W2 (g.degree u) (g.offsets[u]!) s.w3 H []
    hrow hH.1 (fun x hx => by rw [W3 x hx, hH.2 x]; rfl) (fun i hi => absurd hi (by simp))
    (fun x => by rw [hH.2 x]; have : g.degree u ≤ n := degree_lt G hu; have := h.n_lt; omega)
    (fun x hx => absurd hx (by simp))
  generalize hF : (List.range' (g.offsets[u]!) (g.degree u)).foldl (hitL g c.nntcell) (H, []) = F
    at a1 a2 a3 a4 a5
  have hR : row g u = List.range' (g.offsets[u]!) (g.degree u) := rfl
  have hb : ∀ k ∈ rowCells g c.nntcell (row g u), k < H.size := by
    rw [hH.1, hR]; exact rowCells_lt hg hrow
  obtain ⟨-, j2, j3⟩ := list_joins g c.nntcell c.sizes hH.2 (row g u) hb
  rw [hR, hF] at j2 j3
  unfold count
  generalize hr : hitPass P s.w2 (g.degree u) (g.offsets[u]!) (s.w3, 0) = r at a1 a2 a3
  obtain ⟨w3a, hc⟩ := r
  simp only at a1 a2 a3 ⊢
  subst a1
  obtain ⟨b1, b2⟩ := stackPass_sim h hK W1 F.2 0 w3a F.1 0 a5 a2
    (fun i hi => by rw [Nat.add_zero]; exact a3 i hi) a4
  generalize hq : stackPass P s.w1 F.2.length 0 (w3a, 0) = q at b1 b2
  obtain ⟨w3b, cnt⟩ := q
  simp only at b1 b2 ⊢
  have hj : joins g c.nntcell c.sizes H u = (row g u).foldl (countStep g c.nntcell c.sizes)
      ((row g u).foldl (hitStep g c.nntcell) H, 0) := rfl
  have hz := (joins_zero g c.nntcell c.sizes hH.2 u).2.1
  rw [hj, hR] at hz ⊢
  rw [← j3] at hz ⊢
  refine ⟨b1, by first | rfl | trivial, by first | rfl | trivial, fun x hx => ?_⟩
  rw [b2 x hx, hz x]; rfl

/-! ## The cell loop -/

/-- The scan's results in the state, with the hits zero. -/
structure Inv (n : Nat) (c : Cells) (s : St) : Prop where
  w1 : ∀ k < c.starts.size, s.w1 k = (c.starts[k]! : Int) ∧ s.w1 (n / 2 + k) = (c.sizes[k]! : Int)
  w2 : ∀ v < n, s.w2 v = (c.nntcell[v]! : Int)
  w3 : ∀ x < c.starts.size, s.w3 x = 0

theorem loop_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) :
    ∀ r q (jm : Nat × Int) (s : St), q + r = c.starts.size →
      jm = bestAt (countAt (Graph.ofGraph G) lab c) q → Inv n c s →
      (cellLoop P c.starts.size r q jm s).1 = bestAt (countAt (Graph.ofGraph G) lab c) c.starts.size ∧
        (cellLoop P c.starts.size r q jm s).2.w1 = s.w1 := by
  intro r
  induction r with
  | zero => intro q jm s hq hjm _; rw [Nat.add_zero] at hq; subst hq; exact ⟨hjm, rfl⟩
  | succ r ih =>
    intro q jm s hq hjm hI
    have hqK : q < c.starts.size := by omega
    have hcb := fun i (hi : i < c.starts.size) => countAt_le (G := G) hg h.lab_lt hi
    rw [cellLoop]
    by_cases hb : jm.2 ≥ (c.starts.size : Int)
    · rw [ite_eq_left hb]
      refine ⟨?_, rfl⟩
      rw [hjm] at hb ⊢
      exact (bestAt_skip _ q _ (by omega) fun i h1 h2 => by
        have := (hcb i h2).2; omega).symm
    · rw [ite_eq_right hb]
      have hst := hg.startLt q hqK
      have hu : (P.lab (s.w1 q).toNat).toNat = lab[c.starts[q]!]! := by
        rw [(hI.w1 q hqK).1, Int.toNat_natCast, h.lab_nat hst]
      have hun := h.lab_lt _ hst
      unfold cellStep
      rw [hu]
      dsimp only
      rw [h.dEq _ hun]
      have hsucc := bestAt_succ (countAt (Graph.ofGraph G) lab c) q
      by_cases hd : ((Graph.ofGraph G).degree lab[c.starts[q]!]! : Int) > jm.2
      · rw [ite_eq_left hd]
        rw [← h.dEq _ hun]
        let Pq := ((List.range q).foldl (pick (Graph.ofGraph G) lab c)
          (Array.replicate c.starts.size 0, 0, 0)).1
        have hZ : Zero c.starts.size Pq := zero_pick _ lab c _ _ (zero_init _)
        obtain ⟨c1, c2, c3, c4⟩ := count_sim h hg hK (fun k hk => (hI.w1 k hk).2) hI.w2 hI.w3 hZ hun
        have hcnt : (joins (Graph.ofGraph G) c.nntcell c.sizes Pq lab[c.starts[q]!]!).2 =
            countAt (Graph.ofGraph G) lab c q := rfl
        rw [hcnt] at c1
        generalize hC : count P s (P.v lab[c.starts[q]!]!) (P.d lab[c.starts[q]!]!).toNat = C
          at c1 c2 c3 c4
        obtain ⟨s', k⟩ := C
        simp only at c1 c2 c3 c4 ⊢
        subst c1
        have hI' : Inv n c s' := ⟨fun k hk => by rw [c2]; exact hI.w1 k hk,
          fun v hv => by rw [c3]; exact hI.w2 v hv, c4⟩
        by_cases hgt : (countAt (Graph.ofGraph G) lab c q : Int) > jm.2
        · rw [ite_eq_left hgt]
          obtain ⟨e1, e2⟩ := ih (q + 1) _ s' (by omega)
            (by rw [hsucc, ← hjm, ite_eq_left hgt]) hI'
          exact ⟨e1, by rw [e2, c2]⟩
        · rw [ite_eq_right hgt]
          obtain ⟨e1, e2⟩ := ih (q + 1) _ s' (by omega)
            (by rw [hsucc, ← hjm, ite_eq_right hgt]) hI'
          exact ⟨e1, by rw [e2, c2]⟩
      · rw [ite_eq_right hd]
        have := (hcb q hqK).1
        exact ih (q + 1) _ s (by omega) (by rw [hsucc, ← hjm, ite_eq_right (by omega)]) hI

/-! ## The routine -/

theorem run_bestcell : RunHex := by
  intro n G lab ptn level P s h
  unfold run
  rw [ite_eq_left h.dom, h.n_eq]
  let c0 : Cells := ⟨#[], #[], Array.replicate n n, 0⟩
  obtain ⟨s1, e1, r1, g1, f1, -, -⟩ := scan_sim h (n + 1) c0 s (good_start h.lab_lt)
    ⟨fun k hk => absurd hk (by simp [c0]), fun p hp => absurd hp (by simp [c0])⟩ (by simp [c0])
  have e1' : scan P (n + 1) 0 0 s = some ((cells n lab ptn level).starts.size, s1) := e1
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
  · rw [ite_eq_left hK0, hbe, ite_eq_left (by simp [Array.isEmpty, hK0])]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hK0]
    have hK : 2 * c.starts.size ≤ n := by have := g1'.half; have := g1'.fle; omega
    obtain ⟨z1, z2, z3⟩ := zero_spec c.starts.size 0 s1
    have hI : Inv n c (zero c.starts.size 0 s1) :=
      ⟨fun k hk => by rw [z1]; exact r1'.1 k hk,
       fun v hv => by
         obtain ⟨p, hp, rfl⟩ := h.lab_onto v hv
         rw [z2]; exact r1'.2 p (by omega),
       fun x hx => by rw [z3, ite_eq_left (by omega)]⟩
    obtain ⟨l1, l2⟩ := loop_sim h g1' hK c.starts.size 0 (0, -1) _ (by omega) (by simp [bestAt]) hI
    generalize hL : cellLoop P c.starts.size c.starts.size 0 (0, -1) (zero c.starts.size 0 s1) = L
      at l1 l2
    obtain ⟨⟨j, mx⟩, s3⟩ := L
    simp only at l1 l2 ⊢
    refine ⟨s3, ?_⟩
    have hjK : j < c.starts.size := by
      rcases bestAt_bound (countAt (Graph.ofGraph G) lab c) c.starts.size with ⟨h0, -⟩ | ⟨-, h1, -⟩
      · exact absurd h0 hK0
      · rw [← l1] at h1; exact h1
    have hj : (bestAt (countAt (Graph.ofGraph G) lab c) c.starts.size).1 = j := by rw [← l1]
    rw [hbe, ite_eq_right (by simp [Array.isEmpty, hK0]), bestAt_choose _ lab c (by omega), hj, l2,
      z1, (r1'.1 j hjK).1]

end

end NautyVerified.Sparse.BestcellSgCore
