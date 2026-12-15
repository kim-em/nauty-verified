import NautyVerified.Proofs.Sparse.IsautomSgCore.Model
import HexGraphIso.Nauty.Sparse.Autom
import HexGraphIso.Nauty.Sparse.Rows

/-!
# The model computes HexGraphIso's `isautom`

`Rep P G perm`: the model's inputs `P` are the graph `G` (`v` its offsets, `d` its degrees, `e`
its neighbours), the array `perm` and `digraph = 0`. `Fresh s`: the counter is in `[0, 32000]`
and no mark exceeds it. `loop_isautom`: from a fresh state, the model's loop over all rows
returns `Sparse.isautom (ofGraph G) perm` and leaves a fresh state.
-/

namespace NautyVerified.Sparse.IsautomSgCore

open Hex.GraphIso.Nauty.Sparse (Graph RowOk Image isautom_rows)
open NautyVerified.Sparse.RefineSg (upd)

/-- `P` describes `G`, `perm` and `digraph = 0`. -/
structure Rep {n : Nat} (P : Par) (G : Hex.SparseGraph n) (perm : Array Nat) : Prop where
  hn : P.n = n
  hdg : P.digraph = 0
  hv : ∀ k < n, P.v k = (Graph.ofGraph G).offsets[k]!
  hd : ∀ k < n, P.d k = ((Graph.ofGraph G).degree k : Int)
  he : ∀ k < n, ∀ j < (Graph.ofGraph G).degree k,
    P.e ((Graph.ofGraph G).offsets[k]! + j) = ((Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[k]! + j) : Int)
  hp : ∀ k < n, P.p k = (perm[k]! : Int)
  hperm : ∀ k < n, perm[k]! < n
  hoff : ∀ k < n, (Graph.ofGraph G).offsets[k + 1]! = (Graph.ofGraph G).offsets[k]! + (Graph.ofGraph G).degree k
  hnb : ∀ q, q < (Graph.ofGraph G).offsets[n]! → (Graph.ofGraph G).neighbor q < n

/-- The counter in `[0, 32000]`, every mark at most the counter. -/
def Fresh (s : St) : Prop := 0 ≤ s.val ∧ s.val ≤ 32000 ∧ ∀ x, (s.mark x : Int) ≤ s.val

theorem markLoop_spec (P : Par) (t : Nat) :
    ∀ (k q : Nat) (mk : Nat → Nat) (x : Nat), markLoop P t k q mk x =
      if ∃ j < k, (P.p (P.e (q + j)).toNat).toNat = x then t else mk x
  | 0, q, mk, x => by simp [markLoop]
  | k + 1, q, mk, x => by
    rw [markLoop, markLoop_spec P t k (q + 1)]
    by_cases h : ∃ j < k, (P.p (P.e (q + 1 + j)).toNat).toNat = x
    · obtain ⟨j, hj, e⟩ := h
      rw [if_pos ⟨j, hj, e⟩, if_pos ⟨j + 1, by omega, by rw [← e, show q + (j + 1) = q + 1 + j by omega]⟩]
    · rw [if_neg h]
      simp only [upd]
      by_cases h0 : x = (P.p (P.e q).toNat).toNat
      · rw [if_pos h0, if_pos ⟨0, by omega, by rw [Nat.add_zero, h0]⟩]
      · rw [if_neg h0, if_neg]
        rintro ⟨j, hj, e⟩
        rcases j with _ | j
        · exact h0 (by rw [← e, Nat.add_zero])
        · exact h ⟨j, by omega, by rw [← e, show q + (j + 1) = q + 1 + j by omega]⟩

theorem check_spec (P : Par) (t : Nat) (mk : Nat → Nat) :
    ∀ (k q : Nat), check P t mk k q = true ↔ ∀ j < k, mk (P.e (q + j)).toNat = t
  | 0, q => by simp [check]
  | k + 1, q => by
    rw [check, Bool.and_eq_true, beq_iff_eq, check_spec P t mk k (q + 1)]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · simpa using h0
      · have := h j (by omega); rwa [show q + 1 + j = q + (j + 1) by omega] at this
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun j hj => by
        have := h (j + 1) (by omega); rwa [show q + (j + 1) = q + 1 + j by omega] at this⟩

variable {n : Nat} {P : Par} {G : Hex.SparseGraph n} {perm : Array Nat}

/-- A row of a fresh state: the model's answer is `RowOk` (or a fixed vertex), and the state
    stays fresh. -/
theorem row_spec (R : Rep P G perm) (i : Nat) (hi : i < n) (s : St) (hs : Fresh s) :
    ((row P i s).1 = true ↔ (perm[i]! ≠ i → RowOk (Graph.ofGraph G) perm i)) ∧ Fresh (row P i s).2 := by
  have hpi := R.hperm i hi
  have ep : (P.p i).toNat = perm[i]! := by rw [R.hp i hi]; simp
  unfold row
  by_cases hfix : P.p i = i ∧ P.digraph = 0
  · rw [if_pos hfix]
    refine ⟨⟨fun _ h => ?_, fun _ => rfl⟩, hs⟩
    have e : perm[i]! = i := by rw [← ep, hfix.1]; simp
    exact absurd e h
  rw [if_neg hfix]
  have hne : perm[i]! ≠ i := fun e => hfix ⟨by rw [R.hp i hi, e], R.hdg⟩
  simp only [ep]
  by_cases hdeg : P.d perm[i]! ≠ P.d i
  · rw [if_pos hdeg]
    refine ⟨⟨fun h => absurd h Bool.false_ne_true, fun h => ?_⟩, hs⟩
    exact absurd (by rw [R.hd _ hpi, R.hd i hi, (h hne).1]) hdeg
  rw [if_neg hdeg]
  have hdeg' : (Graph.ofGraph G).degree perm[i]! = (Graph.ofGraph G).degree i := by
    have := Decidable.of_not_not hdeg; rw [R.hd _ hpi, R.hd i hi] at this; exact_mod_cast this
  -- the reset
  obtain ⟨hv0, hv1, hmk⟩ := hs
  have hr : 1 ≤ (reset s).val ∧ (reset s).val ≤ 32000 ∧ ∀ x, ((reset s).mark x : Int) < (reset s).val := by
    unfold reset
    split
    · exact ⟨Int.le_refl _, by decide, fun _ => by simp⟩
    · rename_i hlt
      exact ⟨by dsimp only; omega, by dsimp only; omega, fun x => by have := hmk x; dsimp only; omega⟩
  generalize reset s = s' at hr ⊢
  obtain ⟨r1, r2, r3⟩ := hr
  have ht : (lo s'.val : Int) = s'.val := by unfold lo; omega
  have hdi : ((P.d i).toNat) = (Graph.ofGraph G).degree i := by rw [R.hd i hi]; simp
  rw [hdi]
  have hmark : ∀ x, markLoop P (lo s'.val) ((Graph.ofGraph G).degree i) (P.v i) s'.mark x = lo s'.val ↔
      ∃ j < (Graph.ofGraph G).degree i, perm[(Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[i]! + j)]! = x := by
    intro x
    rw [markLoop_spec]
    have hne' : s'.mark x ≠ lo s'.val := by have := r3 x; omega
    by_cases hx : ∃ j < (Graph.ofGraph G).degree i, (P.p (P.e (P.v i + j)).toNat).toNat = x
    · rw [if_pos hx]
      obtain ⟨j, hj, e⟩ := hx
      refine iff_of_true rfl ⟨j, hj, ?_⟩
      rw [← e, R.hv i hi, R.he i hi j hj]
      have hq : (Graph.ofGraph G).offsets[i]! + j < (Graph.ofGraph G).offsets[n]! := by
        have := R.hoff i hi
        have : (Graph.ofGraph G).offsets[i + 1]! ≤ (Graph.ofGraph G).offsets[n]! := G.offset_mono (Nat.succ_le_of_lt hi) (Nat.le_refl n)
        omega
      rw [R.hp _ (by simpa using R.hnb _ hq)]; simp
    · rw [if_neg hx]
      refine iff_of_false hne' ?_
      rintro ⟨j, hj, e⟩
      refine hx ⟨j, hj, ?_⟩
      have hq : (Graph.ofGraph G).offsets[i]! + j < (Graph.ofGraph G).offsets[n]! := by
        have := R.hoff i hi
        have : (Graph.ofGraph G).offsets[i + 1]! ≤ (Graph.ofGraph G).offsets[n]! := G.offset_mono (Nat.succ_le_of_lt hi) (Nat.le_refl n)
        omega
      rw [R.hv i hi, R.he i hi j hj, R.hp _ (by simpa using R.hnb _ hq)]; simpa using e
  refine ⟨?_, ⟨by dsimp only; omega, by dsimp only; omega, fun x => ?_⟩⟩
  · rw [check_spec]
    constructor
    · intro h _
      refine ⟨hdeg', fun e he1 he2 => ?_⟩
      have hj : e - (Graph.ofGraph G).offsets[perm[i]!]! < (Graph.ofGraph G).degree i := by have := R.hoff _ hpi; omega
      have := h _ hj
      rw [R.hv _ hpi, R.he _ hpi _ (by rw [hdeg']; exact hj), show (Graph.ofGraph G).offsets[perm[i]!]! + (e - (Graph.ofGraph G).offsets[perm[i]!]!) = e by
        omega] at this
      simp only [Int.toNat_natCast] at this
      obtain ⟨j, hj', e'⟩ := (hmark _).mp this
      exact ⟨(Graph.ofGraph G).offsets[i]! + j, by omega, by have := R.hoff i hi; omega, e'⟩
    · intro h j hj
      obtain ⟨-, h2⟩ := h hne
      have hpj : j < (Graph.ofGraph G).degree perm[i]! := by rw [hdeg']; exact hj
      obtain ⟨e', h1, h3, h4⟩ := h2 ((Graph.ofGraph G).offsets[perm[i]!]! + j) (by omega) (by have := R.hoff _ hpi; omega)
      rw [R.hv _ hpi, R.he _ hpi _ hpj]
      simp only [Int.toNat_natCast]
      exact (hmark _).mpr ⟨e' - (Graph.ofGraph G).offsets[i]!, by have := R.hoff i hi; omega, by
        rw [show (Graph.ofGraph G).offsets[i]! + (e' - (Graph.ofGraph G).offsets[i]!) = e' by omega]; exact h4⟩
  · dsimp only
    rw [markLoop_spec]
    split
    · omega
    · have := r3 x; omega

theorem loop_spec (R : Rep P G perm) : ∀ (k i : Nat) (s : St), i + k ≤ n → Fresh s →
    ((loop P k i s).1 = true ↔ ∀ c, i ≤ c → c < i + k → perm[c]! ≠ c → RowOk (Graph.ofGraph G) perm c) ∧
      Fresh (loop P k i s).2
  | 0, i, s, _, hs => ⟨iff_of_true rfl fun c h1 h2 => absurd h2 (by omega), hs⟩
  | k + 1, i, s, hk, hs => by
    have hrow := row_spec R i (by omega) s hs
    revert hrow
    rcases hr : row P i s with ⟨_ | _, s'⟩ <;> intro hrow
    · have eL : loop P (k + 1) i s = (false, s') := by simp only [loop, hr]
      rw [eL]
      refine ⟨⟨fun h => absurd h Bool.false_ne_true, fun h => ?_⟩, hrow.2⟩
      exact absurd (hrow.1.mpr (h i (Nat.le_refl _) (by omega))) Bool.false_ne_true
    · have eL : loop P (k + 1) i s = loop P k (i + 1) s' := by simp only [loop, hr]
      rw [eL]
      have ih := loop_spec R k (i + 1) s' (by omega) hrow.2
      refine ⟨⟨fun h c h1 h2 => ?_, fun h => ih.1.mpr fun c h1 h2 => h c (by omega) (by omega)⟩, ih.2⟩
      by_cases hc : c = i
      · subst hc; exact hrow.1.mp rfl
      · exact ih.1.mp h c (by omega) (by omega)

/-- **The model's loop is `isautom`.** -/
theorem loop_isautom (R : Rep P G perm) (s : St) (hs : Fresh s) :
    (loop P n 0 s).1 = Hex.GraphIso.Nauty.Sparse.isautom (Graph.ofGraph G) perm ∧ Fresh (loop P n 0 s).2 := by
  have h := loop_spec R n 0 s (by omega) hs
  refine ⟨?_, h.2⟩
  apply Bool.eq_iff_iff.mpr
  rw [h.1, isautom_rows G perm R.hperm]
  exact ⟨fun h' c hc => h' c (Nat.zero_le _) (by omega), fun h' c _ hc => h' c (by omega)⟩

end NautyVerified.Sparse.IsautomSgCore
