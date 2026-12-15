import Track4.Fn.T3Isautom.PureBits
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Cert.Translator

/-!
# `t3_isautom`'s model computes HexGraphIso's `isautom`

`run_isautom`: on the contract's domain (`Dispatch.IsautomC`: every row a `SetRep` of the
`VSet`, `perm` into `[0, n)`, `n ≤ 64 m`), the model `run` returns `some` of
`Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm`. The bit loop's invariant is `Pending` (what is still
to check: the set bits of `x` in word `w`, then all members in the later words); its fuel
measure is `mu x` (`lo x + 1`, or `0` for `x = 0`) plus `65` per later word. `Sub` and the `*_lt` lemmas are the bound
facts the Kraken proof needs at the loads (`perm[64 w + b]`, `pgp[pj / 64]`).
-/

namespace Track3.Isautom

open BitVec
open NautyVerified.Spec (SetRep SetwordsMem)
open Hex.GraphIso.Nauty (VSet Ctx)

/-- Word-level membership of `q` in row `v`. -/
def R (P : Par) (v q : Nat) : Bool := (P.g (P.m * v + q / 64)).getMsbD (q % 64)

/-- What the bit loop of row `i` at word `w` with pending bits `x` still has to check. -/
def Pending (P : Par) (i w : Nat) (x : BitVec 64) : Prop :=
  (∀ j < 64, x.getMsbD j = true → maps P i (64 * w + j) = true) ∧
  (∀ q, 64 * (w + 1) ≤ q → q < 64 * P.m → R P i q = true → maps P i q = true)

/-- Row `v` passes: every member above `v` maps into row `perm v`. -/
def RowW (P : Par) (v : Nat) : Prop :=
  ∀ q, v < q → q < 64 * P.m → R P v q = true → maps P v q = true

private theorem R_word (P : Par) (v w j : Nat) (hj : j < 64) :
    R P v (64 * w + j) = (P.g (P.m * v + w)).getMsbD j := by
  unfold R
  rw [show (64 * w + j) / 64 = w by omega, show (64 * w + j) % 64 = j by omega]

theorem bits_spec (P : Par) (i : Nat) : ∀ fuel w x, w < P.m →
    mu x + 65 * (P.m - w - 1) < fuel →
    ∃ b, bits P i w x fuel = some b ∧ (b = true ↔ Pending P i w x) := by
  intro fuel
  induction fuel with
  | zero => intro w x _ h; omega
  | succ fuel ih =>
    intro w x hw hf
    rw [bits]
    by_cases hx : x = 0#64
    · subst hx
      rw [ite_eq_left rfl]
      rw [show mu 0#64 = 0 by simp [mu]] at hf
      by_cases hwm : w + 1 = P.m
      · rw [ite_eq_left hwm]
        refine ⟨true, rfl, ?_⟩
        simp only [true_iff]
        refine ⟨fun j _ h => by simp at h, fun q h1 h2 _ => by omega⟩
      · rw [ite_eq_right hwm]
        have hle := mu_le (P.g (P.m * i + (w + 1)))
        obtain ⟨b, hb, hiff⟩ := ih (w + 1) (P.g (P.m * i + (w + 1))) (by omega) (by omega)
        refine ⟨b, hb, hiff.trans ?_⟩
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun j _ h => by simp at h, fun q hq1 hq2 hR => ?_⟩
          by_cases hqw : q < 64 * (w + 2)
          · have hj : q % 64 < 64 := Nat.mod_lt _ (by omega)
            have hq : q = 64 * (w + 1) + q % 64 := by omega
            rw [hq] at hR ⊢
            rw [R_word P i (w + 1) _ hj] at hR
            exact h1 _ hj hR
          · exact h2 q (by omega) hq2 hR
        · rintro ⟨_, h2⟩
          refine ⟨fun j hj h => ?_, fun q hq1 hq2 hR => h2 q (by omega) hq2 hR⟩
          rw [← R_word P i (w + 1) _ hj] at h
          exact h2 _ (by omega) (by omega) h
    · rw [ite_eq_right hx]
      have hb := lo_lt hx
      have hset := getMsbD_lo hx
      by_cases hm : maps P i (64 * w + lo x) = true
      · simp only [hm, ite_true]
        have hlt := mu_clear_lt hx
        have hle := mu_le (x &&& (x - 1#64))
        obtain ⟨b, hb', hiff⟩ := ih w (x &&& (x - 1#64)) hw (by omega)
        refine ⟨b, hb', hiff.trans ?_⟩
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun j hj h => ?_, h2⟩
          by_cases hjb : j = lo x
          · rw [hjb]; exact hm
          · apply h1 j hj
            rw [getMsbD_clear_lo hx hj, h]; simp [hjb]
        · rintro ⟨h1, h2⟩
          refine ⟨fun j hj h => h1 j hj ?_, h2⟩
          rw [getMsbD_clear_lo hx hj] at h
          simp only [Bool.and_eq_true] at h
          exact h.1
      · simp only [hm]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨h1, _⟩
        exact hm (h1 _ hb hset)

theorem first_pending (P : Par) {v : Nat} (hv : v < 64 * P.m) :
    Pending P v (v / 64) (first P v) ↔ RowW P v := by
  have hf : ∀ j < 64, (first P v).getMsbD j = (R P v (64 * (v / 64) + j) && decide (v % 64 < j)) := by
    intro j hj
    unfold first
    rw [getMsbD_and, getMsbD_after v hj, R_word P v _ _ hj]
  constructor
  · rintro ⟨h1, h2⟩ q hq1 hq2 hR
    by_cases hqw : q / 64 = v / 64
    · have hj : q % 64 < 64 := Nat.mod_lt _ (by omega)
      have hq : q = 64 * (v / 64) + q % 64 := by omega
      have hb : (first P v).getMsbD (q % 64) = true := by
        rw [hf _ hj, ← hq, hR]; simp; omega
      have := h1 _ hj hb
      rwa [← hq] at this
    · exact h2 q (by omega) hq2 hR
  · intro h
    refine ⟨fun j hj hb => ?_, fun q hq1 hq2 hR => h q (by omega) hq2 hR⟩
    rw [hf _ hj] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact h _ (by omega) (by omega) hb.1

theorem rows_spec (P : Par) (hnm : P.n ≤ 64 * P.m) : ∀ fuel i, P.n - i < fuel →
    ∃ b, rows P i fuel = some b ∧ (b = true ↔ ∀ v, i ≤ v → v < P.n → RowW P v) := by
  intro fuel
  induction fuel with
  | zero => intro i h; omega
  | succ fuel ih =>
    intro i hf
    rw [rows]
    by_cases hi : P.n ≤ i
    · rw [ite_eq_left hi]
      exact ⟨true, rfl, by simp only [true_iff]; intro v h1 h2; omega⟩
    · rw [ite_eq_right hi]
      have hle := mu_le (first P i)
      obtain ⟨b0, hb0, hiff0⟩ := bits_spec P i (65 * P.m) (i / 64) (first P i) (by omega)
        (by omega)
      rw [hb0]
      have hrow := hiff0.trans (first_pending P (show i < 64 * P.m by omega))
      cases b0 with
      | false =>
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h
        have := hrow.2 (h i (Nat.le_refl _) (by omega))
        simp at this
      | true =>
        obtain ⟨b, hb, hiff⟩ := ih (i + 1) (by omega)
        refine ⟨b, hb, hiff.trans ?_⟩
        constructor
        · intro h v hv1 hv2
          by_cases hvi : v = i
          · subst hvi; exact hrow.1 rfl
          · exact h v (by omega) hv2
        · intro h v hv1 hv2; exact h v (by omega) hv2

/-- The pure statement: on the contract's domain the model computes HexGraphIso's `isautom`. -/
theorem run_isautom {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) (M : Nat)
    (gw : Nat → BitVec 64) (pv : Nat → Int)
    (hrep : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hperm : ∀ x < n, perm[x]! < n) (hnm : n ≤ 64 * M) (_h31 : 64 * M < 2 ^ 31)
    (hpv : ∀ x < n, pv x = (perm[x]! : Int)) :
    run { n := n, m := M, g := gw, perm := pv } = some (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm) := by
  let P : Par := { n := n, m := M, g := gw, perm := pv }
  obtain ⟨b, hb, hiff⟩ := rows_spec P hnm (n + 1) 0 (by simp [P])
  have hR : ∀ v < n, ∀ q < 64 * M, R P v q = rows[v]!.mem q := fun v hv q hq =>
    (hrep v hv).2 q hq
  have hmaps : ∀ v < n, ∀ q < n, maps P v q = rows[perm[v]!]!.mem perm[q]! := by
    intro v hv q hq
    simp only [maps, P, hpv v hv, hpv q hq, Int.toNat_natCast]
    change (_ &&& bit _ != 0#64) = _
    rw [and_bit_ne]
    exact (hrep _ (hperm v hv)).2 _ (by have := hperm q hq; omega)
  show Isautom.rows P 0 (n + 1) = _
  rw [hb]
  congr 1
  apply Bool.eq_iff_iff.2
  rw [hiff, Hex.GraphIso.Nauty.isautom_iff]
  constructor
  · intro h i hi pos hpos hlt
    have hm := VSet.mem_toList.1 hpos
    have hpn := VSet.mem_lt hm
    have := h i (Nat.zero_le _) hi pos hlt (show pos < 64 * M by omega) (by rw [hR i hi pos (by omega)]; exact hm)
    rwa [hmaps i hi pos hpn] at this
  · intro h v _ hv q hq1 hq2 hRq
    rw [hR v hv q hq2] at hRq
    have hqn := VSet.mem_lt hRq
    rw [hmaps v hv q hqn]
    exact h v hv q (VSet.mem_toList.2 hRq) hq1

/-! ## Bound facts for the Kraken proof -/

/-- The pending bits of row `v`'s word `w` are members of the row. -/
def Sub (P : Par) (v w : Nat) (x : BitVec 64) : Prop :=
  ∀ j < 64, x.getMsbD j = true → R P v (64 * w + j) = true

theorem sub_first (P : Par) (v : Nat) : Sub P v (v / 64) (first P v) := by
  intro j hj h
  unfold first at h
  rw [getMsbD_and, Bool.and_eq_true] at h
  rw [R_word P v _ _ hj]; exact h.1

theorem sub_word (P : Par) (v w : Nat) : Sub P v w (P.g (P.m * v + w)) := by
  intro j hj h; rw [R_word P v _ _ hj]; exact h

theorem sub_clear {P : Par} {v w : Nat} {x : BitVec 64} (hs : Sub P v w x) (hx : x ≠ 0#64) :
    Sub P v w (x &&& (x - 1#64)) := by
  intro j hj h
  rw [getMsbD_clear_lo hx hj, Bool.and_eq_true] at h
  exact hs j hj h.1

/-- Any pending bit `j` of word `w` (whichever the loop visits) is a vertex `64 w + j < n`. -/
theorem bit_lt {n : Nat} {rows : Array (VSet n)} {P : Par} {v w : Nat} {x : BitVec 64}
    (hrep : SetRep (fun k => P.g (P.m * v + k)) P.m rows[v]!) (hw : w < P.m)
    (hs : Sub P v w x) {j : Nat} (hj : j < 64) (hxj : x.getMsbD j = true) : 64 * w + j < n := by
  have h := hs _ hj hxj
  have := hrep.2 (64 * w + j) (by omega)
  have h' : rows[v]!.mem (64 * w + j) = true := by rw [← this]; exact h
  exact VSet.mem_lt h'

/-- At a bit step, the vertex `64 w + lo x` is `< n`. -/
theorem idx_lt {n : Nat} {rows : Array (VSet n)} {P : Par} {v w : Nat} {x : BitVec 64}
    (hrep : SetRep (fun k => P.g (P.m * v + k)) P.m rows[v]!) (hw : w < P.m)
    (hs : Sub P v w x) (hx : x ≠ 0#64) : 64 * w + lo x < n :=
  bit_lt hrep hw hs (lo_lt hx) (getMsbD_lo hx)

/-- The words the routine loads are inside the graph block (`m * n` words). -/
theorem load_lt {n M a b : Nat} (ha : a < n) (hb : b < M) : M * a + b < M * n := by
  have : M * (a + 1) ≤ M * n := Nat.mul_le_mul_left _ ha
  rw [Nat.mul_succ] at this; omega

end Track3.Isautom
