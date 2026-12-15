import Track4.Fn.T3Isautom.PureMain

/-!
# `t3_isautom`: the visit order does not matter, and every read is in bounds

The iteration-8 asm (and `Model.bits`) takes the members of a word from the lowest set bit
(`b = popcnt(x ^ -x)`, the *largest* element of the word first, then `x &= x - 1`). The C
(naugraph.c's `isautom`, and the iteration-3 asm with `bsr`) takes the *least* element first.
This file states both facts the change of order needs, as named theorems:

* `bits_order_indep` / `rows_order_indep` / `run_order_indep`: the model `run` returns the same
  answer as `runC`, the model of the C's order (`bitsC`: `b = clz x`, clear `1 <<< (63 - b)`;
  this is the iteration-3 model, verbatim). Both compute `Pending`/`RowW` (`bits_spec`,
  `bitsC_spec`), a statement about the *set* of pending bits only: the conjunction over the set,
  with `some false` exactly when one conjunct fails. So the answer, `true` or the early `false`,
  does not depend on which order the bits are tested in. (Both then equal
  `Hex.GraphIso.Nauty.isautom`: `run_isautom`, `runC_isautom`.)
* `reads_in_bounds`: for *any* pending bit `j` of the current word, whichever the loop visits
  first, the three loads at that bit step are in bounds: `perm[64 w + j]` (`64 w + j < n`),
  `pgp[pj >> 6]` (`m * perm[i] + perm[64 w + j] / 64 < m * n`), and the graph word itself
  (`m * i + w < m * n`). The Kraken proof uses it at the bit step (`Loop.bits_loop`).
-/

namespace Track3.Isautom

open BitVec
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

/-! ## The C's order (least element first): the iteration-3 model -/

/-- The bit loop in the C's order: `b = clz x` (the least pending element), cleared with
`x ^^^ (1 <<< (63 - b))`. Otherwise identical to `bits`. -/
def bitsC (P : Par) (i w : Nat) (x : BitVec 64) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if x = 0#64 then
      if w + 1 = P.m then some true
      else bitsC P i (w + 1) (P.g (P.m * i + (w + 1))) fuel
    else
      let b := x.clz.toNat
      if maps P i (64 * w + b) then bitsC P i w (x ^^^ (1#64 <<< (63 - b))) fuel
      else some false

/-- The row loop over `bitsC`. -/
def rowsC (P : Par) (i : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    if P.n ≤ i then some true
    else
      match bitsC P i (i / 64) (first P i) (65 * P.m) with
      | none => none
      | some false => some false
      | some true => rowsC P (i + 1) fuel

/-- The routine in the C's order. -/
def runC (P : Par) : Option Bool := rowsC P 0 (P.n + 1)

private theorem R_word' (P : Par) (v w j : Nat) (hj : j < 64) :
    R P v (64 * w + j) = (P.g (P.m * v + w)).getMsbD j := by
  unfold R
  rw [show (64 * w + j) / 64 = w by omega, show (64 * w + j) % 64 = j by omega]

/-- `bitsC` computes `Pending` (the iteration-3 `bits_spec`). -/
theorem bitsC_spec (P : Par) (i : Nat) : ∀ fuel w x, w < P.m →
    (64 - x.clz.toNat) + 65 * (P.m - w - 1) < fuel →
    ∃ b, bitsC P i w x fuel = some b ∧ (b = true ↔ Pending P i w x) := by
  intro fuel
  induction fuel with
  | zero => intro w x _ h; omega
  | succ fuel ih =>
    intro w x hw hf
    rw [bitsC]
    by_cases hx : x = 0#64
    · subst hx
      rw [ite_eq_left rfl]
      rw [clz_zero] at hf
      by_cases hwm : w + 1 = P.m
      · rw [ite_eq_left hwm]
        refine ⟨true, rfl, ?_⟩
        simp only [true_iff]
        refine ⟨fun j _ h => by simp at h, fun q h1 h2 _ => by omega⟩
      · rw [ite_eq_right hwm]
        have hle := clz_toNat_le (P.g (P.m * i + (w + 1)))
        obtain ⟨b, hb, hiff⟩ := ih (w + 1) (P.g (P.m * i + (w + 1))) (by omega) (by omega)
        refine ⟨b, hb, hiff.trans ?_⟩
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun j _ h => by simp at h, fun q hq1 hq2 hR => ?_⟩
          by_cases hqw : q < 64 * (w + 2)
          · have hj : q % 64 < 64 := Nat.mod_lt _ (by omega)
            have hq : q = 64 * (w + 1) + q % 64 := by omega
            rw [hq] at hR ⊢
            rw [R_word' P i (w + 1) _ hj] at hR
            exact h1 _ hj hR
          · exact h2 q (by omega) hq2 hR
        · rintro ⟨_, h2⟩
          refine ⟨fun j hj h => ?_, fun q hq1 hq2 hR => h2 q (by omega) hq2 hR⟩
          rw [← R_word' P i (w + 1) _ hj] at h
          exact h2 _ (by omega) (by omega) h
    · rw [ite_eq_right hx]
      have hb := clz_toNat_lt hx
      have hset := getMsbD_clz hx
      by_cases hm : maps P i (64 * w + x.clz.toNat) = true
      · simp only [hm, ite_true]
        have hlt := clz_lt_clz_clear hx
        have hle := clz_toNat_le (x ^^^ (1#64 <<< (63 - x.clz.toNat)))
        obtain ⟨b, hb', hiff⟩ := ih w (x ^^^ (1#64 <<< (63 - x.clz.toNat))) hw (by omega)
        refine ⟨b, hb', hiff.trans ?_⟩
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun j hj h => ?_, h2⟩
          by_cases hjb : j = x.clz.toNat
          · rw [hjb]; exact hm
          · apply h1 j hj
            rw [getMsbD_clear x hb hset hj, h]; simp [hjb]
        · rintro ⟨h1, h2⟩
          refine ⟨fun j hj h => h1 j hj ?_, h2⟩
          rw [getMsbD_clear x hb hset hj] at h
          simp only [Bool.and_eq_true] at h
          exact h.1
      · simp only [hm]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨h1, _⟩
        exact hm (h1 _ hb hset)

/-! ## (a) The answer does not depend on the visit order -/

/-- **Order independence of the bit loop.** With enough fuel for each, the lowest-bit-first
loop `bits` (the asm) and the least-element-first loop `bitsC` (the C) return the same answer:
`some true` iff every pending member maps, `some false` otherwise (each computes `Pending`, a
statement about the set of pending bits). -/
theorem bits_order_indep (P : Par) (i w : Nat) (x : BitVec 64) (f fC : Nat) (hw : w < P.m)
    (hf : mu x + 65 * (P.m - w - 1) < f)
    (hfC : (64 - x.clz.toNat) + 65 * (P.m - w - 1) < fC) :
    bits P i w x f = bitsC P i w x fC := by
  obtain ⟨b, hb, hiff⟩ := bits_spec P i f w x hw hf
  obtain ⟨c, hc, hiffC⟩ := bitsC_spec P i fC w x hw hfC
  rw [hb, hc]
  congr 1
  exact Bool.eq_iff_iff.2 (hiff.trans hiffC.symm)

/-- **Order independence of the row loop**, from row `i` on. -/
theorem rows_order_indep (P : Par) (hnm : P.n ≤ 64 * P.m) : ∀ fuel i,
    rows P i fuel = rowsC P i fuel := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    rw [rows, rowsC]
    by_cases hi : P.n ≤ i
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hle := mu_le (first P i)
      have hleC := clz_toNat_le (first P i)
      rw [bits_order_indep P i (i / 64) (first P i) (65 * P.m) (65 * P.m) (by omega)
        (by omega) (by omega)]
      split <;> simp_all

/-- **Order independence of the routine**: the asm's order gives the C's answer. -/
theorem run_order_indep (P : Par) (hnm : P.n ≤ 64 * P.m) : run P = runC P :=
  rows_order_indep P hnm (P.n + 1) 0

/-- The C's order also computes HexGraphIso's `isautom` (via `run_order_indep` and
`run_isautom`). -/
theorem runC_isautom {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) (M : Nat)
    (gw : Nat → BitVec 64) (pv : Nat → Int)
    (hrep : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hperm : ∀ x < n, perm[x]! < n) (hnm : n ≤ 64 * M) (h31 : 64 * M < 2 ^ 31)
    (hpv : ∀ x < n, pv x = (perm[x]! : Int)) :
    runC { n := n, m := M, g := gw, perm := pv } =
      some (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm) := by
  rw [← run_order_indep _ hnm]
  exact run_isautom rows perm M gw pv hrep hperm hnm h31 hpv

/-! ## (b) Every read is in bounds, whatever the order -/

/-- **Every load of a bit step is in bounds, for any pending bit `j`** (so for any visit order):
row `i < n`, word `w < m`, the pending bits `x` of word `w` are members of row `i` (`Sub`),
`perm` maps into `[0, n)`. Then the vertex `64 w + j` indexes `perm` (`< n`), its image's word
`pgp[perm[64 w + j] >> 6]` is inside the graph (`< m n` words), and so is the graph word
`m i + w` that `x` came from. -/
theorem reads_in_bounds {n : Nat} {rows : Array (VSet n)} (P : Par) {i w : Nat} {x : BitVec 64}
    (hrep : SetRep (fun k => P.g (P.m * i + k)) P.m rows[i]!)
    (hperm : ∀ q < n, (P.perm q).toNat < n) (hnm : n ≤ 64 * P.m)
    (hi : i < n) (hw : w < P.m) (hs : Sub P i w x) {j : Nat} (hj : j < 64)
    (hxj : x.getMsbD j = true) :
    64 * w + j < n ∧
      P.m * (P.perm i).toNat + (P.perm (64 * w + j)).toNat / 64 < P.m * n ∧
      P.m * i + w < P.m * n := by
  have hq : 64 * w + j < n := bit_lt hrep hw hs hj hxj
  have hpq := hperm _ hq
  have hpi := hperm _ hi
  exact ⟨hq, load_lt hpi (by omega), load_lt hi hw⟩

end Track3.Isautom
