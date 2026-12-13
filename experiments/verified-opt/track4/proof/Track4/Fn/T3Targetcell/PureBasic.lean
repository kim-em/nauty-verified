import Track4.Fn.T3Targetcell.Model
import NautyVerified.Spec.Bestcell
import NautyVerified.Spec.Setwords

/-!
# `t3_targetcell`'s model: the straight-line loops

The loops `F`, `S`, `I`, `A` of `Track3.Targetcell.run` against HexGraphIso's `cells`,
`startsOf` (`NautyVerified.Spec.Bestcell`) and `argmaxLoop`, and the bit test `adj` against
`SetRep`.
-/

namespace Track3.Targetcell.Pure

open Hex.GraphIso.Nauty (VSet Ctx cells argmaxLoop)
open NautyVerified.Spec (SetRep SetwordsMem bitAt getMsbD_bitAt cellEnd_spec)
open NautyVerified.Spec.Bestcell

local notation "hce" => Hex.GraphIso.Nauty.cellEnd

/-! ## Bits -/

theorem bit_eq (c : Nat) : bit c = bitAt (c % 64) := by
  have h : ∀ j : Fin 64, (1#64 <<< 63) >>> j.val = BitVec.ofNat 64 (2 ^ (63 - j.val)) := by
    decide
  exact h ⟨c % 64, Nat.mod_lt _ (by decide)⟩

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

theorem and_bit_ne (x : BitVec 64) (c : Nat) : (x &&& bit c != 0) = x.getMsbD (c % 64) := by
  rw [bit_eq]; exact and_bitAt_ne _ (Nat.mod_lt _ (by decide))

theorem adj_eq {n : Nat} {P : Par} {r c : Nat} {X : VSet n}
    (h : SetRep (fun w => P.g (P.m * r + w)) P.m X) (hc : c < n) : adj P r c = X.mem c := by
  rw [← h.2 c (by have := h.1; omega)]
  simp only [adj, SetwordsMem]
  exact and_bit_ne _ _

/-! ## Hypotheses on the read-only inputs -/

/-- The partition facts the loops use (from `PartOk` and the memory views). -/
structure PHyp (P : Par) (n level : Nat) (labv ptnv : Array Nat) : Prop where
  n_eq : P.n = n
  lev : P.level = level
  ptnSize : ptnv.size = n
  ptnLast : ptnv[n - 1]! ≤ level
  ptn : ∀ i < n, P.ptn i = (ptnv[i]! : Int)
  lab : ∀ i < n, P.lab i = (labv[i]! : Int)
  labSmall : ∀ j < n, labv[j]! < n

section
variable {P : Par} {n level : Nat} {labv ptnv : Array Nat} (H : PHyp P n level labv ptnv)
include H

theorem gt_iff {i : Nat} (hi : i < n) : P.ptn i > P.level ↔ level < ptnv[i]! := by
  rw [H.ptn i hi, H.lev]; omega

/-! ## S: cell ends and the starts -/

theorem cellEnd_some {c : Nat} (hc : c < n) :
    ∀ k j, c ≤ j → j ≤ hce ptnv level c → hce ptnv level c - j ≤ k →
      cellEnd P k j = some (hce ptnv level c) := by
  have sp := cellEnd_spec H.ptnSize hc H.ptnLast
  intro k
  induction k with
  | zero =>
    intro j h1 h2 h3
    have hj : j = hce ptnv level c := by omega
    subst hj
    rw [cellEnd, ite_eq_right (by rw [gt_iff H sp.2.1]; omega)]
  | succ k ih =>
    intro j h1 h2 h3
    rw [cellEnd]
    by_cases hj : j = hce ptnv level c
    · subst hj; rw [ite_eq_right (by rw [gt_iff H sp.2.1]; omega)]
    · rw [ite_eq_left (by rw [gt_iff H (by omega)]; exact sp.2.2.2 j h1 (by omega))]
      exact ih (j + 1) (by omega) (by omega) (by omega)

theorem getElem!_append_left' {l : List Nat} {k : Nat} (l' : List Nat) (hk : k < l.length) :
    (l ++ l')[k]! = l[k]! := by
  rw [getElem!_pos (l ++ l') k (by simp; omega), getElem!_pos l k hk, List.getElem_append_left]

theorem starts_spec :
    ∀ k c nnt (wp : Nat → Int) (pre : List Nat), c ≤ n → n - c ≤ k → nnt = pre.length →
      (∀ i < nnt, wp i = (pre[i]! : Int)) →
      ∃ wp', starts P k c nnt wp =
          some ((pre ++ startsOf (cells.go ptnv level n (n - c) c)).length, wp') ∧
        ∀ i < (pre ++ startsOf (cells.go ptnv level n (n - c) c)).length,
          wp' i = ((pre ++ startsOf (cells.go ptnv level n (n - c) c))[i]! : Int) := by
  intro k
  induction k with
  | zero =>
    intro c nnt wp pre hc hk hn hw
    have hcn : c = n := by omega
    subst hcn
    rw [starts_end _ _ (by omega), List.append_nil]
    refine ⟨wp, ?_, fun i hi => hw i (by omega)⟩
    rw [starts, ite_eq_right (by rw [H.n_eq]; omega), hn]
  | succ k ih =>
    intro c nnt wp pre hc hk hn hw
    by_cases hcn : c < n
    · have sp := cellEnd_spec H.ptnSize hcn H.ptnLast
      rw [starts_step H.ptnSize H.ptnLast hcn]
      rw [starts, ite_eq_left (by rw [H.n_eq]; exact hcn)]
      by_cases hp : level < ptnv[c]!
      · rw [ite_eq_left ((gt_iff H hcn).2 hp), ite_eq_left hp,
          cellEnd_some H hcn (P.n - c) c (by omega) sp.1 (by rw [H.n_eq]; omega)]
        simp only
        obtain ⟨wp', h1, h2⟩ := ih (hce ptnv level c + 1) (nnt + 1) (upd wp nnt (c : Int))
          (pre ++ [c]) (by omega) (by omega) (by simp [hn]) (by
            intro i hi
            simp only [upd]
            by_cases hin : i = nnt
            · subst hin; rw [ite_eq_left rfl, hn, getElem!_pos (pre ++ [c]) pre.length (by simp)]
              simp
            · rw [ite_eq_right hin, hw i (by omega), getElem!_pos (pre ++ [c]) i (by simp; omega),
                getElem!_pos pre i (by omega), List.getElem_append_left])
        refine ⟨wp', ?_, ?_⟩
        · rw [h1, List.append_assoc]
        · intro i hi; rw [h2 i (by simpa [List.append_assoc] using hi), List.append_assoc]
      · rw [ite_eq_right (fun h => hp ((gt_iff H hcn).1 h)), ite_eq_right hp, List.nil_append]
        have he : hce ptnv level c = c := cellEnd_self H.ptnSize H.ptnLast hcn (by omega)
        rw [he]
        exact ih (c + 1) nnt wp pre (by omega) (by omega) hn hw
    · have hcn' : c = n := by omega
      subst hcn'
      rw [starts_end _ _ (by omega), List.append_nil]
      refine ⟨wp, ?_, fun i hi => hw i (by omega)⟩
      rw [starts, ite_eq_right (by rw [H.n_eq]; omega), hn]

/-- The starts list `S` of `bestcell` and its run. -/
theorem starts_run (wp : Nat → Int) :
    ∃ wp', starts P P.n 0 0 wp =
        some ((startsOf (cells.go ptnv level n (n - 0) 0)).length, wp') ∧
      ∀ i < (startsOf (cells.go ptnv level n (n - 0) 0)).length,
        wp' i = ((startsOf (cells.go ptnv level n (n - 0) 0))[i]! : Int) := by
  have := starts_spec H P.n 0 0 wp [] (by omega) (by rw [H.n_eq]; omega) rfl (fun i hi => by omega)
  simpa using this

/-! ## F -/

theorem first_spec :
    ∀ k i, i ≤ n → n - i ≤ k → (∀ y < i, ptnv[y]! ≤ level) →
      let r := first P k i
      r ≤ n ∧ (∀ y < r, ptnv[y]! ≤ level) ∧ (r < n → level < ptnv[r]!) := by
  intro k
  induction k with
  | zero =>
    intro i h1 h2 h3
    simp only [first]
    exact ⟨h1, h3, fun h => by omega⟩
  | succ k ih =>
    intro i h1 h2 h3
    simp only [first]
    by_cases hc : i < P.n ∧ P.ptn i ≤ P.level
    · rw [ite_eq_left hc]
      have hi : i < n := by rw [← H.n_eq]; exact hc.1
      have : ptnv[i]! ≤ level := by have := hc.2; rw [H.ptn i hi, H.lev] at this; omega
      exact ih (i + 1) (by omega) (by omega) (fun y hy => by
        rcases Nat.lt_or_ge y i with h | h
        · exact h3 y h
        · have : y = i := by omega
          subst this; assumption)
    · rw [ite_eq_right hc]
      refine ⟨h1, h3, fun hi => ?_⟩
      rw [H.n_eq] at hc
      have : ¬ P.ptn i ≤ P.level := fun h => hc ⟨hi, h⟩
      rw [H.ptn i hi, H.lev] at this; omega

end

/-! ## I -/

theorem init_spec (P : Par) (nnt : Nat) :
    ∀ k i (s : St), nnt - i ≤ k →
      (∀ x < i, s.bucket x = 0 ∧ s.workperm (nnt + x) = P.lab (s.workperm x).toNat) →
      ∀ x < nnt, (init P nnt k i s).bucket x = 0 ∧ (init P nnt k i s).workperm x = s.workperm x ∧
        (init P nnt k i s).workperm (nnt + x) = P.lab (s.workperm x).toNat ∧
        (init P nnt k i s).ws = s.ws := by
  intro k
  induction k with
  | zero =>
    intro i s hk hs x hx
    exact ⟨(hs x (by omega)).1, rfl, (hs x (by omega)).2, rfl⟩
  | succ k ih =>
    intro i s hk hs x hx
    by_cases hi : i < nnt
    · simp only [init, ite_eq_left hi]
      have hwp : ∀ y < nnt, (upd s.workperm (nnt + i) (P.lab (s.workperm i).toNat)) y =
          s.workperm y := fun y hy => by simp only [upd]; rw [ite_eq_right (by omega)]
      let s1 : St := ⟨upd s.workperm (nnt + i) (P.lab (s.workperm i).toNat), upd s.bucket i 0, s.ws⟩
      show (init P nnt k (i + 1) s1).bucket x = 0 ∧ (init P nnt k (i + 1) s1).workperm x = s.workperm x ∧
        (init P nnt k (i + 1) s1).workperm (nnt + x) = P.lab (s.workperm x).toNat ∧
        (init P nnt k (i + 1) s1).ws = s.ws
      have := ih (i + 1) s1 (by omega)
        (fun y hy => by
          have h1 : y ≠ nnt + i := by omega
          have h0 : nnt ≠ 0 := by omega
          by_cases e : y = i
          · subst e; simp [s1, upd, h0]
          · have h2 := hs y (by omega); simp [s1, upd, e, h1, h2]) x hx
      have e2 : s1.workperm x = s.workperm x := hwp x hx
      rw [e2] at this
      exact this
    · rw [init, ite_eq_right hi]
      exact ⟨(hs x (by omega)).1, rfl, (hs x (by omega)).2, rfl⟩

/-! ## A -/

theorem argmax_eq (B : Array Nat) (bk : Nat → Int) (nnt : Nat) (hB : ∀ x < nnt, bk x = B[x]!) :
    ∀ k i v1 (best : Nat), nnt - i ≤ k →
      argmax bk nnt k i v1 (best : Int) = argmaxLoop B (List.range' i (nnt - i)) v1 best := by
  intro k
  induction k with
  | zero =>
    intro i v1 best hk
    rw [show nnt - i = 0 by omega]
    rfl
  | succ k ih =>
    intro i v1 best hk
    by_cases hi : i < nnt
    · rw [show nnt - i = (nnt - (i + 1)) + 1 by omega, List.range'_succ, argmax, ite_eq_left hi,
        argmaxLoop, hB i hi]
      by_cases hc : B[i]! > best
      · rw [ite_eq_left (by omega), ite_eq_left hc]; exact ih (i + 1) i B[i]! (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right hc]; exact ih (i + 1) v1 best (by omega)
    · rw [show nnt - i = 0 by omega, argmax, ite_eq_right hi]; rfl

end Track3.Targetcell.Pure
