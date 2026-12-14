import SgHitsN

/-!
# The hit cells are distinct cell starts

What `.Lbm` needs of `hcl[0..hc-1]` at `.Lsort`: each value in `[0, n)` and no two equal.
Both are model facts of one hit pass. A value `c` is written only at `hcl[hc++]` after the
check `vm1[c] ≠ mv1`, which is followed by `vm1[c] = mv1`, and `mv1` is fixed during the
pass (`HitInv`). The values are `cst` entries of graph neighbours other than `n`, and `Wf`
keeps `cst` in `[0, n]`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

/-- During a hit pass: the `hc` hit cells so far are in `[0, n)`, marked, and distinct. -/
structure HitInv (P : Par) (S : St) (hc : Nat) : Prop where
  rng : ∀ k < hc, 0 ≤ S.hcl k ∧ S.hcl k < P.n
  mark : ∀ k < hc, S.vm1 (S.hcl k).toNat = S.mv1
  dist : ∀ a b, a < b → b < hc → S.hcl a ≠ S.hcl b

theorem HitInv.zero (P : Par) (S : St) : HitInv P S 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem HitInv.frame {P : Par} {S S' : St} {hc : Nat} (h : HitInv P S hc) (e1 : S'.hcl = S.hcl)
    (e2 : S'.vm1 = S.vm1) (e3 : S'.mv1 = S.mv1) : HitInv P S' hc :=
  ⟨by rw [e1]; exact h.rng, by rw [e1, e2, e3]; exact h.mark, by rw [e1]; exact h.dist⟩

theorem HitInv.push {P : Par} {S S' : St} {hc : Nat} {c : Int} (h : HitInv P S hc) (hc0 : 0 ≤ c)
    (hcn : c < P.n) (hm : S.vm1 c.toNat ≠ S.mv1) (e1 : S'.hcl = upd S.hcl hc c)
    (e2 : S'.vm1 = upd S.vm1 c.toNat S.mv1) (e3 : S'.mv1 = S.mv1) : HitInv P S' (hc + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [e1]; simp only [upd]
    split
    · exact ⟨hc0, hcn⟩
    · exact h.rng k (by omega)
  · intro k hk
    rw [e1, e2, e3]; simp only [upd]
    by_cases hkc : k = hc
    · simp [hkc]
    · simp only [hkc, if_false]
      split
      · rfl
      · exact h.mark k (by omega)
  · intro a b hab hb
    rw [e1]; simp only [upd]
    rw [if_neg (by omega : a ≠ hc)]
    by_cases hbc : b = hc
    · rw [if_pos hbc]
      intro hac
      have := h.mark a (by omega)
      rw [hac] at this
      exact hm this
    · rw [if_neg hbc]; exact h.dist a b hab (by omega)

/-- The trivial pass keeps `HitInv`. -/
theorem trivHits_inv (P : Par) : ∀ k p (S : St) hc S2 hc2, trivHits P k p (S, hc) = some (S2, hc2) →
    (∀ i < k, 0 ≤ S.cst (P.e (p + i)).toNat ∧ S.cst (P.e (p + i)).toNat ≤ P.n) → HitInv P S hc →
    HitInv P S2 hc2
  | 0, p, S, hc, S2, hc2, ht, _, hI => by
    simp only [trivHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact hI
  | k + 1, p, S, hc, S2, hc2, ht, hcs, hI => by
    have hcs' : ∀ i < k, 0 ≤ S.cst (P.e (p + 1 + i)).toNat ∧ S.cst (P.e (p + 1 + i)).toNat ≤ P.n :=
      fun i hi => by rw [show p + 1 + i = p + (i + 1) by omega]; exact hcs (i + 1) (by omega)
    have h0 := hcs 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [trivHits] at ht
    split at ht
    · rename_i hcond
      split at ht
      · refine trivHits_inv P k _ _ _ _ _ ht hcs' ?_
        exact HitInv.push hI h0.1 (by have := hcond.1; omega) hcond.2 rfl rfl rfl
      · cases ht
    · exact trivHits_inv P k _ _ _ _ _ ht hcs' (hI.frame rfl rfl rfl)

/-- The pass over one row keeps `HitInv`, `lab`, `ptn` and `cst`. -/
theorem rowHits_inv (P : Par) : ∀ k p (S : St) hc S2 hc2, rowHits P k p (S, hc) = some (S2, hc2) →
    (∀ i < k, 0 ≤ S.cst (P.e (p + i)).toNat ∧ S.cst (P.e (p + i)).toNat ≤ P.n) → HitInv P S hc →
    HitInv P S2 hc2 ∧ S2.lab = S.lab ∧ S2.ptn = S.ptn ∧ S2.cst = S.cst ∧ S2.mv1 = S.mv1
  | 0, p, S, hc, S2, hc2, ht, _, hI => by
    simp only [rowHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact ⟨hI, rfl, rfl, rfl, rfl⟩
  | k + 1, p, S, hc, S2, hc2, ht, hcs, hI => by
    have hcs' : ∀ i < k, 0 ≤ S.cst (P.e (p + 1 + i)).toNat ∧ S.cst (P.e (p + 1 + i)).toNat ≤ P.n :=
      fun i hi => by rw [show p + 1 + i = p + (i + 1) by omega]; exact hcs (i + 1) (by omega)
    have h0 := hcs 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [rowHits] at ht
    split at ht
    · exact rowHits_inv P k _ _ _ _ _ ht hcs' hI
    · rename_i hne
      split at ht
      · rename_i hm
        split at ht
        · obtain ⟨g1, g2, g3, g4, g5⟩ := rowHits_inv P k _ _ _ _ _ ht hcs'
            (HitInv.push hI h0.1 (by omega) hm rfl rfl rfl)
          exact ⟨g1, g2, g3, g4, g5⟩
        · cases ht
      · obtain ⟨g1, g2, g3, g4, g5⟩ := rowHits_inv P k _ _ _ _ _ ht hcs' (hI.frame rfl rfl rfl)
        exact ⟨g1, g2, g3, g4, g5⟩

/-- The nontrivial pass keeps `HitInv`. -/
theorem cellHits_inv (P : Par) (hrows : ∀ x < P.n, ∀ p < (P.d x).toNat,
      0 ≤ P.e (P.v x + p) ∧ P.e (P.v x + p) < P.n) :
    ∀ f i (S : St) hc S2 hc2, cellHits P f i (S, hc) = some (S2, hc2) → i + f ≤ P.n →
    (∀ i < P.n, 0 ≤ S.lab i ∧ S.lab i < P.n) → (∀ j < P.n, 0 ≤ S.cst j ∧ S.cst j ≤ P.n) →
    HitInv P S hc → HitInv P S2 hc2
  | 0, i, S, hc, S2, hc2, ht, _, _, _, hI => by
    simp only [cellHits, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht; exact hI
  | f + 1, i, S, hc, S2, hc2, ht, hif, hl, hcs, hI => by
    simp only [cellHits] at ht
    split at ht
    · cases ht
    · rename_i st hr
      obtain ⟨S1, hc1⟩ := st
      obtain ⟨l0, l1⟩ := hl i (by omega)
      have hx : (S.lab i).toNat < P.n := by omega
      obtain ⟨g1, e1, -, e3, -⟩ := rowHits_inv P _ _ _ _ _ _ hr (fun p hp => by
        obtain ⟨a0, a1⟩ := hrows _ hx p hp
        exact hcs _ (by omega)) hI
      split at ht
      · exact cellHits_inv P hrows f _ _ _ _ _ ht (by omega) (by rw [e1]; exact hl) (by rw [e3]; exact hcs) g1
      · simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact g1

/-- At `.Lsort`: `hits_bounds`, and the hit cells are distinct values in `[0, n)`. -/
theorem hits_facts (P : Par) (s s2 : St) (hc : Nat) (hW : Wf P s) (hC : Cond P s) (hP : P.n ≤ P.vm1sz)
    (hn : P.n < 2 ^ 31) (hh : hitsOf P (pre P s).1 (pre P s).2.1 (pre P s).2.2 = some (s2, hc)) :
    hc ≤ P.n ∧ (∀ i < P.n, I32 (s2.hcl i)) ∧ (∀ k < hc, 0 ≤ s2.hcl k ∧ s2.hcl k < P.n) ∧
      (∀ a b, a < b → b < hc → s2.hcl a ≠ s2.hcl b) := by
  obtain ⟨b1, b2⟩ := hits_bounds P s s2 hc hW hC hP hn hh
  obtain ⟨hlab, hcst, -, -, -, -⟩ := pre_facts P s hW.rng hW.mv1
  have hisp : (pre P s).1 < P.n := by
    have hq : pre P s = ((pick P s).1, (pre P s).2) := by
      unfold pre; generalize pick P s = q; obtain ⟨_, _, _⟩ := q; rfl
    rw [hq]
    exact (pick_facts P s hW hC.1 (c := (pick P s).1) (triv := (pick P s).2.1) (s1 := (pick P s).2.2) rfl).1
  generalize (pre P s).1 = isp at hh hisp
  generalize (pre P s).2.1 = triv at hh
  generalize (pre P s).2.2 = s1 at hh hlab hcst
  have hI : HitInv P s2 hc := by
    cases triv
    · simp only [hitsOf, Bool.false_eq_true, ↓reduceIte] at hh
      exact cellHits_inv P (fun x hx => (hW.rows x hx).2) _ _ _ _ _ _ hh (by omega)
        (by rw [hlab]; exact hW.lab) (by rw [hcst]; exact hW.cst) (HitInv.zero _ _)
    · simp only [hitsOf, ↓reduceIte] at hh
      obtain ⟨l0, l1⟩ := hW.lab isp hisp
      rw [← hlab] at l0 l1
      have hx : (s1.lab isp).toNat < P.n := by omega
      exact trivHits_inv P _ _ _ _ _ _ hh (fun p hp => by
        obtain ⟨a0, a1⟩ := (hW.rows _ hx).2 p hp
        rw [hcst]; exact hW.cst _ (by omega)) (HitInv.zero _ _)
  exact ⟨b1, b2, hI.rng, hI.dist⟩

end NautyVerified.Hybrid.SgAsm
