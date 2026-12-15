import NautyVerified.Proofs.PermsetCore.C.Bits

/-!
# The loops of `permset_core`, in Clight

`wp_bits`: `while (setw)` over word `W` of `set1` follows the model's `bits`. `wp_words`: the
loop over the words follows `words`. The state of `set2` is its words `ws` (an `ArrayAt` of
`long`s), the model's contents `fun j => bv64 (ws j)`; every store is a plain store into
`set2`'s region (`AgreesB`).
-/

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Set (sk pv longs addW)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec Keep)
open NautyVerified.Proofs.RefineCells (RO base)
open NautyVerified.PermsetCore (Par Dom)

local notation "mbits" => NautyVerified.PermsetCore.bits
local notation "mwords" => NautyVerified.PermsetCore.words

variable {xi : ExternalCalls}

/-- `set2`'s region. -/
abbrev loc2 (b2 : block) (o2 : ptrofs) (M : Nat) : Hybrid.Footprint.Loc := ⟨b2, o2, 8 * M, true, true⟩

theorem bitmask_eq (B : Nat) :
    IsautomCore.bitmask B = BitVec.ofInt 64 9223372036854775807 >>> B := by
  simp only [IsautomCore.bitmask]; congr 1

/-- A bit of `x` at a position below `n`, for `x` within word `W < m` of `set1`. -/
theorem pos_lt {P : Par} (hd : Dom P) {W B : Nat} (hW : W < P.m) (hB : B < 64)
    (hb : (P.set1 W).getMsbD B = true) : 64 * W + B < P.n := by
  rcases Nat.lt_or_ge (64 * W + B) P.n with h | h
  · exact h
  · exfalso
    have := hd.tail (64 * W + B - P.n) (by omega)
    rw [show P.n + (64 * W + B - P.n) = 64 * W + B by omega, show (64 * W + B) / 64 = W by omega,
      show (64 * W + B) % 64 = B by omega, hb] at this
    exact absurd this (by decide)

/-- The loop over the members of word `W`. -/
theorem wp_bits {Q : Post} {le : temp_env} {m : mem} {P : Par} {b1 : block}
    {o1 : ptrofs} {b2 : block} {o2 : ptrofs} {bp : block} {op : ptrofs}
    (h : Frame m le P b1 o1 b2 o2 bp op) {W : Nat} (hW : W < P.m)
    (hw : PTree.get id.w le = some (.Vint (ir W))) {sF : Nat → BitVec 64}
    (hQ : ∀ le' m' (ws' : Nat → Lib.Integers.int64), Keep psTemps le le' →
      PTree.get id.w le' = some (.Vint (ir W)) →
      ArrayAt m' .Mint64 b2 (base o2) (longs ws') P.m → Unch m m' (· = b2) →
      Hybrid.Footprint.AgreesB m [loc2 b2 o2 P.m] m' → (fun j => bv64 (ws' j)) = sF →
      Q.normal E0 empty_env le' m')
    {k : Nat} {S : Lib.Integers.int64} {ws : Nat → Lib.Integers.int64}
    (hS : PTree.get id.setw le = some (.Vlong S))
    (hsub : ∀ i < 64, (bv64 S).getMsbD i = true → (P.set1 W).getMsbD i = true)
    (hA : ArrayAt m .Mint64 b2 (base o2) (longs ws) P.m)
    (hrun : mbits P W k (bv64 S) (fun j => bv64 (ws j)) = some sF) :
    Wp xi ge Source.dense.fn.permset_core NautyVerified.Proofs.PermsetCore.bits Q empty_env le m := by
  let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (S : Lib.Integers.int64) (ws : Nat → Lib.Integers.int64),
      PTree.get id.setw le' = some (.Vlong S) ∧ PTree.get id.w le' = some (.Vint (ir W)) ∧
      Keep psTemps le le' ∧
      (∀ i < 64, (bv64 S).getMsbD i = true → (P.set1 W).getMsbD i = true) ∧
      ArrayAt m' .Mint64 b2 (base o2) (longs ws) P.m ∧ Unch m m' (· = b2) ∧
      Hybrid.Footprint.AgreesB m [loc2 b2 o2 P.m] m' ∧
      mbits P W k (bv64 S) (fun j => bv64 (ws j)) = some sF
  refine wp_loop (I := I) (J := fun k t e' le' m' => ∃ k', k' < k ∧ I k' t e' le' m') ?_ ?_
    (n := k) ⟨rfl, rfl, S, ws, hS, hw, Keep.refl _ _, hsub, hA, Unch.refl _ _,
      Hybrid.Footprint.AgreesB.refl _ _, hrun⟩
  · rintro k t e' le' m' ⟨rfl, rfl, S, ws, hS, hw, hk, hsub, hA, hu, hag, hrun⟩
    have hf := (h.temps hk).unch hu
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hS, typeof, cop, bv64_eq, bv64_zero]
    by_cases hS0 : bv64 S = 0
    · simp only [hS0, decide_true, Bool.not_true, ite_false]
      apply wp_break
      have e : (fun j => bv64 (ws j)) = sF := by
        cases k <;> simpa [NautyVerified.PermsetCore.bits, hS0] using hrun
      exact hQ le' m' ws hk hw hA hu hag e
    · simp only [hS0, decide_false, Bool.not_false, ite_true]
      apply wp_skip
      obtain ⟨hB, hbit, -⟩ := clzOf_spec hS0
      have hS0' : ¬ bv64 S = 0#64 := hS0
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero => simp only [NautyVerified.PermsetCore.bits, if_neg hS0'] at hrun; cases hrun
        | succ k' => exact ⟨k', rfl⟩
      have hq := pos_lt h.dom hW hB (hsub _ hB hbit)
      apply wp_clz hS
      intro le1 hb1 ho1
      have hk1 : Keep [id.x, id.b] le' le1 := fun y hy => ho1 y
        (fun e => hy (by rw [e]; decide)) (fun e => hy (by rw [e]; decide))
      refine wp_rest (hf.temps (hk1.mono (by decide))) hA (by rw [hk1 _ (by decide)]; exact hS)
        (by rw [hk1 _ (by decide)]; exact hw) hb1 hB hq ?_
      intro S' hS' le2 m2 hS2 hk2 hA2 hu2 hag2
      refine ⟨k', by omega, rfl, rfl, S', _, hS2,
        by rw [hk2 _ (by decide), hk1 _ (by decide)]; exact hw,
        hk.trans ((hk1.mono (by decide)).trans (hk2.mono (by decide))), ?_, hA2, hu.trans hu2,
        hag.trans hag2, ?_⟩
      · intro i hi hs
        rw [hS', bitmask_eq, Nextelement.bitmask_getMsbD _ _ _ hB hi] at hs
        simp only [Bool.and_eq_true] at hs
        exact hsub i hi hs.1
      · rw [hS', addW_addElt]
        simp only [NautyVerified.PermsetCore.bits, if_neg hS0'] at hrun
        exact hrun
  · rintro k t e' le' m' hJ
    apply wp_skip
    simpa using hJ

end NautyVerified.Proofs.PermsetCore

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Set (sk pv longs addW)
open NautyVerified.Proofs.Isautom (Keep)
open NautyVerified.Proofs.RefineCells (RO base)
open NautyVerified.PermsetCore (Par Dom)

local notation "mbits" => NautyVerified.PermsetCore.bits
local notation "mwords" => NautyVerified.PermsetCore.words

variable {xi : ExternalCalls}

/-- `for (w = 0; w < m; ++w) { setw = set1[w]; while (setw) ... }` follows `words`. -/
theorem wp_words {Q : Post} {le : temp_env} {m : mem} {P : Par} {b1 : block}
    {o1 : ptrofs} {b2 : block} {o2 : ptrofs} {bp : block} {op : ptrofs}
    (h : Frame m le P b1 o1 b2 o2 bp op) {ws : Nat → Lib.Integers.int64}
    (hA : ArrayAt m .Mint64 b2 (base o2) (longs ws) P.m) {sF : Nat → BitVec 64}
    (hrun : mwords P P.m 0 (fun j => bv64 (ws j)) = some sF)
    (hQ : ∀ le' m' (ws' : Nat → Lib.Integers.int64), Keep psTemps le le' →
      ArrayAt m' .Mint64 b2 (base o2) (longs ws') P.m → Unch m m' (· = b2) →
      Hybrid.Footprint.AgreesB m [loc2 b2 o2 P.m] m' → (fun j => bv64 (ws' j)) = sF →
      Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.permset_core (NautyVerified.Logic.forLoop id.w id.m word) Q
      empty_env le m := by
  have hM := h.dom.m_lt
  let St := fun (k : Nat) (le' : temp_env) (m' : mem) => ∃ ws' : Nat → Lib.Integers.int64,
    Keep psTemps le le' ∧ ArrayAt m' .Mint64 b2 (base o2) (longs ws') P.m ∧ Unch m m' (· = b2) ∧
      Hybrid.Footprint.AgreesB m [loc2 b2 o2 P.m] m' ∧
      mwords P (P.m - k) k (fun j => bv64 (ws' j)) = some sF
  refine wp_forLoop id.w id.m _ P.m (by omega)
    (fun k le' m' => k ≤ P.m ∧ PTree.get id.w le' = some (.Vint (ir k)) ∧ St k le' m')
    (fun k le' m' => k < P.m ∧ PTree.get id.w le' = some (.Vint (ir k)) ∧ St (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hw, ws', hkp, -⟩
    exact ⟨hk, hw, by rw [hkp _ (by decide)]; exact h.hm⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, ws, Keep.set (by decide) (Keep.refl _ _), hA,
      Unch.refl _ _, Hybrid.Footprint.AgreesB.refl _ _, by simpa using hrun⟩
  · rintro k le' m' hk ⟨-, hw, ws', hkp, hA', hu, hag, hrun'⟩
    have hf := (h.temps hkp).unch hu
    obtain ⟨s', hb, hw'⟩ : ∃ s', mbits P k 64 (P.set1 k) (fun j => bv64 (ws' j)) = some s' ∧
        mwords P (P.m - (k + 1)) (k + 1) s' = some sF := by
      rw [show P.m - k = (P.m - (k + 1)) + 1 by omega] at hrun'
      simp only [NautyVerified.PermsetCore.words] at hrun'
      split at hrun'
      · rename_i s' e; exact ⟨s', e, hrun'⟩
      · cases hrun'
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_set1At hf _ k hk (by simp only [Exec.evalExpr, hw]) rfl]
    have hk1 : Keep psTemps le' (PTree.set id.setw (.Vlong (RefineCells.w2l (P.set1 k))) le') :=
      Keep.set (by decide) (Keep.refl _ _)
    refine wp_bits (hf.temps hk1) hk (by rw [temps_gso _ _ (by decide)]; exact hw) ?_
      (temps_gss _ _ _) (fun i _ hi => by rwa [RefineCells.bv64_w2l] at hi) hA'
      (by rw [RefineCells.bv64_w2l]; exact hb)
    intro le2 m2 ws2 hk2 hw2 hA2 hu2 hag2 he
    exact ⟨rfl, hk, hw2, ws2, hkp.trans (hk1.trans hk2), hA2, hu.trans hu2, hag.trans hag2,
      by rw [he]; exact hw'⟩
  · rintro k le' m' ⟨hk, hw, ws', hkp, rest⟩
    exact ⟨hw, by omega, temps_gss _ _ _, ws', Keep.set (by decide) hkp, rest⟩
  · rintro le' m' ⟨-, -, ws', hkp, hA', hu, hag, hrun'⟩
    refine hQ le' m' ws' hkp hA' hu hag ?_
    simpa [NautyVerified.PermsetCore.words] using hrun'

end NautyVerified.Proofs.PermsetCore
