import NautyVerified.Proofs.Refine.CountN

/-!
# The splitter's word window

`wp_windowThen`: for a nonempty splitter set held in the `workset` words `wsw`,
`for (wlo = 0; workset[wlo] == 0; ++wlo) {} for (wn = m; workset[wn-1] == 0; --wn) {}
wn -= wlo;` leaves `wlo` and `wn` holding a window `[lo, lo + w)` of the `M`
words outside which every word is zero, then runs `rest`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open NautyVerified.Proofs.Set (longs)
open Hex.GraphIso.Nauty

variable {xi : ExternalCalls}

/-- `workset[a] == 0`, for `a` holding a word index `j < M`. -/
theorem eval_wsZero {le : temp_env} {m : mem} {bS : block} {wsw : Nat → Lib.Integers.int64}
    {M j : Nat} (hwp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hj : j < M) (hM : M < 2147483648)
    (a : expr) (ha : Exec.evalExpr ge empty_env le m a = some (.Vint (ir j))) (hty : typeof a = tint) :
    Exec.evalExpr ge empty_env le m (wsZero a) =
      some (Val.of_bool (decide (bv64 (wsw j) = bv64 (lr 0)))) := by
  have hl := load_ptr8 hwsA hj
  have hp : Exec.evalExpr ge empty_env le m
      (.Ebinop .Oadd (.Evar dense.id.«naugraph:workset» (tptr tulong)) a (tptr tulong)) =
      some (.Vptr bS (ptrTo 0 8 j)) := by
    rw [Exec.evalExpr, Set.eval_gptr rfl find_naugraphWorkset hwp, ha, hty]
    simp only [typeof, cop]
    rw [add_ptrTo _ _ j (by omega), Set.sizeof_tulong]
    rfl
  have hd : Exec.evalExpr ge empty_env le m
      (.Ederef (.Ebinop .Oadd (.Evar dense.id.«naugraph:workset» (tptr tulong)) a (tptr tulong)) tulong) =
      some (.Vlong (wsw j)) := by
    rw [Exec.evalExpr, hp]
    simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    exact hl
  rw [wsZero, Exec.evalExpr, hd]
  simp only [Exec.evalExpr, typeof, cop, cast_int_long_ir (a := 0) ⟨by decide, by decide⟩, bv64_eq]


/-- `for (wlo = 0; workset[wlo] == 0; ++wlo) {}` stops at the first nonzero word `lo`. -/
theorem wp_scanLo {f : function} {Q : Post} {le : temp_env} {m : mem} {bS : block}
    {wsw : Nat → Lib.Integers.int64} {M lo : Nat}
    (hwp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hM : M < 2147483648) (hlo : lo < M)
    (hstop : bv64 (wsw lo) ≠ bv64 (lr 0)) (hgo : ∀ i < lo, bv64 (wsw i) = bv64 (lr 0))
    (hQ : ∀ le', PTree.get dense.id.wlo le' = some (.Vint (ir lo)) →
      (∀ z, z ≠ dense.id.wlo → PTree.get z le' = PTree.get z le) → Q.normal E0 empty_env le' m) :
    Wp xi ge f scanLo Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, j ≤ lo ∧ v = lo - j ∧
      PTree.get dense.id.wlo le' = some (.Vint (ir j)) ∧
      ∀ z, z ≠ dense.id.wlo → PTree.get z le' = PTree.get z le
  simp only [scanLo, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v', v' < v ∧ I (v' + 1) t e' le' m'
      ∧ True) ?_ ?_ (n := lo)
    ⟨rfl, rfl, rfl, 0, Nat.zero_le _, by simp, by rw [temps_gss]; rfl, fun z hz => temps_gso _ _ hz⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj, rfl, hxj, ho⟩
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [eval_wsZero hwp hwsA (by omega) hM (tv dense.id.wlo) hxj rfl]
    simp only [typeof, cop]
    by_cases hend : j = lo
    · subst hend
      simp only [hstop, decide_false]
      apply wp_break
      exact hQ le' hxj ho
    · simp only [hgo j (by omega), decide_true]
      apply wp_skip
      apply wp_skip
      exact ⟨lo - (j + 1), by omega, ⟨by simp, rfl, rfl, j, hj, by omega, hxj, ho⟩, True.intro⟩
  · rintro v t e' le' m' ⟨v', hv', ⟨rfl, rfl, rfl, j, hj, hv, hxj, ho⟩, -⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hxj, typeof, cop, ir_add]
    refine ⟨lo - (j + 1), by omega, by simp, rfl, rfl, j + 1, by omega, rfl, ?_, ?_⟩
    · rw [temps_gss]; push_cast; rfl
    · intro z hz; rw [temps_gso _ _ hz, ho z hz]

/-- `for (wn = m; workset[wn-1] == 0; --wn) {}` stops just above the last nonzero word. -/
theorem wp_scanHi {f : function} {Q : Post} {le : temp_env} {m : mem} {bS : block}
    {wsw : Nat → Lib.Integers.int64} {M hi : Nat}
    (hwp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hM : M < 2147483648) (_hm : dense.id.wn ≠ dense.id.m)
    (hmv : PTree.get dense.id.m le = some (.Vint (ir M)))
    (hhi : 0 < hi) (hhiM : hi ≤ M)
    (hstop : bv64 (wsw (hi - 1)) ≠ bv64 (lr 0))
    (hgo : ∀ i, hi ≤ i → i < M → bv64 (wsw i) = bv64 (lr 0))
    (hQ : ∀ le', PTree.get dense.id.wn le' = some (.Vint (ir hi)) →
      (∀ z, z ≠ dense.id.wn → PTree.get z le' = PTree.get z le) → Q.normal E0 empty_env le' m) :
    Wp xi ge f scanHi Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, hi ≤ j ∧ j ≤ M ∧ v = j - hi ∧
      PTree.get dense.id.wn le' = some (.Vint (ir j)) ∧
      ∀ z, z ≠ dense.id.wn → PTree.get z le' = PTree.get z le
  simp only [scanHi, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hmv, E0_append]
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v', v' < v ∧ I (v' + 1) t e' le' m'
      ∧ True) ?_ ?_ (n := M - hi)
    ⟨rfl, rfl, rfl, M, hhiM, Nat.le_refl _, rfl, temps_gss _ _ _, fun z hz => temps_gso _ _ hz⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hj2, rfl, hxj, ho⟩
    wp_step; wp_step; wp_step
    apply wp_if_eval
    have hsub : Exec.evalExpr ge empty_env le' m'
        (.Ebinop .Osub (tv dense.id.wn) (ci 1 tint) tint) = some (.Vint (ir ((j - 1 : Nat) : Int))) := by
      simp only [Exec.evalExpr, hxj, typeof, cop, ir_sub]
      congr 3; omega
    rw [eval_wsZero hwp hwsA (by omega) hM _ hsub rfl]
    simp only [typeof, cop]
    by_cases hend : j = hi
    · subst hend
      simp only [hstop, decide_false]
      apply wp_break
      exact hQ le' hxj ho
    · simp only [hgo (j - 1) (by omega) (by omega), decide_true]
      apply wp_skip
      apply wp_skip
      exact ⟨j - hi - 1, by omega, ⟨by simp, rfl, rfl, j, hj1, hj2, by omega, hxj, ho⟩, True.intro⟩
  · rintro v t e' le' m' ⟨v', hv', ⟨rfl, rfl, rfl, j, hj1, hj2, hv, hxj, ho⟩, -⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hxj, typeof, cop, ir_sub]
    refine ⟨j - 1 - hi, by omega, by simp, rfl, rfl, j - 1, by omega, by omega, rfl, ?_, ?_⟩
    · rw [temps_gss]; congr 3; omega
    · intro z hz; rw [temps_gso _ _ hz, ho z hz]

/-- A least witness, for a decidable property with a witness below `N`. -/
theorem exists_least {p : Nat → Prop} [DecidablePred p] :
    ∀ N : Nat, (∃ j, j < N ∧ p j) → ∃ j, p j ∧ ∀ i < j, ¬ p i
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | N + 1, ⟨j, hj, hp⟩ => by
    by_cases h : ∃ j, j < N ∧ p j
    · exact exists_least N h
    · refine ⟨j, hp, fun i hi hpi => h ⟨i, ?_, hpi⟩⟩
      have : j ≤ N := by omega
      by_cases hjN : j < N
      · exact absurd ⟨j, hjN, hp⟩ h
      · omega

/-- The window of a nonempty set of words: its first nonzero word `lo` and the
word `hi` just above its last. -/
theorem window_exists {wsw : Nat → Lib.Integers.int64} {M : Nat}
    (hne : ∃ j < M, bv64 (wsw j) ≠ bv64 (lr 0)) :
    ∃ lo hi, lo < hi ∧ hi ≤ M ∧ bv64 (wsw lo) ≠ bv64 (lr 0) ∧ bv64 (wsw (hi - 1)) ≠ bv64 (lr 0) ∧
      (∀ i < lo, bv64 (wsw i) = bv64 (lr 0)) ∧ (∀ i, hi ≤ i → i < M → bv64 (wsw i) = bv64 (lr 0)) := by
  obtain ⟨j, hj, hnz⟩ := hne
  obtain ⟨lo, ⟨hloM, hlo⟩, hmin⟩ := exists_least (p := fun j => j < M ∧ bv64 (wsw j) ≠ bv64 (lr 0))
    M ⟨j, hj, hj, hnz⟩
  obtain ⟨k, ⟨hkM, hk⟩, kmin⟩ := exists_least
    (p := fun k => k < M ∧ bv64 (wsw (M - 1 - k)) ≠ bv64 (lr 0))
    M ⟨M - 1 - j, by omega, by omega, by rw [show M - 1 - (M - 1 - j) = j by omega]; exact hnz⟩
  have hlo_le : lo ≤ M - 1 - k := Nat.le_of_not_lt fun h => hmin _ h ⟨by omega, hk⟩
  refine ⟨lo, M - k, by omega, by omega, hlo, ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [show M - k - 1 = M - 1 - k by omega]; exact hk
  · have := hmin i hi
    exact Classical.byContradiction fun h => this ⟨by omega, h⟩
  · have := kmin (M - 1 - i) (by omega)
    rw [show M - 1 - (M - 1 - i) = i by omega] at this
    exact Classical.byContradiction fun h => this ⟨by omega, h⟩

/-- The whole window: `lo` and `w = hi - lo` with every word outside `[lo, lo + w)` zero. -/
theorem wp_windowThen {f : function} {Q : Post} {le : temp_env} {m : mem} {bS : block}
    {wsw : Nat → Lib.Integers.int64} {M : Nat} {rest : statement}
    (hwp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr bS Ptrofs.zero))
    (hwsA : ArrayAt m .Mint64 bS 0 (longs wsw) M) (hM : M < 2147483648)
    (hmv : PTree.get dense.id.m le = some (.Vint (ir M)))
    (hne : ∃ j < M, bv64 (wsw j) ≠ bv64 (lr 0))
    (hQ : ∀ lo w, lo + w ≤ M → 0 < w → (∀ j < M, (j < lo ∨ lo + w ≤ j) → bv64 (wsw j) = 0) →
      ∀ le', PTree.get dense.id.wlo le' = some (.Vint (ir lo)) →
        PTree.get dense.id.wn le' = some (.Vint (ir w)) →
        (∀ z, z ≠ dense.id.wlo → z ≠ dense.id.wn → PTree.get z le' = PTree.get z le) →
        Wp xi ge f rest Q empty_env le' m) :
    Wp xi ge f (windowThen rest) Q empty_env le m := by
  obtain ⟨lo, hi, hlh, hhM, hslo, shi, glo, ghi⟩ := window_exists hne
  have nwm : dense.id.wn ≠ dense.id.m := by decide
  have nlw : dense.id.wlo ≠ dense.id.wn := by decide
  have nlm : dense.id.wlo ≠ dense.id.m := by decide
  have z0 : bv64 (lr 0) = 0 := rfl
  simp only [windowThen]
  wp_step
  refine wp_scanLo hwp hwsA hM (by omega) hslo glo ?_
  intro le1 h1 o1
  wp_step
  refine wp_scanHi hwp hwsA hM nwm (by rw [o1 _ nlm.symm]; exact hmv) (by omega) hhM shi ghi ?_
  · intro le2 h2 o2
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, h2, show PTree.get dense.id.wlo le2 = some (.Vint (ir lo)) by
      rw [o2 _ nlw]; exact h1, typeof, cop, ir_sub]
    refine hQ lo (hi - lo) (by omega) (by omega) (fun j hj h => ?_) _ ?_ ?_ ?_
    · rcases h with h | h
      · rw [← z0]; exact glo j h
      · rw [← z0]; exact ghi j (by omega) hj
    · rw [temps_gso _ _ nlw, o2 _ nlw]; exact h1
    · rw [temps_gss]; congr 3; omega
    · intro z hz1 hz2
      rw [temps_gso _ _ hz2, o2 _ hz2, o1 _ hz1]

/-- The splitter's set after its first `k` members. -/
def wsPre {n : Nat} (lab : Array Nat) (split1 k : Nat) : VSet n :=
  (List.range k).foldl (fun w o => w.insert lab[split1 + o]!) .empty

theorem wsPre_succ {n : Nat} (lab : Array Nat) (split1 k : Nat) :
    (wsPre lab split1 (k + 1) : VSet n) = (wsPre lab split1 k : VSet n).insert lab[split1 + k]! := by
  simp [wsPre, List.range_succ]

/-- The splitter cell's first vertex is in its set, so some word of the set is nonzero. -/
theorem wsPre_mem {n : Nat} (lab : Array Nat) (split1 : Nat) (hl : lab[split1]! < n) :
    ∀ k, 0 < k → (wsPre lab split1 k : VSet n).mem lab[split1]! = true
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by rw [wsPre_succ, Nat.add_zero]; exact VSet.mem_insert_self _ hl
  | k + 2, _ => by
    rw [wsPre_succ]; exact VSet.mem_insert_mono _ _ (wsPre_mem lab split1 hl (k + 1) (by omega))

theorem worksetOf_words_ne {n M : Nat} {lab : Array Nat} {split1 split2 : Nat}
    {w : Nat → Lib.Integers.int64} (h12 : split1 ≤ split2) (hl : lab[split1]! < n)
    (hr : SetRep (fun x => bv64 (w x)) M (worksetOf n lab split1 split2)) :
    ∃ j < M, bv64 (w j) ≠ bv64 (lr 0) := by
  have hmem : (worksetOf n lab split1 split2).mem lab[split1]! = true := by
    have : (wsPre lab split1 (split2 + 1 - split1) : VSet n) = worksetOf n lab split1 split2 := rfl
    rw [← this]; exact wsPre_mem lab split1 hl _ (by omega)
  have hv : lab[split1]! < 64 * M := by have := hr.1; omega
  have hw := hr.2 _ hv
  rw [hmem] at hw
  refine ⟨lab[split1]! / 64, by omega, fun h => ?_⟩
  simp only [SetwordsMem] at hw
  rw [h] at hw
  exact absurd hw (by simp [show bv64 (lr 0) = 0 from rfl])

end NautyVerified.Proofs.Refine
