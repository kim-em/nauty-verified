import NautyVerified.Proofs.Sparse.RefineSg.C.Base

/-!
# `RESETMARKS`: the clearing loops and the stamp

`wp_clearLoop`: `for (ij = 0; ij < sz; ++ij) vm[ij] = 0;` for a `short *` temporary `vm`
and a `size_t` temporary `sz`, transporting any memory predicate that holds the array and
survives a store of `0` into it. `clear1Loop`/`clear2Loop` are instances.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' base I32)

variable {xi : ExternalCalls} {ge : genv}

/-- `for (; ij < sz; ++ij) vm[ij] = 0;`. -/
abbrev clearLoopG (vm sz : ident) : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (.Etempvar sparse.id.«ij» tulong) (.Etempvar sz tulong) tint) .Sskip .Sbreak))
      (sk (.Sassign (sx vm (.Etempvar sparse.id.«ij» tulong)) (ci 0 tint))))
    (sk (.Sset sparse.id.«ij» (.Ebinop .Oadd (.Etempvar sparse.id.«ij» tulong) (ci 1 tint) tulong)))

theorem clear1Loop_eq : clear1Loop = clearLoopG sparse.id.«vm1» sparse.id.«vm1sz» := rfl
theorem clear2Loop_eq : clear2Loop = clearLoopG sparse.id.«vm2» sparse.id.«vm2sz» := rfl

theorem cast_zero_short (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint (ir 0)) tint tshort m = some (.Vint (ir 0)) := rfl

theorem wp_clearLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {vm sz : ident}
    {b : block} {ofs : ptrofs} {N : Nat} {vals : Nat → Int} (R : mem → (Nat → Int) → Prop)
    (hR : R m vals)
    (hA : ∀ m' vs, R m' vs → ArrayAt m' .Mint16signed b (base ofs) (I32 vs) N)
    (hst : ∀ m' m'' vs k, R m' vs → k < N →
      Mem.store .Mint16signed m' b (elemOfs .Mint16signed (base ofs) k) (.Vint (ir 0)) = some m'' →
      R m'' (Sparse.RefineSg.upd vs k 0))
    (hN : N < 2 ^ 62)
    (hp : PTree.get vm le = some (.Vptr b ofs)) (hsz : PTree.get sz le = some (.Vlong (lr N)))
    (hvm : vm ≠ sparse.id.«ij») (hszi : sz ≠ sparse.id.«ij»)
    (hij : PTree.get sparse.id.«ij» le = some (.Vlong (lr 0)))
    (hQ : ∀ le' m', Frame [sparse.id.«ij»] le le' → R m' (fun i => if i < N then 0 else vals i) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (clearLoopG vm sz) Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, k ≤ N ∧ v = N - k ∧ PTree.get sparse.id.«ij» le' = some (.Vlong (lr k)) ∧
      R m' (fun i => if i < k then 0 else vals i) ∧ Frame [sparse.id.«ij»] le le'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, k < N ∧ v = N - k ∧ PTree.get sparse.id.«ij» le' = some (.Vlong (lr k)) ∧
      R m' (fun i => if i < k + 1 then 0 else vals i) ∧ Frame [sparse.id.«ij»] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := N - 0)
    ⟨rfl, rfl, 0, Nat.zero_le _, rfl, hij, by simpa using hR, Frame.refl _ _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, hk, rfl, hk', hR', hfr⟩
    have hp' : PTree.get vm le' = some (.Vptr b ofs) := (hfr vm (by simpa using hvm)).trans hp
    have hsz' : PTree.get sz le' = some (.Vlong (lr N)) := (hfr sz (by simpa using hszi)).trans hsz
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hk', hsz']
    simp only [typeof, cop, Alloc.ltu_lr (a := k) (b := N) (by omega) (by omega)]
    by_cases hkc : k < N
    · rw [ite_eq_left (by simpa using hkc)]
      apply wp_skip
      wp_step; wp_step
      refine wp_idx_storeM_l (chunk := .Mint16signed) (bo := b) (ofs := ofs) (hA _ _ hR') (by omega)
        (by simp only [Exec.evalExpr, hp']) rfl rfl rfl (.Etempvar sparse.id.«ij» tulong) k hkc
        (by simp only [Exec.evalExpr, hk']) rfl _ tint rfl _ (.Vint (ir 0)) rfl
        (cast_zero_short m') rfl ?_
      intro m'' hst' _
      refine ⟨by simp, rfl, k, hkc, rfl, hk', ?_, hfr⟩
      have := hst _ _ _ k hR' hkc hst'
      have e : Sparse.RefineSg.upd (fun i => if i < k then (0 : Int) else vals i) k 0 =
          fun i => if i < k + 1 then 0 else vals i := by
        funext i
        simp only [Sparse.RefineSg.upd]
        by_cases hik : i = k
        · subst hik; simp
        · simp only [hik, if_false]
          by_cases hi : i < k
          · rw [if_pos hi, if_pos (show i < k + 1 by omega)]
          · rw [if_neg hi, if_neg (show ¬ i < k + 1 by omega)]
      rw [e] at this
      exact this
    · rw [ite_eq_right (by simpa using hkc)]
      apply wp_break
      have : k = N := by omega
      subst this
      exact hQ le' m' hfr hR'
  · rintro v t e' le' m' ⟨rfl, rfl, k, hk, rfl, hk', hR', hfr⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hk']
    simp only [typeof, cop, Alloc.add_lr_one]
    exact ⟨N - (k + 1), by omega, by simp, rfl, k + 1, hk, rfl, temps_gss _ _ _, hR',
      Frame.set' hfr (by simp) _⟩

end NautyVerified.Proofs.RefineSg
