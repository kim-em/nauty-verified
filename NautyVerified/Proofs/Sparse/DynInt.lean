import NautyVerified.Proofs.Sparse.Arr
import NautyVerified.Proofs.Alloc.Dyn3
import NautyVerified.Proofs.Alloc.DynG
import NautyVerified.Program.Sparse

/-!
# `DYNALLOC1` of an `int` array, keeping `IntsOk`

`wp_dynInt`: `DYNALLOC1(int, …, n, …)` either does nothing or moves the array
to a zero-filled block new to memory, so an array of `int`s up to its capacity
stays one. (`Bestcell.wp_dynZ` proves the same; this copy sits below
`testcanlab_sg` and `updatecan_sg`, which `Bestcell` imports.)
-/

namespace NautyVerified.Proofs.Sparse

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Program
open NautyVerified.Proofs.Alloc (DynAt Keep dynalloc1)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls}

/-- `DYNALLOC1` of an `int` array to `k` held in an `int` temporary, as in
`Alloc.wp_dynalloc1`, also keeping `IntsOk` on the pair's array. -/
theorem wp_dynInt {f : function} {Q : Logic.Post} {le : temp_env} {m : mem}
    {gs gp x t1 t2 msg : ident} {msgLen : Int} {bs bp b : block} {cap k : Nat}
    (hgs : Genv.find_symbol sge.genv_genv gs = some bs)
    (hgp : Genv.find_symbol sge.genv_genv gp = some bp)
    (hD : DynAt m bp bs 4 cap b) (hI : IntsOk m cap b) (hx : PTree.get x le = some (.Vint (ir k)))
    (hk : k < 2147483648) (hck : 4 * k < 2 ^ 62)
    (hQ : ∀ le' m' cap' b', DynAt m' bp bs 4 cap' b' → k ≤ cap' →
      Unch m m' (fun z => z = bs ∨ z = bp ∨ (0 < cap ∧ z = b) ∨ (¬ Mem.valid_block m b' ∧ z = b')) →
      ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') → IntsOk m' cap' b' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ y, y ≠ t1 → y ≠ t2 → PTree.get y le' = PTree.get y le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f (dynalloc1 gs gp tint (.Etempvar x tint) t1 t2 msg msgLen) Q empty_env le m := by
  by_cases hc : k ≤ cap
  · have hnil1 := NautyVerified.Proofs.Alloc.noShadow_empty _ _ hgs
    have hcap := hD.capLt
    wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hx]
    simp only [Exec.lvalOfVar, hnil1, hgs, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode, typeof, cop, Mem.loadv,
      show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hD.capLd,
      cast_int_long_ir (a := k) ⟨by omega, by omega⟩]
    rw [Alloc.ltu_lr (a := cap) (b := k) (by omega) (by omega)]
    rw [ite_eq_right (by simpa using hc)]
    apply wp_skip
    exact hQ le m cap b hD hc (Unch.refl _ _) (.inl ⟨rfl, rfl⟩) hI (fun _ h => h) (fun _ _ _ => rfl)
  · refine Alloc.wp_dynalloc1Z hgs hgp rfl hD (fun _ _ => hx) rfl hk hck ?_
    intro le' m' cap' b' hD' hk' hu hor hg ho
    rcases hor with ⟨rfl, rfl⟩ | hz
    · omega
    · exact hQ le' m' cap' b' hD' hk' hu (.inr hz.1)
        (IntsOk.zeros hz.2 (hD'.mal (by omega))) hg ho

end NautyVerified.Proofs.Sparse
