import NautyVerified.Proofs.Alloc.DynG
import NautyVerified.Proofs.Alloc.Words

/-!
# `DYNALLOC1` keeping a property of the pair's array

`wp_dynalloc1P`: `DYNALLOC1(…, n, …)` either does nothing or moves the array to a
zero-filled block new to memory, so any property `P` of the pair's array that zero-filled
blocks have survives it (`IntsOk`, `LongsOk`).
-/

namespace NautyVerified.Proofs.Alloc

variable {ge : CompCert4Lean.Cfrontend.Clight.genv} [E : NautyVerified.Program.NautyEnv ge]
set_option linter.unusedSectionVars false

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

variable {xi : ExternalCalls}

/-- `wp_dynalloc1Z`, also keeping a property `P` of the pair's array that zero-filled blocks
have. -/
theorem wp_dynalloc1P {e : env} {f : function} {Q : Post} {le : temp_env} {m : mem}
    {gs gp t1 t2 msg : Common.AST.ident} {elt : Cfrontend.Ctypes.type} {msgLen : Int}
    {bs bp b : block} {c cap n : Nat} (P : mem → Nat → block → Prop)
    (hgs : Genv.find_symbol ge.genv_genv gs = some bs)
    (hgp : Genv.find_symbol ge.genv_genv gp = some bp)
    (hc : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv elt) = c)
    (hD : DynAt m bp bs c cap b) (hP : P m cap b)
    (hPz : ∀ m' cap' b', Zeros m' b' (c * cap') → Malloced m' b' (c * cap') → P m' cap' b')
    {szE : expr} (hx : ∀ m', Unch m m' (fun z => z = bs ∨ (0 < cap ∧ z = b)) →
      Exec.evalExpr ge e le m' szE = some (.Vint (ir n)))
    (hty : typeof szE = tint) (hn : n < 2147483648) (hcn : c * n < 2 ^ 62)
    (hQ : ∀ le' m' cap' b', DynAt m' bp bs c cap' b' → n ≤ cap' →
      Unch m m' (fun z => z = bs ∨ z = bp ∨ (0 < cap ∧ z = b) ∨ (¬ Mem.valid_block m b' ∧ z = b')) →
      ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') → P m' cap' b' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ k, k ≠ t1 → k ≠ t2 → PTree.get k le' = PTree.get k le) →
      Q.normal E0 e le' m')
    (hnil : NoShadow e := by exact NautyVerified.Proofs.Alloc.noShadow_empty) :
    Wp xi ge f (dynalloc1 gs gp elt szE t1 t2 msg msgLen) Q e le m := by
  by_cases hnc : n ≤ cap
  · have hnil1 := hnil _ _ hgs
    have hcap := hD.capLt
    wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hx m (Unch.refl _ _), hty]
    simp only [Exec.lvalOfVar, hnil1, hgs, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode, typeof, cop, Mem.loadv,
      show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hD.capLd,
      cast_int_long_ir (a := n) ⟨by omega, by omega⟩]
    rw [ltu_lr (a := cap) (b := n) (by omega) (by omega)]
    rw [ite_eq_right (by simpa using hnc)]
    apply wp_skip
    exact hQ le m cap b hD hnc (Unch.refl _ _) (.inl ⟨rfl, rfl⟩) hP (fun _ h => h) (fun _ _ _ => rfl)
  · refine wp_dynalloc1Z hgs hgp hc hD hx hty hn hcn ?_ hnil
    intro le' m' cap' b' hD' hk' hu hor hg ho
    rcases hor with ⟨rfl, rfl⟩ | hz
    · omega
    · exact hQ le' m' cap' b' hD' hk' hu (.inr hz.1) (hPz _ _ _ hz.2 (hD'.mal (by omega))) hg ho

/-- `wp_dynalloc1P` for `IntsOk`. -/
theorem wp_dynalloc1I {e : env} {f : function} {Q : Post} {le : temp_env} {m : mem}
    {gs gp t1 t2 msg : Common.AST.ident} {elt : Cfrontend.Ctypes.type} {msgLen : Int}
    {bs bp b : block} {cap n : Nat}
    (hgs : Genv.find_symbol ge.genv_genv gs = some bs)
    (hgp : Genv.find_symbol ge.genv_genv gp = some bp)
    (hc : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv elt) = 4)
    (hD : DynAt m bp bs 4 cap b) (hI : IntsOk m cap b)
    {szE : expr} (hx : ∀ m', Unch m m' (fun z => z = bs ∨ (0 < cap ∧ z = b)) →
      Exec.evalExpr ge e le m' szE = some (.Vint (ir n)))
    (hty : typeof szE = tint) (hn : n < 2147483648) (hcn : 4 * n < 2 ^ 62)
    (hQ : ∀ le' m' cap' b', DynAt m' bp bs 4 cap' b' → n ≤ cap' →
      Unch m m' (fun z => z = bs ∨ z = bp ∨ (0 < cap ∧ z = b) ∨ (¬ Mem.valid_block m b' ∧ z = b')) →
      ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') → IntsOk m' cap' b' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ k, k ≠ t1 → k ≠ t2 → PTree.get k le' = PTree.get k le) →
      Q.normal E0 e le' m')
    (hnil : NoShadow e := by exact NautyVerified.Proofs.Alloc.noShadow_empty) :
    Wp xi ge f (dynalloc1 gs gp elt szE t1 t2 msg msgLen) Q e le m :=
  wp_dynalloc1P (msgLen := msgLen) (fun m c b => IntsOk m c b) hgs hgp hc hD hI
    (fun _ _ _ hz hm => IntsOk.zeros hz hm) hx hty hn hcn hQ hnil

/-- `wp_dynalloc1P` for `LongsOk`. -/
theorem wp_dynalloc1LongsOk {e : env} {f : function} {Q : Post} {le : temp_env} {m : mem}
    {gs gp t1 t2 msg : Common.AST.ident} {elt : Cfrontend.Ctypes.type} {msgLen : Int}
    {bs bp b : block} {cap n : Nat}
    (hgs : Genv.find_symbol ge.genv_genv gs = some bs)
    (hgp : Genv.find_symbol ge.genv_genv gp = some bp)
    (hc : intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv elt) = 8)
    (hD : DynAt m bp bs 8 cap b) (hI : LongsOk m cap b)
    {szE : expr} (hx : ∀ m', Unch m m' (fun z => z = bs ∨ (0 < cap ∧ z = b)) →
      Exec.evalExpr ge e le m' szE = some (.Vint (ir n)))
    (hty : typeof szE = tint) (hn : n < 2147483648) (hcn : 8 * n < 2 ^ 62)
    (hQ : ∀ le' m' cap' b', DynAt m' bp bs 8 cap' b' → n ≤ cap' →
      Unch m m' (fun z => z = bs ∨ z = bp ∨ (0 < cap ∧ z = b) ∨ (¬ Mem.valid_block m b' ∧ z = b')) →
      ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') → LongsOk m' cap' b' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ k, k ≠ t1 → k ≠ t2 → PTree.get k le' = PTree.get k le) →
      Q.normal E0 e le' m')
    (hnil : NoShadow e := by exact NautyVerified.Proofs.Alloc.noShadow_empty) :
    Wp xi ge f (dynalloc1 gs gp elt szE t1 t2 msg msgLen) Q e le m :=
  wp_dynalloc1P (msgLen := msgLen) (fun m c b => LongsOk m c b) hgs hgp hc hD hI
    (fun _ _ _ hz hm => LongsOk.zeros hz hm) hx hty hn hcn hQ hnil

end NautyVerified.Proofs.Alloc
