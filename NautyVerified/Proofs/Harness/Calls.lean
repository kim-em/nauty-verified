import NautyVerified.Proofs.Harness.Options
import NautyVerified.Proofs.Harness.Rd
import NautyVerified.Proofs.Alloc.Zero

/-!
# The harness's calls

`wp_za`: `t = nauty_zalloc(e)`, giving a fresh zero-filled block, in `main`'s
environment `e`, which holds only the local `stats`; `wp_storeV`, an `int`
store. The calls of `nv_io.c` are in `IOEnv.lean` and `Rd.lean`.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Alloc (Fresh zallocSpec zalloc_satisfies zb)

/-- Two identifiers differ: by evaluation, or by a hypothesis either way round. -/
macro "id_ne" : tactic => `(tactic| first | decide | assumption | (apply Ne.symm; assumption))

/-- `t = nauty_zalloc(a)`, in any program with a `NautyEnv`. -/
theorem wp_zaG {ge : genv} [E : NautyEnv ge] {f : function} {Q : Post} {e : env} {le : temp_env}
    {m : mem} {a : expr} (t : ident) {sz : Nat}
    (he : PTree.get dense.id.nauty_zalloc e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tulong] = some [.Vlong (lr sz)]) (hsz : sz < 2 ^ 62)
    (hQ : ∀ b m', Fresh m m' b sz →
      Mem.loadbytes m' b (zOfInt 0) (zOfInt sz) = some (List.replicate sz zb) →
      Q.normal E0 e (PTree.set t (.Vptr b Ptrofs.zero) le) m') :
    Wp Statement.xi ge f (za t a) Q e le m := by
  refine wp_call (vf := .Vptr E.zalloc Ptrofs.zero) (targs := [tulong]) (tres := tptr .Tvoid)
    (cc := cc_default) _ (zallocSpec sz) (zalloc_satisfies sz) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, E.find_zalloc, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, E.funct_zalloc]) rfl ⟨rfl, hsz⟩ ?_
  rintro t' v m' ⟨rfl, b, rfl, hfr, hz⟩
  exact hQ b m' hfr hz

/-- `t = nauty_zalloc(a)`. -/
theorem wp_za {Q : Post} {e : env} {le : temp_env} {m : mem} {a : expr} (t : ident) {sz : Nat}
    (he : PTree.get dense.id.nauty_zalloc e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tulong] = some [.Vlong (lr sz)]) (hsz : sz < 2 ^ 62)
    (hQ : ∀ b m', Fresh m m' b sz →
      Mem.loadbytes m' b (zOfInt 0) (zOfInt sz) = some (List.replicate sz zb) →
      Q.normal E0 e (PTree.set t (.Vptr b Ptrofs.zero) le) m') :
    Wp Statement.xi ge dense.fn.main (za t a) Q e le m :=
  wp_zaG t he ha hsz hQ

/-- `Logic.wp_store`, also reporting that every valid block stays valid. -/
theorem wp_storeV {ge : genv} {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {bo : block}
    {ofs : ptrofs} {o : Array Nat} {n : Nat}
    (harr : ArrayAt m .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (ints o) n)
    (hn : n < 2147483648) (p : ident) (hp : PTree.get p le = some (.Vptr bo ofs))
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (x : Int) (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint)
    (hQ : ∀ m', ArrayAt m' .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (upd (ints o) c (.Vint (ir x))) n →
      Unch m m' (· = bo) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 e le m') :
    Wp Statement.xi ge f (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar p (tptr tint)) a (tptr tint)) tint) rhs)
      Q e le m := by
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 (intOfZ (Ptrofs.unsigned ofs)) c := by
    apply addr_elem ofs _ .Mint32 rfl rfl (by omega)
    have hf := harr.fits
    have h4 : csize .Mint32 = 4 := rfl
    rw [h4] at hf ⊢
    omega
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint32 m bo (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [haddr, hst]
  exact hQ m' harr' (Unch.store hst rfl) fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz

end NautyVerified.Proofs.Harness
