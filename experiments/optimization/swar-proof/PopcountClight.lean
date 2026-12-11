import Candidate
import Popcount
import NautyVerified.Logic.Wp
import NautyVerified.Proofs.Nextelement.Satisfies

namespace NautyVerified.Optimization.Candidate

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Values
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Maps
open NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs
open Hex.GraphIso.Nauty (popCount)

private abbrev popcountFn := dense.fn.«naugraph:nv_popcount»

/-- The unsigned input is the only argument. The helper is silent and preserves memory. -/
def popcountSpec (x : int64) : FunSpec where
  pre args _ := args = [.Vlong x]
  post _ m t v m' := t = E0 ∧ m' = m ∧ v = .Vint (ir (popCount (bv64 x).toNat))

private def entryTemps (x : int64) : temp_env :=
  PTree.set dense.id.x (.Vlong x) (create_undef_temps popcountFn.fn_temps)

private theorem returnWord (x : int64) (w : int64) (h : bv64 w = swar (bv64 x)) :
    Lib.Integers.Int.repr (Int64.unsigned w) = ir (popCount (bv64 x).toNat) := by
  apply bv32_inj.mp
  have bound : popCount (bv64 x).toNat < 2^64 := by
    rw [Proofs.Refine.popCount_msb]
    have h := List.countP_le_length (p := fun j => (bv64 x).getMsbD j) (l := List.range 64)
    simp at h
    omega
  have hw := congrArg BitVec.toNat (h.trans (swar_correct _))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at hw
  simp only [ir, bv32_repr, intOfZ_Int64_unsigned, intOfZ_zOfInt, hw]

/-- Symbolically execute the function emitted by CompCert's SimplExpr and
    SimplLocals passes on the regenerated, linked C candidate. -/
theorem nv_popcount_satisfies {xi : ExternalCalls} {ge : genv} (x : int64) :
    Satisfies xi ge (.Internal popcountFn) (popcountSpec x) := by
  refine satisfies_internal
    (Entry := fun _ m₀ e le m => e = empty_env ∧ le = entryTemps x ∧ m = m₀) ?_ ?_ ?_
  · intro args m h
    change args = [.Vlong x] at h
    subst args
    refine ⟨empty_env, entryTemps x, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Proofs.Nextelement.norepet_of_nodup (by decide +kernel)
    · exact Proofs.Nextelement.disjoint_of (by decide +kernel)
  · intro args m₀ _
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [dense.fn.«naugraph:nv_popcount».fn_body_eq]
    unfold dense.body.«naugraph:nv_popcount»
    repeat first
      | apply wp_seq
      | (apply wp_skip; dsimp only [seqPost, Post.after])
      | (refine wp_set (by rfl) ?_; dsimp only [seqPost, Post.after])
    refine wp_return_some (by rfl) (by rfl) (by rfl) ?_
    refine ⟨rfl, rfl, congrArg val.Vint (returnWord x _ ?_)⟩
    simp only [bv64_shru, bv64_mul, bv64_and, bv64_add, bv64_sub,
      bv64_repr, intOfZ_Int_unsigned]
    rfl
  · intro eq
    exact absurd (congrArg (fun f : function => f.fn_params.length) eq) (by decide +kernel)

private abbrev candidateEnv := globalenv dense.locals

private abbrev popcountId := dense.id.«naugraph:nv_popcount»

private def popcountBlock : block :=
  (Genv.find_symbol candidateEnv.genv_genv popcountId).getD (PArith.BinPos.Pos.of_nat 1)

private abbrev popcountType := tfun [tulong] tint

kernel_rfl popcount_symbol :
  Genv.find_symbol candidateEnv.genv_genv popcountId = some popcountBlock

kernel_rfl popcount_function :
  Genv.find_funct candidateEnv.genv_genv (.Vptr popcountBlock Ptrofs.zero) =
    some (.Internal popcountFn)

/-- Discharge a direct call to the linked helper by evaluating its argument
    and continuing with the population count in the destination temporary. -/
theorem wp_nv_popcount {xi : ExternalCalls} {f : function} {dst : Option Common.AST.ident}
    {arg : expr} {Q : Post} {e : env} {le : temp_env} {m : mem} {x : int64}
    (hglobal : PTree.get popcountId e = none)
    (ht : typeof arg = tulong) (hx : Exec.evalExpr candidateEnv e le m arg = some (.Vlong x))
    (hpost : Q.normal E0 e (set_opttemp dst (.Vint (ir (popCount (bv64 x).toNat))) le) m) :
    Wp xi candidateEnv f (.Scall dst (.Evar popcountId popcountType) [arg]) Q e le m := by
  refine wp_call (.Internal popcountFn) (popcountSpec x) (nv_popcount_satisfies x)
    (vf := .Vptr popcountBlock Ptrofs.zero) (vargs := [.Vlong x])
    (targs := [tulong]) (tres := tint) (cc := Common.AST.cc_default)
    rfl ?_ ?_ popcount_function rfl rfl ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar, hglobal, popcount_symbol]
    rfl
  · simp only [Exec.evalExprlist, hx, ht, Exec.cast_ll]
  · intro t v m' h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact hpost

mutual
  private def popcountCalls : statement → Nat
    | .Scall _ (.Evar id ty) [a] =>
        if id = popcountId ∧ ty = popcountType ∧ typeof a = tulong then 1 else 0
    | .Ssequence s₁ s₂ | .Sifthenelse _ s₁ s₂ | .Sloop s₁ s₂ =>
        popcountCalls s₁ + popcountCalls s₂
    | .Sswitch _ cases => popcountCases cases
    | .Slabel _ s => popcountCalls s
    | _ => 0

  private def popcountCases : labeled_statements → Nat
    | .LSnil => 0
    | .LScons _ body rest => popcountCalls body + popcountCases rest
end

/-- Both regenerated refinement functions contain two direct calls with the
    signature proved by `wp_nv_popcount`. -/
theorem refine_popcount_calls :
    popcountCalls dense.fn.refine.fn_body = 2 ∧ popcountCalls dense.fn.refine1.fn_body = 2 := by
  decide +kernel

end NautyVerified.Optimization.Candidate
