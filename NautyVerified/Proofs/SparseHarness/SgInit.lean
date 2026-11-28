import NautyVerified.Proofs.SparseHarness.Fields
import NautyVerified.Proofs.Sparse.Init.Satisfies
import NautyVerified.Proofs.SparseHarness.Syntax

/-!
# `SG_INIT`

`wp_sgInitT`: `SG_INIT(x)` on a local `sparsegraph` `x` (`sgInitT`, through
SimplExpr's temporaries `t1` to `t5`; `sgInit` and `cgInit` are its two
instances) sets `v`, `d`, `e` and `w` to `NULL` and the four lengths to 0
(`initVals`).
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Harness (pi)
open NautyVerified.Proofs.Sparse (sgTy lval_v lval_w lval_e lval_d lval_vlen lval_dlen lval_elen)

/-- `SG_INIT(x)`, through the temporaries `t1` to `t5`. -/
abbrev sgInitT (x t1 t2 t3 t4 t5 : ident) : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sassign (mem_ x sparse.id.«v» (tptr tulong)) (.Ecast (ci 0 tint) (tptr Tvoid))))
      (.Ssequence
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (sk (.Sset t1 (.Ecast (.Ecast (ci 0 tint) (tptr Tvoid)) (tptr tint))))
                (.Sassign (mem_ x sparse.id.«w» (tptr tint)) (pi t1)))
              (.Sset t2 (.Ecast (pi t1) (tptr tint))))
            (.Sassign (mem_ x sparse.id.«e» (tptr tint)) (pi t2)))
          (.Sassign (mem_ x sparse.id.«d» (tptr tint)) (pi t2)))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset t3 (.Ecast (ci 0 tint) tulong)))
                    (.Sassign (mem_ x sparse.id.«wlen» tulong) (.Etempvar t3 tulong)))
                  (.Sset t4 (.Ecast (.Etempvar t3 tulong) tulong)))
                (.Sassign (mem_ x sparse.id.«elen» tulong) (.Etempvar t4 tulong)))
              (.Sset t5 (.Ecast (.Etempvar t4 tulong) tulong)))
            (.Sassign (mem_ x sparse.id.«dlen» tulong) (.Etempvar t5 tulong)))
          (.Sassign (mem_ x sparse.id.«vlen» tulong) (.Etempvar t5 tulong)))))
    (sk .Sbreak))

theorem sgInit_eq :
    sgInit = sgInitT sparse.id.sg (idOf 709) (idOf 710) (idOf 711) (idOf 712) (idOf 713) := rfl

theorem cgInit_eq :
    cgInit = sgInitT sparse.id.canong (idOf 714) (idOf 715) (idOf 716) (idOf 717) (idOf 718) := rfl

/-- The slots after `SG_INIT`: `v`, `d`, `e`, `w` are `NULL`, the lengths 0. -/
def initVals (vals : Nat → Option val) (i : Nat) : Option val :=
  if i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 then some Vnullptr
  else if 6 ≤ i ∧ i ≤ 9 then some (.Vlong (lr 0)) else vals i

theorem SgAt.congr {m : mem} {b : block} {v₁ v₂ : Nat → Option val} (h : SgAt m b v₁)
    (he : ∀ i < 10, v₁ i = v₂ i) : SgAt m b v₂ := ⟨fun i hi => he i hi ▸ h.1 i hi, h.2⟩

theorem wp_setE {xi : ExternalCalls} {ge : genv} {f : function} {Q : Post} {e : env}
    {le : temp_env} {m : mem} {id : ident} {a : expr} {v : val}
    (hv : Exec.evalExpr ge e le m a = some v) (hQ : Q.normal E0 e (PTree.set id v le) m) :
    Wp xi ge f (.Sset id a) Q e le m :=
  wp_set_eval (by rw [hv]; exact hQ)

theorem wp_sgInitT {xi : ExternalCalls} {f : function} {Q : Post} {e : env} {le : temp_env}
    {m : mem} {x t1 t2 t3 t4 t5 : ident} {b : block} {vals : Nat → Option val}
    (hx : PTree.get x e = some (b, sgTy)) (h : SgAt m b vals)
    (hQ : ∀ le' m', SgAt m' b (initVals vals) → Unch m m' (· = b) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ y, y ≠ t1 → y ≠ t2 → y ≠ t3 → y ≠ t4 → y ≠ t5 → PTree.get y le' = PTree.get y le) →
      Q.normal E0 e le' m') :
    Wp xi sparseGe f (sgInitT x t1 t2 t3 t4 t5) Q e le m := by
  apply Sparse.Init.wp_once
  wp_seqs
  refine wp_sgStore 1 (by decide) hx (lval_v b _) (by rfl) (by rfl) (by rfl) h fun m1 h1 u1 g1 => ?_
  wp_seqs
  refine wp_setE (by rfl) ?_
  wp_seqs
  refine wp_sgStore 5 (by decide) hx (lval_w b _) (by rfl) (by exact temps_gss _ _ _) (by rfl) h1 fun m2 h2 u2 g2 => ?_
  wp_seqs
  refine wp_setE (by simp only [Exec.evalExpr, temps_gss]; rfl) ?_
  wp_seqs
  refine wp_sgStore 4 (by decide) hx (lval_e b _) (by rfl) (by exact temps_gss _ _ _) (by rfl) h2 fun m3 h3 u3 g3 => ?_
  wp_seqs
  refine wp_sgStore 3 (by decide) hx (lval_d b _) (by rfl) (by exact temps_gss _ _ _) (by rfl) h3 fun m4 h4 u4 g4 => ?_
  wp_seqs
  refine wp_setE (by rfl) ?_
  wp_seqs
  refine wp_sgStore 9 (by decide) hx (lval_wlen b _) (by rfl) (by exact temps_gss _ _ _) (by rfl) h4 fun m5 h5 u5 g5 => ?_
  wp_seqs
  refine wp_setE (by simp only [Exec.evalExpr, temps_gss]; rfl) ?_
  wp_seqs
  refine wp_sgStore 8 (by decide) hx (lval_elen b _) (by rfl) (by exact temps_gss _ _ _) (by rfl) h5 fun m6 h6 u6 g6 => ?_
  wp_seqs
  refine wp_setE (by simp only [Exec.evalExpr, temps_gss]; rfl) ?_
  wp_seqs
  refine wp_sgStore 7 (by decide) hx (lval_dlen b _) (by rfl) (by exact temps_gss _ _ _) (by rfl) h6 fun m7 h7 u7 g7 => ?_
  wp_seqs
  refine wp_sgStore 6 (by decide) hx (lval_vlen b _) (by rfl) (by exact temps_gss _ _ _) (by rfl) h7 fun m8 h8 u8 g8 => ?_
  wp_seqs
  refine hQ _ m8 (h8.congr fun i hi => ?_) ?_ ?_ ?_
  · match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  · exact u1.trans (u2.trans (u3.trans (u4.trans (u5.trans (u6.trans (u7.trans u8))))))
  · exact fun z hz => g8 _ (g7 _ (g6 _ (g5 _ (g4 _ (g3 _ (g2 _ (g1 _ hz)))))))
  · intro y h1 h2 h3 h4 h5
    rw [temps_gso _ _ h5, temps_gso _ _ h4, temps_gso _ _ h3, temps_gso _ _ h2, temps_gso _ _ h1]

end NautyVerified.Proofs.SparseHarness
