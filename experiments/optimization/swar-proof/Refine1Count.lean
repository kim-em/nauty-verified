import PopcountClight
import NautyVerified.Proofs.Refine1.Count

namespace NautyVerified.Optimization.Candidate

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Spec NautyVerified.Proofs
open NautyVerified.Proofs.Set (sk pv)
open NautyVerified.Proofs.Refine (tv ix)
open NautyVerified.Proofs.Graph (GraphAt)
open Hex.GraphIso.Nauty (VSet popCount)

variable {xi : ExternalCalls}

private abbrev ge := globalenv dense.locals

/-- `if ((x = workset0 & g[lab[i]]) != 0) cnt = POPCOUNT(x); else cnt = 0;`, with
the result temporary `r` and intersection temporary `t`. -/
abbrev cnt1 (r t : Common.AST.ident) : statement :=
  .Ssequence
    (.Ssequence
      (sk (.Sset t (.Ecast (.Ebinop .Oand (.Etempvar dense.id.workset0 tulong)
        (.Ederef (.Ebinop .Oadd (pv dense.id.g) (ix dense.id.lab (tv dense.id.i)) (tptr tulong))
          tulong) tulong) tulong)))
      (.Sset dense.id.x (.Etempvar t tulong)))
    (.Sifthenelse (.Ebinop .One (.Etempvar t tulong) (ci 0 tint) tint)
      (.Ssequence
        (sk (.Scall (some r) (.Evar dense.id.«naugraph:nv_popcount» (tfun [tulong] tint))
          [.Etempvar dense.id.x tulong]))
        (.Sset dense.id.cnt (tv r))) (sk (.Sset dense.id.cnt (ci 0 tint))))

/-- A path through the binary statement constructors in the generated body.
A false entry selects the first child. -/
def statementAt : List Bool → statement → Option statement
  | [], s => some s
  | b :: bs, .Ssequence l r | b :: bs, .Sloop l r | b :: bs, .Sifthenelse _ l r =>
      statementAt bs (if b then r else l)
  | _ :: _, _ => none

private def countPath : List Bool :=
  [true, true, true, true, true, true, false, false, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true]

private def firstCount : Option statement :=
  statementAt (countPath ++ [false]) dense.fn.refine1.fn_body

private def subsequentCount : Option statement :=
  statementAt (countPath ++ [true, true, true, false, false, true, false]) dense.fn.refine1.fn_body

/-- Read the generated destination at a known position. The shape equations
below independently check the entire statement around each destination. -/
def setDestination (body : Option statement) (path : List Bool) : Common.AST.ident :=
  match body.bind (statementAt path) with
  | some (.Sset id _) => id
  | _ => dense.id.x

def callDestination (body : Option statement) (path : List Bool) : Common.AST.ident :=
  match body.bind (statementAt path) with
  | some (.Scall (some id) _ _) => id
  | _ => dense.id.x

private def countTempsDistinct (body : Option statement) : Prop :=
  [dense.id.x, dense.id.cnt, dense.id.workset0, dense.id.g, dense.id.lab, dense.id.i,
    setDestination body [false, false, true],
    callDestination body [true, false, false, true]].Pairwise (· ≠ ·)

theorem firstCount_temps_distinct : countTempsDistinct firstCount := by
  unfold countTempsDistinct
  decide +kernel

theorem subsequentCount_temps_distinct : countTempsDistinct subsequentCount := by
  unfold countTempsDistinct
  decide +kernel

private def countShape (body : Option statement) : statement :=
  cnt1 (callDestination body [true, false, false, true]) (setDestination body [false, false, true])

kernel_rfl firstCount_eq : firstCount = some (countShape firstCount)

kernel_rfl subsequentCount_eq : subsequentCount = some (countShape subsequentCount)

/-- Evaluate the candidate's count, preserving memory and every temporary
outside the count, intersection, and helper result. -/
theorem wp_cnt1 {f : function} {Q : Post} {le : temp_env} {m : mem} {n : Nat} {r t : Common.AST.ident}
    (htx : t ≠ dense.id.x) {w : Lib.Integers.int64} {ws : VSet n}
    (hw : PTree.get dense.id.workset0 le = some (.Vlong w))
    (hrep : SetRep (fun _ => bv64 w) 1 ws)
    {bg : block} {gofs : ptrofs} {gw : Nat → Lib.Integers.int64} {rows : Array (VSet n)}
    (hg : GraphAt m bg gofs gw rows 1) (hgp : PTree.get dense.id.g le = some (.Vptr bg gofs))
    {bl : block} {lofs : ptrofs} {lab : Array Nat}
    (hlab : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n)
    (hlp : PTree.get dense.id.lab le = some (.Vptr bl lofs)) {k : Nat} (hk : k < n)
    (hlk : lab[k]! < n) (hi : PTree.get dense.id.i le = some (.Vint (ir k)))
    (hn : n < 2147483648)
    (hQ : ∀ le', PTree.get dense.id.cnt le' = some (.Vint (ir (ws.cardInter rows[lab[k]!]! : Nat))) →
      (∀ y, y ≠ t → y ≠ dense.id.x → y ≠ dense.id.cnt → y ≠ r → PTree.get y le' = PTree.get y le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (cnt1 r t) Q empty_env le m := by
  have hrow := hg.arr
  rw [Nat.one_mul] at hrow
  have hlk' := eval_at (ge := ge) (e := empty_env) hlab hn dense.id.lab hlp (tv dense.id.i) k hk hi rfl
  have hgw : Exec.evalExpr ge empty_env le m
      (.Ederef (.Ebinop .Oadd (pv dense.id.g) (ix dense.id.lab (tv dense.id.i)) (tptr tulong))
        tulong) = some (.Vlong (gw lab[k]!)) := by
    change Exec.evalExpr ge empty_env le m
      (.Ederef (.Ebinop .Oadd (.Etempvar dense.id.g (tptr tulong)) (ix dense.id.lab (tv dense.id.i))
        (tptr tulong)) tulong) = _
    rw [Exec.evalExpr, Exec.evalExpr,
      show Exec.evalExpr ge empty_env le m (.Etempvar dense.id.g (tptr tulong)) = _ from hgp,
      hlk']
    simp only [typeof, cop, Exec.derefLoc, access_mode]
    apply load_array hrow hlk
    apply addr_elem gofs _ .Mint64 rfl rfl (by omega)
    have hf := hrow.fits
    have h8 : csize .Mint64 = 8 := rfl
    rw [h8] at hf ⊢
    omega
  -- the count is `cardInter`
  have hcard : popCount (bv64 (Int64.and w (gw lab[k]!))).toNat = ws.cardInter rows[lab[k]!]! := by
    have := Refine.cardInter_words (M := 1) (a := fun _ => w) (b := fun j => gw (1 * lab[k]! + j))
      hrep (hg.rep _ hlk)
    simpa using this
  wp_step; wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [Exec.evalExpr, Exec.evalExpr, show Exec.evalExpr ge empty_env le m (.Etempvar dense.id.workset0 tulong) = _ from hw, hgw]
  simp only [typeof, cop]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  apply wp_if_eval
  simp only [Exec.evalExpr]
  rw [temps_gso _ _ htx, temps_gss]
  simp only [typeof, cop]
  let le2 := PTree.set dense.id.x (.Vlong (Int64.and w (gw lab[k]!)))
    (PTree.set t (.Vlong (Int64.and w (gw lab[k]!))) le)
  have ho2 : ∀ y, y ≠ t → y ≠ dense.id.x → PTree.get y le2 = PTree.get y le := fun y h1 h2 => by
    simp only [le2]; rw [temps_gso _ _ h2, temps_gso _ _ h1]
  by_cases hz : Int64.eq (Int64.and w (gw lab[k]!)) (Cfrontend.Cop.cast_int_long .Signed (ir 0)) = true
  · rw [hz]
    simp only [Bool.not_true, cop, Bool.false_eq_true, ite_false]
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, cop]
    refine hQ _ ?_ fun y h1 h2 h3 _ => by rw [temps_gso _ _ h3, ho2 y h1 h2]
    rw [temps_gss, ← hcard]
    have h0 : Int64.and w (gw lab[k]!) = lr 0 := by
      have := (bv64_eq _ _).symm.trans hz
      simp only [decide_eq_true_eq] at this
      exact bv64_inj.1 (this.trans (by rfl))
    rw [h0, show bv64 (lr 0) = 0 by simp [intOfZ_zOfInt]]
    rfl
  · rw [show Int64.eq (Int64.and w (gw lab[k]!)) (Cfrontend.Cop.cast_int_long .Signed (ir 0)) = false by
      simpa using hz]
    simp only [Bool.not_false, cop, ite_true]
    apply wp_seq
    apply wp_seq
    apply wp_skip
    apply wp_nv_popcount (x := Int64.and w (gw lab[k]!)) rfl rfl
    · exact temps_gss _ _ _
    dsimp only [set_opttemp, seqPost, Post.after]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    refine hQ _ ?_ fun y h1 h2 h3 h4 => by rw [temps_gso _ _ h3, temps_gso _ _ h4, ho2 y h1 h2]
    rw [temps_gss, hcard]

end NautyVerified.Optimization.Candidate
