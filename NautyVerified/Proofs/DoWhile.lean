import NautyVerified.Logic.Ints
import NautyVerified.Proofs.Syntax

/-!
# Counted do-while loops

The Clight of `if (di > 0) do B while (--di > 0);` and of
`if (hi > 0) do B while (++h < hi);`, as SimplExpr emits them (the decrement
or increment goes through a temporary `t`), with rules that reduce them to an
invariant `P q` indexed by the number `q` of iterations done:

- `wp_downLoop`, `wp_doDown`: `di` holds `D - q` before iteration `q`;
- `wp_upLoop`, `wp_doUp`: `h` holds `q` and `hi` holds `H`.

The body `B` keeps the counter, finishes normally with `P (q + 1)`, or returns.
-/

namespace NautyVerified.Proofs.DoWhile

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs

variable [binary64_certificate : BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

variable {xi : ExternalCalls} {ge : genv}

abbrev sk (s : statement) : statement := .Ssequence .Sskip s

/-- `while (--di > 0)`, through the temporary `t`. -/
abbrev decIter (di t : ident) : statement :=
  .Ssequence
    (.Ssequence (sk (.Sset t (.Ecast (.Ebinop .Osub (.Etempvar di tint) (ci 1 tint) tint) tint)))
      (.Sset di (.Etempvar t tint)))
    (.Sifthenelse (.Ebinop .Ogt (.Etempvar t tint) (ci 0 tint) tint) .Sskip .Sbreak)

/-- `if (di > 0) do B while (--di > 0);` -/
abbrev doDown (di t : ident) (B : statement) : statement :=
  sk (.Sifthenelse (.Ebinop .Ogt (.Etempvar di tint) (ci 0 tint) tint) (.Sloop B (decIter di t))
    .Sskip)

/-- `while (++h < hi)`, through the temporary `t`. -/
abbrev incIter (h t hi : ident) : statement :=
  .Ssequence
    (.Ssequence (sk (.Sset t (.Ecast (.Ebinop .Oadd (.Etempvar h tint) (ci 1 tint) tint) tint)))
      (.Sset h (.Etempvar t tint)))
    (.Sifthenelse (.Ebinop .Olt (.Etempvar t tint) (.Etempvar hi tint) tint) .Sskip .Sbreak)

/-- `if (hi > 0) do B while (++h < hi);` -/
abbrev doUp (h t hi : ident) (B : statement) : statement :=
  sk (.Sifthenelse (.Ebinop .Ogt (.Etempvar hi tint) (ci 0 tint) tint) (.Sloop B (incIter h t hi))
    .Sskip)

/-- What the body of a counted loop must do in iteration `q`. -/
abbrev bodyPost (e : env) (Q : Post) (R : temp_env → mem → Prop) : Post :=
  { normal := fun tr e' le' m' => tr = E0 ∧ e' = e ∧ R le' m',
    ret := fun tr v m' => Q.ret tr v m' }

/-- `do B while (--di > 0);` from `di = D > 0`. -/
theorem wp_downLoop {f : function} {di t : ident} {B : statement} {Q : Post} {e : env}
    (P : Nat → temp_env → mem → Prop) {D : Nat} (hD0 : 0 < D) (hD : D < 2147483648) (htd : t ≠ di)
    (hB : ∀ q le m, q < D → P q le m →
      PTree.get di le = some (.Vint (ir ((D - q : Nat) : Int))) →
      Wp xi ge f B (bodyPost e Q fun le' m' => P (q + 1) le' m' ∧
        PTree.get di le' = some (.Vint (ir ((D - q : Nat) : Int)))) e le m)
    (hset : ∀ q le m v w, P q le m → P q (PTree.set di v (PTree.set t w le)) m)
    (hQ : ∀ le m, P D le m → Q.normal E0 e le m)
    {le m} (h0 : P 0 le m) (hdi : PTree.get di le = some (.Vint (ir D))) :
    Wp xi ge f (.Sloop B (decIter di t)) Q e le m := by
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = e ∧ ∃ q, q < D ∧ v = D - q ∧ P q le' m' ∧
      PTree.get di le' = some (.Vint (ir ((D - q : Nat) : Int)))
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = e ∧ ∃ q, q < D ∧ v = D - q ∧ P (q + 1) le' m' ∧
      PTree.get di le' = some (.Vint (ir ((D - q : Nat) : Int)))
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := D - 0) ⟨rfl, rfl, 0, hD0, rfl, h0, by simpa using hdi⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, q, hq, rfl, hp, hd⟩
    refine wp_conseq ?_ ?_ ?_ ?_ (hB q le' m' hq hp hd)
    · rintro tr e'' le'' m'' ⟨rfl, rfl, hp', hd'⟩
      exact ⟨rfl, rfl, q, hq, rfl, hp', hd'⟩
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ _ h; exact h.elim
    · intro tr v m'' h; simpa using h
  · rintro v tr e' le' m' ⟨rfl, rfl, q, hq, rfl, hp, hd⟩
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hd, typeof, cop, ir_sub]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gso _ _ htd, temps_gss, typeof, cop]
    rw [ir_lt (a := (0 : Int)) (b := ((D - q : Nat) : Int) - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hq1 : q + 1 < D
    · rw [show decide ((0 : Int) < ((D - q : Nat) : Int) - 1) = true from decide_eq_true (by omega)]
      simp (config := {decide := true}) only [cop, ite_true]
      apply wp_skip
      refine ⟨D - (q + 1), by omega, by simp, rfl, q + 1, hq1, rfl, hset _ _ _ _ _ hp, ?_⟩
      rw [temps_gss]; congr 3; omega
    · rw [show decide ((0 : Int) < ((D - q : Nat) : Int) - 1) = false from decide_eq_false (by omega)]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_break
      have : q + 1 = D := by omega
      rw [this] at hp
      simpa using hQ _ _ (hset _ _ _ _ _ hp)

/-- `if (di > 0) do B while (--di > 0);` from `di = D`. -/
theorem wp_doDown {f : function} {di t : ident} {B : statement} {Q : Post} {e : env}
    (P : Nat → temp_env → mem → Prop) {D : Nat} (hD : D < 2147483648) (htd : t ≠ di)
    (hB : ∀ q le m, q < D → P q le m →
      PTree.get di le = some (.Vint (ir ((D - q : Nat) : Int))) →
      Wp xi ge f B (bodyPost e Q fun le' m' => P (q + 1) le' m' ∧
        PTree.get di le' = some (.Vint (ir ((D - q : Nat) : Int)))) e le m)
    (hset : ∀ q le m v w, P q le m → P q (PTree.set di v (PTree.set t w le)) m)
    (hQ : ∀ le m, P D le m → Q.normal E0 e le m)
    {le m} (h0 : P 0 le m) (hdi : PTree.get di le = some (.Vint (ir D))) :
    Wp xi ge f (doDown di t B) Q e le m := by
  wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr, hdi, typeof, cop]
  rw [ir_lt (a := (0 : Int)) (b := (D : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hD0 : 0 < D
  · rw [show decide ((0 : Int) < (D : Int)) = true from decide_eq_true (by omega)]
    simp (config := {decide := true}) only [cop, ite_true]
    exact wp_downLoop P hD0 hD htd hB hset hQ h0 hdi
  · rw [show decide ((0 : Int) < (D : Int)) = false from decide_eq_false (by omega)]
    simp (config := {decide := true}) only [cop, ite_false]
    apply wp_skip
    have : D = 0 := by omega
    subst this
    exact hQ _ _ h0

/-- `do B while (++h < hi);` from `h = 0` and `hi = H > 0`. -/
theorem wp_upLoop {f : function} {h t hi : ident} {B : statement} {Q : Post} {e : env}
    (P : Nat → temp_env → mem → Prop) {H : Nat} (hH0 : 0 < H) (hH : H < 2147483648)
    (hth : t ≠ h) (hit : hi ≠ t) (hih : hi ≠ h)
    (hB : ∀ q le m, q < H → P q le m → PTree.get h le = some (.Vint (ir (q : Int))) →
      PTree.get hi le = some (.Vint (ir (H : Int))) →
      Wp xi ge f B (bodyPost e Q fun le' m' => P (q + 1) le' m' ∧
        PTree.get h le' = some (.Vint (ir (q : Int))) ∧
        PTree.get hi le' = some (.Vint (ir (H : Int)))) e le m)
    (hset : ∀ q le m v w, P q le m → P q (PTree.set h v (PTree.set t w le)) m)
    (hQ : ∀ le m, P H le m → Q.normal E0 e le m)
    {le m} (h0 : P 0 le m) (hh : PTree.get h le = some (.Vint (ir 0)))
    (hhi : PTree.get hi le = some (.Vint (ir (H : Int)))) :
    Wp xi ge f (.Sloop B (incIter h t hi)) Q e le m := by
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = e ∧ ∃ q, q < H ∧ v = H - q ∧ P q le' m' ∧
      PTree.get h le' = some (.Vint (ir (q : Int))) ∧ PTree.get hi le' = some (.Vint (ir (H : Int)))
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = e ∧ ∃ q, q < H ∧ v = H - q ∧ P (q + 1) le' m' ∧
      PTree.get h le' = some (.Vint (ir (q : Int))) ∧ PTree.get hi le' = some (.Vint (ir (H : Int)))
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := H - 0)
    ⟨rfl, rfl, 0, hH0, rfl, h0, by simpa using hh, hhi⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, q, hq, rfl, hp, hd, hd2⟩
    refine wp_conseq ?_ ?_ ?_ ?_ (hB q le' m' hq hp hd hd2)
    · rintro tr e'' le'' m'' ⟨rfl, rfl, hp', hd', hd2'⟩
      exact ⟨rfl, rfl, q, hq, rfl, hp', hd', hd2'⟩
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ _ h; exact h.elim
    · intro tr v m'' h; simpa using h
  · rintro v tr e' le' m' ⟨rfl, rfl, q, hq, rfl, hp, hd, hd2⟩
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hd, typeof, cop, ir_add]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gso _ _ hth, temps_gso _ _ hit, temps_gso _ _ hih, hd2, temps_gss,
      typeof, cop]
    rw [ir_lt (a := (q : Int) + 1) (b := (H : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hq1 : q + 1 < H
    · rw [show decide ((q : Int) + 1 < (H : Int)) = true from decide_eq_true (by omega)]
      simp (config := {decide := true}) only [cop, ite_true]
      apply wp_skip
      refine ⟨H - (q + 1), by omega, by simp, rfl, q + 1, hq1, rfl, hset _ _ _ _ _ hp, ?_, ?_⟩
      · rw [temps_gss] <;> first | rfl | (push_cast; rfl) | push_cast
      · rw [temps_gso _ _ hih, temps_gso _ _ hit, hd2]
    · rw [show decide ((q : Int) + 1 < (H : Int)) = false from decide_eq_false (by omega)]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_break
      have : q + 1 = H := by omega
      rw [this] at hp
      simpa using hQ _ _ (hset _ _ _ _ _ hp)

/-- `if (hi > 0) do B while (++h < hi);` from `h = 0` and `hi = H`. -/
theorem wp_doUp {f : function} {h t hi : ident} {B : statement} {Q : Post} {e : env}
    (P : Nat → temp_env → mem → Prop) {H : Nat} (hH : H < 2147483648)
    (hth : t ≠ h) (hit : hi ≠ t) (hih : hi ≠ h)
    (hB : ∀ q le m, q < H → P q le m → PTree.get h le = some (.Vint (ir (q : Int))) →
      PTree.get hi le = some (.Vint (ir (H : Int))) →
      Wp xi ge f B (bodyPost e Q fun le' m' => P (q + 1) le' m' ∧
        PTree.get h le' = some (.Vint (ir (q : Int))) ∧
        PTree.get hi le' = some (.Vint (ir (H : Int)))) e le m)
    (hset : ∀ q le m v w, P q le m → P q (PTree.set h v (PTree.set t w le)) m)
    (hQ : ∀ le m, P H le m → Q.normal E0 e le m)
    {le m} (h0 : P 0 le m) (hh : PTree.get h le = some (.Vint (ir 0)))
    (hhi : PTree.get hi le = some (.Vint (ir (H : Int)))) :
    Wp xi ge f (doUp h t hi B) Q e le m := by
  wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr, hhi, typeof, cop]
  rw [ir_lt (a := (0 : Int)) (b := (H : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hH0 : 0 < H
  · rw [show decide ((0 : Int) < (H : Int)) = true from decide_eq_true (by omega)]
    simp (config := {decide := true}) only [cop, ite_true]
    exact wp_upLoop P hH0 hH hth hit hih hB hset hQ h0 hh hhi
  · rw [show decide ((0 : Int) < (H : Int)) = false from decide_eq_false (by omega)]
    simp (config := {decide := true}) only [cop, ite_false]
    apply wp_skip
    have : H = 0 := by omega
    subst this
    exact hQ _ _ h0

end NautyVerified.Proofs.DoWhile
