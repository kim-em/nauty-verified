import NautyVerified.Proofs.IO.Token
import NautyVerified.Logic.Wp
import NautyVerified.Logic.Simp
import NautyVerified.Exec.Cop
import NautyVerified.Proofs.Syntax
import NautyVerified.Source.Dense

/-!
# `nv_read` meets its specification

`nv_read` (`c/harness/nv_io.c`) over the shim's `nv_getc`: when the values
`nv_getc` returns are `w`, with `Seg x w` (white space, an optional sign and
digits denoting `x`, then -1 or a byte that is not a digit), it returns `x`,
its trace is those `nv_getc` events and memory is unchanged (`readSpecB`). The body is stated over the shim's
identifiers, which are numbered differently in the dense and the sparse
program; its locals and temporaries are the same in both.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

namespace R
abbrev c : ident := Source.dense.id.c
abbrev k : ident := Source.dense.id.k
abbrev v : ident := Source.dense.id.v
abbrev t69 : ident := Proofs.idOf 703
abbrev t70 : ident := Proofs.idOf 704
abbrev t71 : ident := Proofs.idOf 705
abbrev t72 : ident := Proofs.idOf 706
abbrev t73 : ident := Proofs.idOf 707
abbrev t74 : ident := Proofs.idOf 708
abbrev t75 : ident := Proofs.idOf 709
abbrev t76 : ident := Proofs.idOf 710
end R

/-! `nv_read`'s Clight, in pieces. -/

abbrev rdInit1 : statement :=
  (.Ssequence
    .Sskip
    (.Sset R.k (ci 0 tint)))

abbrev rdInit2 : statement :=
  (.Ssequence
    .Sskip
    (.Sset R.v (.Ecast (ci 0 tint) tulong)))

@[irreducible] def rdGetc0 (getc : ident) : statement :=
  (.Ssequence
    (.Ssequence
      .Sskip
      (.Scall (some R.t69) (.Evar getc (tfun [] tint)) []))
    (.Sset R.c (.Etempvar R.t69 tint)))

@[irreducible] def rdWS (getc : ident) : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sifthenelse (.Ebinop .Oeq (.Etempvar R.c tint) (ci 32 tint) tint)
            (.Sset R.t70 (ci 1 tint))
            (.Ssequence
              .Sskip
              (.Sifthenelse (.Ebinop .Oge (.Etempvar R.c tint) (ci 9 tint) tint)
                (.Ssequence
                  (.Ssequence
                    .Sskip
                    (.Sset R.t70 (.Ecast (.Ebinop .Ole (.Etempvar R.c tint) (ci 13 tint) tint) tbool)))
                  (.Sset R.t70 (.Ecast (.Etempvar R.t70 tint) tbool)))
                (.Ssequence
                  .Sskip
                  (.Sset R.t70 (.Ecast (ci 0 tint) tbool)))))))
        (.Sifthenelse (.Etempvar R.t70 tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Scall (some R.t71) (.Evar getc (tfun [] tint)) []))
        (.Sset R.c (.Etempvar R.t71 tint))))
    .Sskip)

@[irreducible] def rdSign (getc : ident) : statement :=
  (.Ssequence
    (.Ssequence
      .Sskip
      (.Sifthenelse (.Ebinop .Oeq (.Etempvar R.c tint) (ci 45 tint) tint)
        (.Sset R.t73 (ci 1 tint))
        (.Ssequence
          .Sskip
          (.Sset R.t73 (.Ecast (.Ebinop .Oeq (.Etempvar R.c tint) (ci 43 tint) tint) tbool)))))
    (.Sifthenelse (.Etempvar R.t73 tint)
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sset R.k (.Ebinop .Oeq (.Etempvar R.c tint) (ci 45 tint) tint)))
        (.Ssequence
          (.Ssequence
            .Sskip
            (.Scall (some R.t72) (.Evar getc (tfun [] tint)) []))
          (.Sset R.c (.Etempvar R.t72 tint))))
      .Sskip))

@[irreducible] def rdChk  (fail : ident) : statement :=
  (.Ssequence
    (.Ssequence
      .Sskip
      (.Sifthenelse (.Ebinop .Olt (.Etempvar R.c tint) (ci 48 tint) tint)
        (.Sset R.t74 (ci 1 tint))
        (.Ssequence
          .Sskip
          (.Sset R.t74 (.Ecast (.Ebinop .Ogt (.Etempvar R.c tint) (ci 57 tint) tint) tbool)))))
    (.Sifthenelse (.Etempvar R.t74 tint)
      (.Ssequence
        .Sskip
        (.Scall none (.Evar fail (tfun [] .Tvoid)) []))
      .Sskip))

@[irreducible] def rdDL (getc : ident) : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sifthenelse (.Ebinop .Oge (.Etempvar R.c tint) (ci 48 tint) tint)
            (.Ssequence
              .Sskip
              (.Sset R.t75 (.Ecast (.Ebinop .Ole (.Etempvar R.c tint) (ci 57 tint) tint) tbool)))
            (.Sset R.t75 (ci 0 tint))))
        (.Sifthenelse (.Etempvar R.t75 tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sset R.v (.Ebinop .Oadd (.Ebinop .Omul (.Etempvar R.v tulong) (ci 10 tint) tulong) (.Ecast (.Ebinop .Osub (.Etempvar R.c tint) (ci 48 tint) tint) tulong) tulong)))
        (.Ssequence
          (.Ssequence
            .Sskip
            (.Scall (some R.t76) (.Evar getc (tfun [] tint)) []))
          (.Sset R.c (.Etempvar R.t76 tint)))))
    .Sskip)

@[irreducible] def rdRet : statement :=
  (.Ssequence
    (.Ssequence
      .Sskip
      (.Sifthenelse (.Etempvar R.k tint)
        (.Ssequence
          .Sskip
          (.Sreturn (some (.Ecast (.Ebinop .Osub (cl 0 tulong) (.Etempvar R.v tulong) tulong) tlong))))
        .Sskip))
    (.Ssequence
      .Sskip
      (.Sreturn (some (.Ecast (.Etempvar R.v tulong) tlong)))))

/-- `nv_read`'s Clight. -/
def readBody (getc fail : ident) : statement :=
  .Ssequence rdInit1 (.Ssequence rdInit2 (.Ssequence (rdGetc0 getc) (.Ssequence (rdWS getc)
    (.Ssequence (rdSign getc) (.Ssequence (rdChk fail) (.Ssequence (rdDL getc) rdRet))))))

/-- The shim's blocks in a global environment. -/
structure ShimEnv (ge : genv) (getc putc : ident) where
  bGetc : block
  bPutc : block
  find_getc : Genv.find_symbol ge.genv_genv getc = some bGetc
  find_putc : Genv.find_symbol ge.genv_genv putc = some bPutc
  funct_getc : Genv.find_funct_ptr ge.genv_genv bGetc =
    some (.External (.EF_external Statement.nameGetc Statement.sigGetc) [] tint cc_default)
  funct_putc : Genv.find_funct_ptr ge.genv_genv bPutc =
    some (.External (.EF_external Statement.namePutc Statement.sigPutc) [tint] .Tvoid cc_default)

/-- `nv_getc()` returning `c` (a byte, or -1). -/
def getcSpec (c : Int) : FunSpec where
  pre args _ := args = []
  post _ m t v m' := t = [getcEvI c] ∧ v = .Vint (ir c) ∧ m' = m

theorem getc_satisfies {ge : genv} (c : Int) :
    Satisfies Statement.xi ge
      (.External (.EF_external Statement.nameGetc Statement.sigGetc) [] tint cc_default)
      (getcSpec c) :=
  satisfies_external fun args m hargs => by
    subst hargs
    refine ⟨[getcEvI c], .Vint (ir c), m, ?_, rfl, rfl, rfl⟩
    show Statement.extSem _ _ _ _ _ _ _ _
    simp only [Statement.extSem, and_self, ite_true]
    exact .intro _ m (.EVint (ir c)) (.Vint (ir c)) (.ev_match_int _)

/-- `t = nv_getc()` returning `c`. -/
theorem wp_getc {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (t : ident) (c : Int)
    (hQ : Q.normal [getcEvI c] empty_env (PTree.set t (.Vint (ir c)) le) m) :
    Wp Statement.xi ge f (.Scall (some t) (.Evar getc (tfun [] tint)) []) Q empty_env le m := by
  refine wp_call (vf := .Vptr S.bGetc Ptrofs.zero) (targs := []) (tres := tint)
    (cc := cc_default) _ (getcSpec c) (getc_satisfies c) rfl
    (by simp [Exec.evalExpr, Exec.lvalOfVar, empty_env, S.find_getc,
      Exec.derefLoc, Cfrontend.Ctypes.access_mode])
    rfl (by simp [Genv.find_funct, S.funct_getc]) rfl rfl ?_
  rintro t' v m' ⟨rfl, rfl, rfl⟩
  exact hQ

/-- One step of `nv_read`'s straight-line code. -/
macro "rs" : tactic => `(tactic| first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])
  | (apply wp_set_eval; simp (config := {decide := true}) only [Exec.evalExpr, temps_gss, temps_gso,
      typeof, cop])
  | (apply wp_if_eval; simp (config := {decide := true}) only [Exec.evalExpr, temps_gss, temps_gso,
      typeof, cop]))

theorem byte_eq {b : Int} {n : Int} (hb0 : -1 ≤ b) (hb : b < 256) (h0 : 0 ≤ n) (hn : n < 256) :
    Lib.Integers.Int.eq (ir b) (Lib.Integers.Int.repr (zOfInt n)) = decide (b = n) :=
  ir_eq (by unfold InInt; omega) (by unfold InInt; omega)

theorem byte_lt {b : Int} {n : Int} (hb0 : -1 ≤ b) (hb : b < 256) (h0 : 0 ≤ n) (hn : n < 256) :
    Lib.Integers.Int.lt (ir b) (Lib.Integers.Int.repr (zOfInt n)) = decide (b < n) :=
  ir_lt (by unfold InInt; omega) (by unfold InInt; omega)

theorem byte_gt {b : Int} {n : Int} (hb0 : -1 ≤ b) (hb : b < 256) (h0 : 0 ≤ n) (hn : n < 256) :
    Lib.Integers.Int.lt (Lib.Integers.Int.repr (zOfInt n)) (ir b) = decide (n < b) :=
  ir_lt (by unfold InInt; omega) (by unfold InInt; omega)

/-- Evaluate a byte comparison in a condition. -/
macro "bsimp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := first | decide | omega | assumption) only [$hs,*, cop, byte_eq, byte_lt, byte_gt,
    decide_eq_true, decide_eq_false, Bool.not_true, Bool.not_false, ite_true, ite_false,
    Bool.false_eq_true, reduceIte])
macro "ifF" : tactic => `(tactic| rw [if_neg (by simp; omega)])
macro "ifT" : tactic => `(tactic| rw [if_pos (by simp; omega)])

/-- Run `nv_read`'s straight-line code, evaluating with the given facts. -/
macro "rsx" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| repeat (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])
  | (apply wp_set_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, byte_eq, byte_lt, byte_gt, decide_eq_true,
      decide_eq_false, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, reduceIte])
  | (apply wp_if_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, byte_eq, byte_lt, byte_gt, decide_eq_true,
      decide_eq_false, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, reduceIte])))

/-- The byte the whitespace loop is at, with the spaces `rest` still to skip
before the byte `b`. -/
def nxt (b : Nat) : List Nat → Nat
  | [] => b
  | s :: _ => s

theorem tail_snoc (pre : List Nat) (s y : Nat) :
    (pre ++ [s]).tail ++ [y] = (pre ++ [s] ++ [y]).tail := by
  cases pre <;> simp

/-- The whitespace-skipping loop, over the spaces `sp` and up to the byte `b`,
which is a sign or a digit. -/
theorem wp_ws {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (sp : List Nat) (b : Nat) (hsp : ∀ s ∈ sp, Statement.IsSpace s)
    (hb : b = 43 ∨ b = 45 ∨ (48 ≤ b ∧ b ≤ 57)) (hc : PTree.get R.c le = some (.Vint (ir (nxt b sp))))
    (hQ : ∀ le', PTree.get R.c le' = some (.Vint (ir b)) →
      (∀ k, k ≠ R.c → k ≠ R.t70 → k ≠ R.t71 → PTree.get k le' = PTree.get k le) →
      Q.normal (getcTr (sp ++ [b]).tail) empty_env le' m) :
    Wp Statement.xi ge f (rdWS getc) Q empty_env le m := by
  unfold rdWS
  let I := fun (n : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧ m' = m ∧
    ∃ pre rest, sp = pre ++ rest ∧ n = rest.length ∧ t = getcTr (pre ++ [nxt b rest]).tail ∧
      PTree.get R.c le' = some (.Vint (ir (nxt b rest))) ∧
      ∀ k, k ≠ R.c → k ≠ R.t70 → k ≠ R.t71 → PTree.get k le' = PTree.get k le
  refine wp_loop (I := I) (J := fun n t e' le' m' => 0 < n ∧ I (n - 1) t e' le' m') (n := sp.length) ?_ ?_
    ⟨rfl, rfl, [], sp, rfl, rfl, rfl, hc, fun _ _ _ _ => rfl⟩
  · rintro n t e' le' m' ⟨rfl, rfl, pre, rest, hsplit, rfl, rfl, hc', ho⟩
    cases rest with
    | nil =>
      have hb256 : b < 256 := by omega
      rsx [hc', nxt]
      apply wp_break
      simp only [E0_append, append_E0]
      rw [List.append_nil] at hsplit
      subst hsplit
      refine hQ _ (by simp (config := {decide := true}) only [temps_gso]; exact hc') fun k h1 h2 h3 => ?_
      simp only [temps_gso _ _ h2]
      exact ho k h1 h2 h3
    | cons s rest =>
      have hs : Statement.IsSpace s := hsp s (by rw [hsplit]; simp)
      unfold Statement.IsSpace at hs
      have hs256 : s < 256 := by omega
      by_cases h32 : s = 32
      · subst h32
        rsx [hc', nxt]
        refine wp_getc S _ (nxt b rest) ?_
        rsx [nxt]
        refine ⟨by simp, rfl, rfl, pre ++ [32], rest, by rw [hsplit]; simp, by simp, ?_, by simp; cases rest <;> rfl, ?_⟩
        · simp only [E0_append, append_E0, nxt, getcTr, ← tail_snoc, List.map_append]; rfl
        · intro k h1 h2 h3
          simp only [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3]
          exact ho k h1 h2 h3
      · have h9 : 9 ≤ s ∧ s ≤ 13 := by omega
        rsx [hc', nxt]
        refine wp_getc S _ (nxt b rest) ?_
        rsx [nxt]
        refine ⟨by simp, rfl, rfl, pre ++ [s], rest, by rw [hsplit]; simp, by simp, ?_, by simp; cases rest <;> rfl, ?_⟩
        · simp only [E0_append, append_E0, nxt, getcTr, ← tail_snoc, List.map_append]; rfl
        · intro k h1 h2 h3
          simp only [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3]
          exact ho k h1 h2 h3
  · rintro n t e' le' m' hJ
    apply wp_skip
    exact ⟨n - 1, by omega, by simpa using hJ.2⟩

/-- The value `nv_getc` returned at the digit loop's position, with the digits
`rest` to go before the terminator `c`. -/
def cur (c : Int) : List Nat → Int
  | d :: _ => ((48 + d : Nat) : Int)
  | [] => c

/-- The values the digit loop has read with the digits `pre` processed and
`rest` to go before the terminator `c`. -/
def consumed (c : Int) (pre rest : List Nat) : List Int :=
  (pre.map (fun d => ((48 + d : Nat) : Int)) ++ [cur c rest]).tail

theorem consumed_step (c : Int) (pre rest : List Nat) (d : Nat) :
    consumed c pre (d :: rest) ++ [cur c rest] = consumed c (pre ++ [d]) rest := by
  simp only [consumed, cur, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append]
  cases pre <;> simp

theorem lrI_mul (a b : Int) : Lib.Integers.Int64.mul (lr a) (lr b) = lr (a * b) := by
  apply bv64_inj.1
  simp only [bv64_mul, bv64_repr, intOfZ_zOfInt, ← BitVec.ofInt_mul]

theorem lrI_add (a b : Int) : Lib.Integers.Int64.add (lr a) (lr b) = lr (a + b) := by
  apply bv64_inj.1
  simp only [bv64_add, bv64_repr, intOfZ_zOfInt, ← BitVec.ofInt_add]

theorem lrI_sub (a b : Int) : Lib.Integers.Int64.sub (lr a) (lr b) = lr (a - b) := by
  apply bv64_inj.1
  simp only [bv64_sub, bv64_repr, intOfZ_zOfInt, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem lr_digit (V d : Nat) (hd : d < 10) :
    Lib.Integers.Int64.add (Lib.Integers.Int64.mul (lr V)
      (Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 10))))
      (Cfrontend.Cop.cast_int_long .Signed
        (Lib.Integers.Int.sub (ir ((48 + d : Nat) : Int)) (Lib.Integers.Int.repr (zOfInt 48)))) =
      lr ((V * 10 + d : Nat) : Int) := by
  rw [show Lib.Integers.Int.repr (zOfInt 48) = ir 48 from rfl, ir_sub,
    show Lib.Integers.Int.repr (zOfInt 10) = ir 10 from rfl,
    cast_int_long_ir (by unfold InInt; omega), cast_int_long_ir (by unfold InInt; omega), lrI_mul, lrI_add]
  congr 2
  push_cast; omega

/-- The digit loop, over the digits `ds` and up to the terminator `c`. -/
theorem wp_dl {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (c : Int) (hterm : Term c) (ds : List Nat) (hds : ∀ d ∈ ds, d < 10)
    (hc : PTree.get R.c le = some (.Vint (ir (cur c ds))))
    (hv : PTree.get R.v le = some (.Vlong (lr 0)))
    (hQ : ∀ le', PTree.get R.v le' = some (.Vlong (lr (val ds))) →
      (∀ k, k ≠ R.c → k ≠ R.v → k ≠ R.t75 → k ≠ R.t76 → PTree.get k le' = PTree.get k le) →
      Q.normal (getcTrI (consumed c ds [])) empty_env le' m) :
    Wp Statement.xi ge f (rdDL getc) Q empty_env le m := by
  unfold rdDL
  unfold Term at hterm
  let I := fun (n : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧ m' = m ∧
    ∃ pre rest, ds = pre ++ rest ∧ n = rest.length ∧ t = getcTrI (consumed c pre rest) ∧
      PTree.get R.c le' = some (.Vint (ir (cur c rest))) ∧
      PTree.get R.v le' = some (.Vlong (lr (val pre))) ∧
      ∀ k, k ≠ R.c → k ≠ R.v → k ≠ R.t75 → k ≠ R.t76 → PTree.get k le' = PTree.get k le
  refine wp_loop (I := I) (J := fun n t e' le' m' => 0 < n ∧ I (n - 1) t e' le' m') (n := ds.length) ?_ ?_
    ⟨rfl, rfl, [], ds, rfl, rfl, by simp [consumed, getcTrI, cur]; rfl, hc, hv, fun _ _ _ _ _ => rfl⟩
  · rintro n t e' le' m' ⟨rfl, rfl, pre, rest, hsplit, rfl, rfl, hc', hv', ho⟩
    cases rest with
    | nil =>
      have hc0 : -1 ≤ c := by omega
      have hc1 : c < 256 := by omega
      by_cases hlt : c < 48
      · rsx [hc', cur]
        apply wp_break
        simp only [E0_append, append_E0]
        rw [List.append_nil] at hsplit
        subst hsplit
        exact hQ _ (by rw [temps_gso _ _ (by decide)]; exact hv')
          fun k h1 h2 h3 h4 => by rw [temps_gso _ _ h3, ho k h1 h2 h3 h4]
      · have hgt : 57 < c := by omega
        rsx [hc', cur]
        apply wp_break
        simp only [E0_append, append_E0]
        rw [List.append_nil] at hsplit
        subst hsplit
        exact hQ _ (by rw [temps_gso _ _ (by decide)]; exact hv')
          fun k h1 h2 h3 h4 => by rw [temps_gso _ _ h3, ho k h1 h2 h3 h4]
    | cons d rest =>
      have hd : d < 10 := hds d (by rw [hsplit]; simp)
      rsx [hc', hv', cur]
      refine wp_getc S _ (cur c rest) ?_
      rsx [cur]
      refine ⟨by simp, rfl, rfl, pre ++ [d], rest, by rw [hsplit]; simp, by simp, ?_,
        by simp; cases rest <;> simp [cur], ?_, ?_⟩
      · simp only [E0_append, append_E0, ← consumed_step, getcTrI_append]
        rfl
      · simp (config := {decide := true}) only [temps_gso, temps_gss]
        rw [val_append_one]; exact congrArg (fun z => some (Vlong z)) (lr_digit _ _ hd)
      · intro k h1 h2 h3 h4
        simp only [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3, temps_gso _ _ h4]
        exact ho k h1 h2 h3 h4
  · rintro n t e' le' m' hJ
    apply wp_skip
    exact ⟨n - 1, by omega, by simpa using hJ.2⟩

/-- The sign, at a minus sign: read the next byte `b1`. -/
theorem wp_sign_neg {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (b1 : Nat) (hc : PTree.get R.c le = some (.Vint (ir 45)))
    (hQ : ∀ le' kv, PTree.get R.c le' = some (.Vint (ir b1)) → PTree.get R.k le' = some kv →
      Cfrontend.Cop.bool_val kv tint m = some true →
      (∀ k, k ≠ R.c → k ≠ R.k → k ≠ R.t72 → k ≠ R.t73 → PTree.get k le' = PTree.get k le) →
      Q.normal [getcEv b1] empty_env le' m) :
    Wp Statement.xi ge f (rdSign getc) Q empty_env le m := by
  unfold rdSign
  have hb256 : (45 : Nat) < 256 := by decide
  rsx [hc]
  refine wp_getc S _ b1 ?_
  rsx [cur]
  refine hQ _ _ (by simp) (by simp (config := {decide := true}) only [temps_gso, temps_gss]; rfl) rfl ?_
  intro k h1 h2 h3 h4
  simp only [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3, temps_gso _ _ h4]

/-- The sign, at a plus sign: read the next byte `b1`. -/
theorem wp_sign_plus {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (b1 : Nat) (hc : PTree.get R.c le = some (.Vint (ir 43)))
    (hQ : ∀ le' kv, PTree.get R.c le' = some (.Vint (ir b1)) → PTree.get R.k le' = some kv →
      Cfrontend.Cop.bool_val kv tint m = some false →
      (∀ k, k ≠ R.c → k ≠ R.k → k ≠ R.t72 → k ≠ R.t73 → PTree.get k le' = PTree.get k le) →
      Q.normal [getcEv b1] empty_env le' m) :
    Wp Statement.xi ge f (rdSign getc) Q empty_env le m := by
  unfold rdSign
  have hb256 : (43 : Nat) < 256 := by decide
  rsx [hc]
  refine wp_getc S _ b1 ?_
  rsx [cur]
  refine hQ _ _ (by simp) (by simp (config := {decide := true}) only [temps_gso, temps_gss]; rfl) rfl ?_
  intro k h1 h2 h3 h4
  simp only [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3, temps_gso _ _ h4]

/-- The sign, at a digit: nothing to do. -/
theorem wp_sign_pos {ge : genv} {getc : ident} {f : function} {Q : Post}
    {le : temp_env} {m : mem} (b : Nat) (hb : 48 ≤ b ∧ b ≤ 57) (hc : PTree.get R.c le = some (.Vint (ir b)))
    (hQ : ∀ le', (∀ k, k ≠ R.t73 → PTree.get k le' = PTree.get k le) → Q.normal E0 empty_env le' m) :
    Wp Statement.xi ge f (rdSign getc) Q empty_env le m := by
  unfold rdSign
  have hb256 : b < 256 := by omega
  rsx [hc]
  exact hQ _ fun k h => by simp [temps_gso _ _ h]

/-- The digit check, at a digit: `nv_fail` is not called. -/
theorem wp_chk {ge : genv} {fail : ident} {f : function} {Q : Post}
    {le : temp_env} {m : mem} (b : Nat) (hb : 48 ≤ b ∧ b ≤ 57) (hc : PTree.get R.c le = some (.Vint (ir b)))
    (hQ : ∀ le', (∀ k, k ≠ R.t74 → PTree.get k le' = PTree.get k le) → Q.normal E0 empty_env le' m) :
    Wp Statement.xi ge f (rdChk fail) Q empty_env le m := by
  unfold rdChk
  have hb256 : b < 256 := by omega
  rsx [hc]
  exact hQ _ fun k h => by simp [temps_gso _ _ h]

theorem free_empty' {ge : genv} (m : mem) : Mem.free_list m (blocks_of_env ge empty_env) = some m := rfl

theorem cast_ul_l (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vlong x) tulong tlong m = some (.Vlong x) := rfl

theorem cast_l_l (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vlong x) tlong tlong m = some (.Vlong x) := rfl

theorem sub_ul (ce : Cfrontend.Ctypes.composite_env) (x y : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Osub (.Vlong x) tulong (.Vlong y) tulong m =
      some (.Vlong (Lib.Integers.Int64.sub x y)) := rfl

/-- The return: `-v` or `v` as a `long`. -/
theorem wp_ret {ge : genv} {f : function} (hret : f.fn_return = tlong) {Q : Post}
    {le : temp_env} {m : mem} (neg : Bool) (kv : CompCert4Lean.Common.Values.val) (V : Nat)
    (hk : PTree.get R.k le = some kv) (hkv : Cfrontend.Cop.bool_val kv tint m = some neg)
    (hv : PTree.get R.v le = some (.Vlong (lr V)))
    (hQ : Q.ret E0 (.Vlong (lr (if neg then -(V : Int) else V))) m) :
    Wp Statement.xi ge f rdRet Q empty_env le m := by
  unfold rdRet
  rsx [hk, hkv]
  cases neg with
  | false =>
    rsx [hv]
    apply wp_return_some_eval
    simp only [Exec.evalExpr, hv, typeof, hret, cast_ul_l, cast_l_l, free_empty']
    simpa using hQ
  | true =>
    rsx [hv]
    apply wp_return_some_eval
    simp only [Exec.evalExpr, hv, typeof, hret, sub_ul, cast_ul_l, cast_l_l, free_empty']
    rw [show Lib.Integers.Int64.repr (zOfInt 0) = lr 0 from rfl, lrI_sub]
    simpa using hQ

theorem getcTrI_one (c : Int) : getcTrI [c] = [getcEvI c] := rfl

theorem cons_tail_snoc (b : Nat) (sp : List Nat) : nxt b sp :: (sp ++ [b]).tail = sp ++ [b] := by
  cases sp <;> rfl

theorem wp_read {ge : genv} {getc putc fail : ident} (S : ShimEnv ge getc putc) {f : function}
    (hret : f.fn_return = tlong) {Q : Post} {le : temp_env} {m : mem} (x : Int)
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) (w : List Int) (hw : Seg x w)
    (hQ : Q.ret (getcTrI w) (.Vlong (lr x)) m) :
    Wp Statement.xi ge f (readBody getc fail) Q empty_env le m := by
  obtain ⟨tok, c, rfl, -, ⟨sp, sg, ds, rfl, hsp, hsg, hdsne, hdsd, hx⟩, hterm⟩ := hw
  obtain ⟨D, rfl⟩ : ∃ D : List Nat, ds = D.map (48 + ·) := by
    refine ⟨ds.map (· - 48), ?_⟩
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have := hdsd ds[i] (List.getElem_mem _)
    unfold Statement.IsDigit at this
    simp only [List.getElem_map]; omega
  obtain ⟨d0, D', rfl⟩ : ∃ d0 D', D = d0 :: D' := by
    cases D with
    | nil => simp at hdsne
    | cons d0 D' => exact ⟨_, _, rfl⟩
  have hD : ∀ d ∈ d0 :: D', d < 10 := fun d hd => by
    have := hdsd (48 + d) (List.mem_map_of_mem hd); unfold Statement.IsDigit at this; omega
  rw [digitsValue_map] at hx
  obtain ⟨b, hb, hbs⟩ : ∃ b : Nat, (b = 43 ∨ b = 45 ∨ (48 ≤ b ∧ b ≤ 57)) ∧
      (sg ++ (d0 :: D').map (48 + ·)).head? = some b := by
    rcases hsg with rfl | rfl | rfl
    · exact ⟨48 + d0, by have := hD d0 (by simp); omega, rfl⟩
    · exact ⟨43, by omega, rfl⟩
    · exact ⟨45, by omega, rfl⟩
  rw [readBody]
  repeat rs
  unfold rdGetc0
  repeat rs
  refine wp_getc S _ (nxt b sp) ?_
  rsx [cur]
  refine wp_ws S sp b hsp hb (by simp) ?_
  intro le1 hc1 ho1
  rs
  have hk1 : PTree.get R.k le1 = some (.Vint (ir 0)) := by
    rw [ho1 _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) only [temps_gso, temps_gss]
  have hv1 : PTree.get R.v le1 = some (.Vlong (lr 0)) := by
    rw [ho1 _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) only [temps_gso, temps_gss]
  have key : ∀ t v, t = getcTrI ((sp ++ sg ++ (d0 :: D').map (48 + ·)).map
      (fun b : Nat => (b : Int)) ++ [c]) → v = lr x → Q.ret t (.Vlong v) m := by
    rintro _ _ rfl rfl; exact hQ
  have hd0 : d0 < 10 := hD d0 (by simp)
  rcases hsg with rfl | rfl | rfl
  · obtain rfl : b = 48 + d0 := by simpa using hbs.symm
    refine wp_sign_pos (48 + d0) (by omega) hc1 ?_
    intro le2 ho2
    rs
    have hc2 : PTree.get R.c le2 = some (.Vint (ir (48 + d0 : Nat))) := by
      rw [ho2 _ (by decide)]; exact hc1
    refine wp_chk (48 + d0) (by omega) hc2 ?_
    intro le3 ho3
    rs
    have hv3 : PTree.get R.v le3 = some (.Vlong (lr 0)) := by
      rw [ho3 _ (by decide), ho2 _ (by decide)]; exact hv1
    refine wp_dl S c hterm (d0 :: D') hD (by rw [ho3 _ (by decide)]; exact hc2) hv3 ?_
    intro le4 hv4 ho4
    have hk4 : PTree.get R.k le4 = some (.Vint (ir 0)) := by
      rw [ho4 _ (by decide) (by decide) (by decide) (by decide), ho3 _ (by decide), ho2 _ (by decide)]
      exact hk1
    refine wp_ret hret false _ _ hk4 rfl hv4 (key _ _ ?_ ?_)
    · simp only [E0_append, append_E0, consumed, cur, getcTr_eq, ← getcTrI_one, trace_append_assoc,
        ← getcTrI_append]
      congr 1
      cases sp <;> simp [nxt]
    · rw [hx]; simp
  · obtain rfl : b = 43 := by simpa using hbs.symm
    refine wp_sign_plus S (48 + d0) hc1 ?_
    intro le2 kv hc2 hk2 hkv ho2
    rs
    refine wp_chk (48 + d0) (by omega) hc2 ?_
    intro le3 ho3
    rs
    have hv3 : PTree.get R.v le3 = some (.Vlong (lr 0)) := by
      rw [ho3 _ (by decide), ho2 _ (by decide) (by decide) (by decide) (by decide)]; exact hv1
    refine wp_dl S c hterm (d0 :: D') hD (by rw [ho3 _ (by decide)]; exact hc2) hv3 ?_
    intro le4 hv4 ho4
    have hk4 : PTree.get R.k le4 = some kv := by
      rw [ho4 _ (by decide) (by decide) (by decide) (by decide), ho3 _ (by decide)]; exact hk2
    refine wp_ret hret false kv _ hk4 hkv hv4 (key _ _ ?_ ?_)
    · simp only [E0_append, append_E0, consumed, cur, getcTr_eq, ← getcTrI_one, trace_append_assoc,
        ← getcTrI_append]
      congr 1
      cases sp <;> simp [nxt]
    · rw [hx]; simp
  · obtain rfl : b = 45 := by simpa using hbs.symm
    refine wp_sign_neg S (48 + d0) hc1 ?_
    intro le2 kv hc2 hk2 hkv ho2
    rs
    refine wp_chk (48 + d0) (by omega) hc2 ?_
    intro le3 ho3
    rs
    have hv3 : PTree.get R.v le3 = some (.Vlong (lr 0)) := by
      rw [ho3 _ (by decide), ho2 _ (by decide) (by decide) (by decide) (by decide)]; exact hv1
    refine wp_dl S c hterm (d0 :: D') hD (by rw [ho3 _ (by decide)]; exact hc2) hv3 ?_
    intro le4 hv4 ho4
    have hk4 : PTree.get R.k le4 = some kv := by
      rw [ho4 _ (by decide) (by decide) (by decide) (by decide), ho3 _ (by decide)]; exact hk2
    refine wp_ret hret true kv _ hk4 hkv hv4 (key _ _ ?_ ?_)
    · simp only [E0_append, append_E0, consumed, cur, getcTr_eq, ← getcTrI_one, trace_append_assoc,
        ← getcTrI_append]
      congr 1
      cases sp <;> simp [nxt]
    · rw [hx]; simp

/-- `nv_read()` returning `x`, having read the values `w` (`Seg x w`). -/
def readSpecB (x : Int) (w : List Int) : FunSpec where
  pre args _ := args = []
  post _ m t v m' := t = getcTrI w ∧ v = .Vlong (lr x) ∧ m' = m

/-- `nv_read` meets `readSpecB x w`, for any `long` `x` and `Seg x w`, in a
program where its Clight is `readBody` over the shim's identifiers. -/
theorem read_satisfies {ge : genv} {getc putc fail : ident} (S : ShimEnv ge getc putc) {f : function}
    (hbody : f.fn_body = readBody getc fail) (hparams : f.fn_params = []) (hvars : f.fn_vars = [])
    (hret : f.fn_return = tlong) (hne : f ≠ Source.dense.fn.nextelement)
    (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) (w : List Int) (hw : Seg x w) :
    Satisfies Statement.xi ge (.Internal f) (readSpecB x w) := by
  refine satisfies_internal
    (Entry := fun _ m₀ e le m => e = empty_env ∧ le = create_undef_temps f.fn_temps ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne)
  · rintro args m rfl
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]; exact .nil _
    · rw [hparams]; intro a b ha; cases ha
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ rfl
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [hbody]
    exact wp_read S hret x hx1 hx2 w hw ⟨rfl, rfl, rfl⟩

end NautyVerified.Proofs.IO
