import NautyVerified.Proofs.IO.BlockOut
import NautyVerified.Logic.Wp
import NautyVerified.Logic.Simp
import NautyVerified.Exec.Cop
import NautyVerified.Proofs.Syntax
import NautyVerified.Source.Dense

/-!
# `nv_put`, `nv_put_ints` and `nv_flush` meet their specifications

The output functions of `c/harness/nv_io.c` over the shim's buffer
`nv_outbuf` and its block write `nv_syswrite`: `nv_put` meets `putSpecB`,
`nv_put_ints` meets `putIntsSpecB` and `nv_flush` meets `flushSpecB`
(`Block.lean`). The bodies are stated over the identifiers of the two shim
globals (`OutEnv`), which the dense and the sparse program may number
differently; their locals and temporaries are the same in both.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Statement (offsetOf longOf nvCap)

/-- `volatile unsigned char`, the type of `nv_outbuf`'s elements. -/
abbrev vuchar : Cfrontend.Ctypes.type := .Tint .I8 .Unsigned vattr

/-- The shim's `nv_syswrite` and `nv_outbuf` in the program `ge`: the external
function at its declared signature, and a public volatile global. -/
structure OutEnv (ge : genv) (sw ob : ident) where
  bSw : block
  bOb : block
  find_sw : Genv.find_symbol ge.genv_genv sw = some bSw
  funct_sw : Genv.find_funct_ptr ge.genv_genv bSw =
    some (.External (.EF_external Statement.nameSyswrite Statement.sigSyswrite)
      [tptr vuchar, tlong] .Tvoid cc_default)
  find_ob : Genv.find_symbol ge.genv_genv ob = some bOb
  public_ob : Genv.public_symbol ge.genv_genv ob = true
  volatile_ob : Genv.block_is_volatile ge.genv_genv bOb = true

namespace PutAux

/-! ## The shim calls -/

/-- `nv_syswrite(nv_outbuf, n)`. -/
def swSpec (ob : ident) (bOb : block) (n : Nat) : FunSpec where
  pre args _ := args = [.Vptr bOb Ptrofs.zero, .Vlong (lr n)]
  post _ m t v m' := (∃ r, t = [swEv ob n r]) ∧ m' = m ∧ v = .Vundef

theorem sw_satisfies {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) (n : Nat) :
    Satisfies Statement.xi ge
      (.External (.EF_external Statement.nameSyswrite Statement.sigSyswrite)
        [tptr vuchar, tlong] .Tvoid cc_default) (swSpec ob E.bOb n) :=
  satisfies_external fun args m hargs => by
    subst hargs
    refine ⟨[swEv ob n Lib.Integers.Int.zero], .Vundef, m, ?_, ⟨_, rfl⟩, rfl, rfl⟩
    show Statement.extSem _ _ _ _ _ _ _ _
    simp only [Statement.extSem]
    rw [ite_eq_right (by intro h; exact absurd h.1 nameSyswrite_ne_sysread), ite_eq_left (by constructor <;> first | rfl | trivial)]
    exact .intro _ m _ _ _ _ _ (.ev_match_ptr _ _ _ E.public_ob E.find_ob)

theorem intOfZ_div_pos (p q : Z) (hq : 0 < intOfZ q) :
    intOfZ (ZArith.BinInt.Z.div p q) = Int.ediv (intOfZ p) (intOfZ q) := by
  simp only [ZArith.BinInt.Z.div, intOfZ_zOfInt]
  change (if intOfZ q = 0 then 0 else if 0 < intOfZ q then Int.ediv (intOfZ p) (intOfZ q) else
        let d := -intOfZ q
        let q' := Int.ediv (intOfZ p) d
        let r := Int.emod (intOfZ p) d
        if r = 0 then -q' else -(q' + 1)) = _
  rw [ite_eq_right (by omega), ite_eq_left hq]

theorem intOfZ_mod_pos (p q : Z) (hq : 0 < intOfZ q) :
    intOfZ (ZArith.BinInt.Z.modulo p q) = Int.emod (intOfZ p) (intOfZ q) := by
  simp only [ZArith.BinInt.Z.modulo, intOfZ_zOfInt]
  change (if intOfZ q = 0 then intOfZ p else if 0 < intOfZ q then Int.emod (intOfZ p) (intOfZ q) else
        let d := -intOfZ q
        let r := Int.emod (intOfZ p) d
        if r = 0 then 0 else r - d) = _
  rw [ite_eq_right (by omega), ite_eq_left hq]

theorem zext8 {b : Nat} (hb : b < 256) : Lib.Integers.Int.zero_ext (zOfInt 8) (ir b) = ir b := by
  apply bv32_inj.1
  apply BitVec.eq_of_toNat_eq
  have h := Lib.Integers.Int.zero_ext_mod_proof_api (zOfInt 8) (ir b)
    ⟨by change (0 : Int) ≤ 8; omega, by change (8 : Int) < 32; omega⟩
  have h2 := congrArg intOfZ h
  have e1 : intOfZ (two_p (zOfInt 8)) = 256 := by decide
  rw [intOfZ_mod_pos _ _ (by rw [e1]; omega), e1] at h2
  simp only [intOfZ_Int_unsigned] at h2
  rw [toNat_ir (a := (b : Int)) (by omega) (by omega)] at h2
  rw [toNat_ir (by omega) (by omega)]
  simp only [Int.toNat_natCast] at h2 ⊢
  have : ((b : Int)).emod 256 = b := Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-! ## The Clight, in pieces -/

namespace PI
abbrev pos : ident := Source.dense.id.pos
abbrev x : ident := Source.dense.id.x
abbrev w : ident := Source.dense.id.w
abbrev t : ident := Source.dense.id.t
abbrev len : ident := Source.dense.id.len
abbrev i : ident := Source.dense.id.i
abbrev j : ident := Source.dense.id.j
abbrev n : ident := Source.dense.id.n
abbrev a : ident := Source.dense.id.a
abbrev tmp : ident := Proofs.idOf 703
end PI

/-- `nv_outbuf`. -/
abbrev obArr (ob : ident) : expr := .Evar ob (tarray vuchar 32768)

/-- `&nv_outbuf[k]`. -/
abbrev obAt (ob k : ident) : expr :=
  .Eaddrof (.Ederef (.Ebinop .Oadd (obArr ob) (.Etempvar k tint) (tptr vuchar)) vuchar) (tptr vuchar)

/-- `nv_outbuf[k] = a`. -/
abbrev vst (ob k : ident) (a : expr) : statement :=
  .Sbuiltin none (.EF_vstore .Mint8unsigned) [tptr vuchar, vuchar] [obAt ob k, a]

/-- `nv_syswrite(nv_outbuf, pos)`. -/
abbrev swCall (sw ob : ident) : statement :=
  .Scall none (.Evar sw (tfun [tptr vuchar, tlong] .Tvoid)) [obArr ob, .Etempvar PI.pos tint]

@[irreducible] def putFlush (sw ob : ident) : statement :=
  (.Ssequence
    .Sskip
    (.Sifthenelse (.Ebinop .Ogt (.Etempvar PI.pos tint) (.Ebinop .Osub (ci 32768 tint) (ci 24 tint) tint) tint)
      (.Ssequence
        (.Ssequence
          .Sskip
          (swCall sw ob))
        (.Ssequence
          .Sskip
          (.Sset PI.pos (ci 0 tint))))
      .Sskip))

@[irreducible] def putSign (ob : ident) : statement :=
  (.Ssequence
    .Sskip
    (.Sifthenelse (.Ebinop .Olt (.Etempvar PI.x tlong) (ci 0 tint) tint)
      (.Ssequence
        (.Ssequence
          .Sskip
          (vst ob PI.pos (ci 45 tint)))
        (.Ssequence
          (.Ssequence
            .Sskip
            (.Sset PI.pos (.Ebinop .Oadd (.Etempvar PI.pos tint) (ci 1 tint) tint)))
          (.Ssequence
            .Sskip
            (.Sset PI.w (.Ebinop .Osub (cl 0 tulong) (.Ecast (.Etempvar PI.x tlong) tulong) tulong)))))
      (.Ssequence
        .Sskip
        (.Sset PI.w (.Ecast (.Etempvar PI.x tlong) tulong)))))

abbrev putLen : statement :=
  (.Ssequence
    .Sskip
    (.Sset PI.len (ci 1 tint)))

abbrev putT : statement :=
  (.Ssequence
    .Sskip
    (.Sset PI.t (.Ecast (ci 10 tint) tulong)))

@[irreducible] def putCount : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sifthenelse (.Ebinop .Olt (.Etempvar PI.len tint) (ci 19 tint) tint)
            (.Ssequence
              .Sskip
              (.Sset PI.tmp (.Ecast (.Ebinop .Oge (.Etempvar PI.w tulong) (.Etempvar PI.t tulong) tint) tbool)))
            (.Sset PI.tmp (ci 0 tint))))
        (.Sifthenelse (.Etempvar PI.tmp tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sset PI.t (.Ebinop .Omul (.Etempvar PI.t tulong) (ci 10 tint) tulong)))
        (.Ssequence
          .Sskip
          (.Sset PI.len (.Ebinop .Oadd (.Etempvar PI.len tint) (ci 1 tint) tint)))))
    .Sskip)

abbrev putI : statement :=
  (.Ssequence
    .Sskip
    (.Sset PI.i (.Ebinop .Oadd (.Etempvar PI.pos tint) (.Etempvar PI.len tint) tint)))

@[irreducible] def putNl (ob : ident) : statement :=
  (.Ssequence
    .Sskip
    (vst ob PI.i (ci 10 tint)))

/-- `'0' + w % 10`, as an `unsigned char`. -/
abbrev digitE : expr :=
  .Ecast (.Ebinop .Oadd (ci 48 tint) (.Ebinop .Omod (.Etempvar PI.w tulong) (ci 10 tint) tulong) tulong) tuchar

@[irreducible] def putDigits (ob : ident) : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        .Sskip
        (.Sset PI.i (.Ebinop .Osub (.Etempvar PI.i tint) (ci 1 tint) tint)))
      (.Ssequence
        (.Ssequence
          .Sskip
          (vst ob PI.i digitE))
        (.Ssequence
          .Sskip
          (.Sset PI.w (.Ebinop .Odiv (.Etempvar PI.w tulong) (ci 10 tint) tulong)))))
    (.Ssequence
      .Sskip
      (.Sifthenelse (.Ebinop .Ogt (.Etempvar PI.i tint) (.Etempvar PI.pos tint) tint)
        .Sskip
        .Sbreak)))

/-- The body of `nv_put` and of `nv_put_ints`'s loop, up to `tail`. -/
def putCore (sw ob : ident) (tail : statement) : statement :=
  .Ssequence (putFlush sw ob) (.Ssequence (putSign ob) (.Ssequence putLen (.Ssequence putT
    (.Ssequence putCount (.Ssequence putI (.Ssequence (putNl ob) (.Ssequence (putDigits ob) tail)))))))

/-- `pos + len + 1`. -/
abbrev nextPos : expr :=
  .Ebinop .Oadd (.Ebinop .Oadd (.Etempvar PI.pos tint) (.Etempvar PI.len tint) tint) (ci 1 tint) tint

/-- `nv_put`'s Clight. -/
def putBody (sw ob : ident) : statement :=
  putCore sw ob (.Ssequence .Sskip (.Sreturn (some nextPos)))

/-- `nv_put_ints`'s loop body. -/
def putIntsStep (sw ob : ident) : statement :=
  (.Ssequence
    (.Ssequence
      .Sskip
      (.Sifthenelse (.Ebinop .Olt (.Etempvar PI.j tlong) (.Etempvar PI.n tlong) tint)
        .Sskip
        .Sbreak))
    (.Ssequence
      (.Ssequence
        .Sskip
        (.Sset PI.x (.Ecast (.Ederef (.Ebinop .Oadd (.Etempvar PI.a (tptr tint)) (.Etempvar PI.j tlong) (tptr tint)) tint) tlong)))
      (putCore sw ob (.Ssequence .Sskip (.Sset PI.pos nextPos)))))

/-- `nv_put_ints`'s Clight. -/
def putIntsBody (sw ob : ident) : statement :=
  (.Ssequence
    (.Ssequence
      (.Ssequence
        .Sskip
        (.Sset PI.j (.Ecast (ci 0 tint) tlong)))
      (.Sloop
        (putIntsStep sw ob)
        (.Ssequence
          .Sskip
          (.Sset PI.j (.Ebinop .Oadd (.Etempvar PI.j tlong) (ci 1 tint) tlong)))))
    (.Ssequence
      .Sskip
      (.Sreturn (some (.Etempvar PI.pos tint)))))

/-- `nv_flush`'s Clight. -/
def flushBody (sw ob : ident) : statement :=
  (.Ssequence
    .Sskip
    (.Sifthenelse (.Ebinop .Ogt (.Etempvar PI.pos tint) (ci 0 tint) tint)
      (.Ssequence
        .Sskip
        (swCall sw ob))
      .Sskip))

theorem dense_put_body :
    Source.dense.fn.nv_put.fn_body = putBody Source.dense.id.nv_syswrite Source.dense.id.nv_outbuf := by
  unfold putBody putCore putFlush putSign putCount putNl putDigits; rfl

theorem dense_put_ints_body :
    Source.dense.fn.nv_put_ints.fn_body =
      putIntsBody Source.dense.id.nv_syswrite Source.dense.id.nv_outbuf := by
  unfold putIntsBody putIntsStep putCore putFlush putSign putCount putNl putDigits; rfl

theorem dense_flush_body :
    Source.dense.fn.nv_flush.fn_body = flushBody Source.dense.id.nv_syswrite Source.dense.id.nv_outbuf :=
  rfl

/-! ## Evaluation -/

theorem after_after (Q : Post) (t1 t2 : trace) : (Q.after t1).after t2 = Q.after (t1 ++ t2) := by
  simp only [Post.after, trace_append_assoc]

theorem ir_lt' {a b : Int} (ha : InInt a) (hb : InInt b) :
    Lib.Integers.Int.lt (ir a) (ir b) = decide (a < b) := ir_lt ha hb

theorem cast_arr_ptr (b : block) (o : ptrofs) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vptr b o) (tarray vuchar 32768) (tptr vuchar) m = some (.Vptr b o) := rfl

theorem cast_i_l (n : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint n) tint tlong m = some (.Vlong (Cfrontend.Cop.cast_int_long .Signed n)) :=
  rfl

theorem lval_ob {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) :
    Exec.lvalOfVar ge empty_env ob (tarray vuchar 32768) = some (E.bOb, Ptrofs.zero, .Full) := by
  simp [Exec.lvalOfVar, empty_env, E.find_ob]

theorem eval_obArr {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) (le : temp_env) (m : mem) :
    Exec.evalExpr ge empty_env le m (obArr ob) = some (.Vptr E.bOb Ptrofs.zero) := by
  simp [Exec.evalExpr, Exec.lvalOfVar, empty_env, E.find_ob, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode]

/-- `nv_syswrite(nv_outbuf, pos)` with `pos = n`. -/
theorem wp_sw {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (n : Nat) (hn : n ≤ nvCap)
    (hpos : PTree.get PI.pos le = some (.Vint (ir n)))
    (hQ : ∀ r, Q.normal [swEv ob n r] empty_env le m) :
    Wp Statement.xi ge f (swCall sw ob) Q empty_env le m := by
  refine wp_call (vf := .Vptr E.bSw Ptrofs.zero) (targs := [tptr vuchar, tlong]) (tres := .Tvoid)
    (cc := cc_default) _ (swSpec ob E.bOb n) (sw_satisfies E n) rfl
    (by simp [Exec.evalExpr, Exec.lvalOfVar, empty_env, E.find_sw,
      Exec.derefLoc, Cfrontend.Ctypes.access_mode]) ?_
    (by simp [Genv.find_funct, E.funct_sw]) rfl rfl ?_
  · simp only [Exec.evalExprlist, eval_obArr E]
    simp only [Exec.evalExpr, hpos, typeof, cast_arr_ptr, cast_i_l,
      cast_int_long_ir (show InInt (n : Int) by unfold InInt nvCap at *; omega)]
  · rintro t' v m' ⟨⟨r, rfl⟩, rfl, rfl⟩
    exact hQ r

/-- The test `pos > NV_CAP - 24` and the flush. -/
theorem wp_putFlush {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (P : List Nat) (hP : P.length ≤ putMax)
    (hpos : PTree.get PI.pos le = some (.Vint (ir P.length)))
    (hQ : ∀ t le' (F B : List Nat), Wrote ob t P F (· < B.length) (fun i => B[i]!) → F ++ B = P →
      B.length ≤ 32744 → PTree.get PI.pos le' = some (.Vint (ir B.length)) →
      (∀ k, k ≠ PI.pos → PTree.get k le' = PTree.get k le) → Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (putFlush sw ob) Q empty_env le m := by
  unfold putFlush
  have hPm : P.length ≤ 32765 := hP
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_if_eval
  simp only [Exec.evalExpr, hpos, typeof, Exec.sub_ii, Exec.gt_ii, ir_sub,
    ir_lt' (show InInt (32768 - 24) by unfold InInt; omega) (show InInt (P.length : Int) by unfold InInt; omega),
    Exec.bool_of_bool]
  by_cases hc : (32768 - 24 : Int) < P.length
  · simp only [decide_eq_true hc, ↓reduceIte]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    refine wp_sw E P.length (by unfold putMax nvCap at *; omega) hpos fun r => ?_
    simp only [Post.after]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, Post.after, E0_append, append_E0]
    refine hQ _ _ P [] ((Wrote.flush ob (by unfold putMax nvCap at *; omega) r (fun _ => 0)).mono
      (fun i h => absurd h (Nat.not_lt_zero i))) (by simp) (by simp) (by simp) ?_
    · intro k hk; rw [temps_gso _ _ hk]
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    apply wp_skip
    simp only [Post.after, E0_append, append_E0]
    exact hQ [] le [] P (Wrote.start ob P) (by simp) (by omega) hpos (fun _ _ => rfl)

theorem offset_at {ce : Cfrontend.Ctypes.composite_env} {p : Nat} (hp : p < 32768) :
    offsetOf (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ce vuchar))
      (Ptrofs.of_ints (ir p)))) = p := by
  unfold offsetOf
  rw [addr_elem Ptrofs.zero (Cfrontend.Ctypes.sizeof ce vuchar) .Mint8unsigned (base := 0) rfl rfl (by omega)
    (by rw [show csize .Mint8unsigned = 1 from rfl]; omega)]
  rw [elemOfs, intOfZ_zOfInt, show csize .Mint8unsigned = 1 from rfl]
  omega

theorem load_result_byte {b : Nat} (hb : b < 256) :
    Val.load_result .Mint8unsigned (.Vint (ir b)) = .Vint (ir b) := by
  show (Common.Values.val.Vint (Lib.Integers.Int.zero_ext (zOfInt 8) (ir b))) = _
  rw [zext8 hb]

/-- `nv_outbuf[k] = a` for `k` holding `p` and `a` the byte `b`. -/
theorem wp_vst {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (k : ident) (p : Nat) (hp : p < 32768)
    (hk : PTree.get k le = some (.Vint (ir p))) (a : expr) (b : Nat) (hb : b < 256) (v : Common.Values.val)
    (ha : Exec.evalExpr ge empty_env le m a = some v)
    (hc : Cfrontend.Cop.sem_cast v (typeof a) vuchar m = some (.Vint (ir b)))
    (hQ : ∀ o, offsetOf o = p →
      Q.normal [.Event_vstore .Mint8unsigned ob o (.EVint (ir b))] empty_env le m) :
    Wp Statement.xi ge f (vst ob k a) Q empty_env le m := by
  refine wp_builtin (vargs := [.Vptr E.bOb (Ptrofs.add Ptrofs.zero (Ptrofs.mul
      (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv vuchar)) (Ptrofs.of_ints (ir p)))),
      .Vint (ir b)]) (vres := .Vundef) (m' := m) ?_ ?_ (hQ _ (offset_at (ce := ge.genv_cenv) hp))
  · simp only [Exec.evalExprlist, ha, hc]
    simp only [Exec.evalExpr, Exec.evalLvalue, lval_ob E, hk, typeof, Exec.add_ai, Exec.cast_pp,
      Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · refine .volatile_store_sem_intro _ _ _ _ _ _ (.volatile_store_vol _ _ _ _ ob (.EVint (ir b)) _
      E.volatile_ob E.find_ob ?_)
    rw [load_result_byte hb]
    exact .ev_match_int _

theorem lt_l_i (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (y : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Olt (.Vlong x) tlong (.Vint y) tint m =
      some (Val.of_bool (Lib.Integers.Int64.lt x (Cfrontend.Cop.cast_int_long .Signed y))) := rfl

theorem lt0_lr {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) :
    Lib.Integers.Int64.lt (lr a) (Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 0))) =
      decide (a < 0) := by
  rw [cast_int_long_ir (by unfold InInt; omega)]
  show WordCore.lt _ _ = _
  rw [toBV_lt (by decide)]
  apply decide_eq_decide.2
  have e : ∀ b : Int, -2 ^ 63 ≤ b → b < 2 ^ 63 → (bv64 (lr b)).toInt = b := fun b h1 h2 => by
    rw [bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  have := e a h1 h2
  have h0 := e 0 (by decide) (by decide)
  change (bv64 (lr a)).toInt < (bv64 (lr 0)).toInt ↔ _
  rw [this, h0]

theorem cast_l_ul (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vlong x) tlong tulong m = some (.Vlong x) := rfl

theorem sub_ul (ce : Cfrontend.Ctypes.composite_env) (x y : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Osub (.Vlong x) tulong (.Vlong y) tulong m =
      some (.Vlong (Lib.Integers.Int64.sub x y)) := rfl

theorem lrI_sub (a b : Int) : Lib.Integers.Int64.sub (lr a) (lr b) = lr (a - b) := by
  apply bv64_inj.1
  simp only [bv64_sub, bv64_repr, intOfZ_zOfInt, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem getD_append_left {A C : List Nat} {i : Nat} (h : i < A.length) : (A ++ C)[i]! = A[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {A C : List Nat} {i : Nat} (h : A.length ≤ i) :
    (A ++ C)[i]! = C[i - A.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

/-- The sign: `-` if `x < 0`, nothing otherwise. -/
def sgn (x : Int) : List Nat := if x < 0 then [45] else []

/-- The sign, and `w = |x|`. -/
theorem wp_putSign {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    {t0 : trace} {P F : List Nat} (Bf : List Nat) (hB : Bf.length ≤ 32744)
    (hW : Wrote ob t0 P F (· < Bf.length) (fun i => Bf[i]!))
    (hpos : PTree.get PI.pos le = some (.Vint (ir Bf.length)))
    (hxv : PTree.get PI.x le = some (.Vlong (lr x)))
    (hQ : ∀ t le', Wrote ob (t0 ++ t) P F (· < (Bf ++ sgn x).length) (fun i => (Bf ++ sgn x)[i]!) →
      PTree.get PI.pos le' = some (.Vint (ir (Bf ++ sgn x).length)) →
      PTree.get PI.w le' = some (.Vlong (lr x.natAbs)) →
      (∀ k, k ≠ PI.pos → k ≠ PI.w → PTree.get k le' = PTree.get k le) →
      Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (putSign ob) Q empty_env le m := by
  unfold putSign
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_if_eval
  simp only [Exec.evalExpr, hxv, typeof, lt_l_i, lt0_lr hx1 hx2, Exec.bool_of_bool]
  by_cases hneg : x < 0
  · simp only [decide_eq_true hneg, ↓reduceIte]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    refine wp_vst E PI.pos Bf.length (by omega) hpos (ci 45 tint) 45 (by decide) _ rfl
      (by simp only [typeof, Exec.cast_i_uc]
          exact congrArg (fun z => some (Common.Values.val.Vint z)) (zext8 (b := 45) (by decide)))
      fun o ho => ?_
    simp only [Post.after]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hpos, typeof, Exec.add_ii, ir_add, Post.after]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show PI.x ≠ PI.pos by decide), hxv, typeof, cast_l_ul,
      sub_ul, Post.after, E0_append, append_E0]
    have hsg : sgn x = [45] := by simp [sgn, hneg]
    refine hQ _ _ ?_ ?_ ?_ ?_
    · have := (hW.store ho (by unfold nvCap; omega) (show 45 < 256 by decide))
      refine (this.mono fun i hi => ?_)
      rw [hsg] at hi ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hij : i = Bf.length
      · subst hij
        refine ⟨.inr rfl, ?_⟩
        rw [ite_eq_left rfl, getD_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · refine ⟨.inl (by omega), ?_⟩
        rw [ite_eq_right hij, getD_append_left (by omega)]
    · rw [temps_gso _ _ (by decide), temps_gss, hsg]
      simp only [List.length_append, List.length_singleton]
      congr 3
    · rw [temps_gss, show Lib.Integers.Int64.repr (zOfInt 0) = lr 0 from rfl, lrI_sub]
      congr 3; omega
    · intro k h1 h2
      rw [temps_gso _ _ h2, temps_gso _ _ h1]
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hxv, typeof, cast_l_ul, Post.after, E0_append, append_E0]
    have hsg : sgn x = [] := by simp [sgn, hneg]
    refine hQ _ _ ?_ ?_ ?_ ?_
    · rw [hsg, List.append_nil]; simpa using hW
    · rw [temps_gso _ _ (by decide), hsg, List.append_nil, hpos]
    · rw [temps_gss]; congr 3; omega
    · intro k _ h2
      rw [temps_gso _ _ h2]

theorem lrI_mul (a b : Int) : Lib.Integers.Int64.mul (lr a) (lr b) = lr (a * b) := by
  apply bv64_inj.1
  simp only [bv64_mul, bv64_repr, intOfZ_zOfInt, ← BitVec.ofInt_mul]

theorem lrI_add (a b : Int) : Lib.Integers.Int64.add (lr a) (lr b) = lr (a + b) := by
  apply bv64_inj.1
  simp only [bv64_add, bv64_repr, intOfZ_zOfInt, ← BitVec.ofInt_add]

theorem toNat_lrN {a : Nat} (h : a < 2 ^ 64) : (bv64 (lr a)).toNat = a := by
  rw [bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega

theorem c10 : Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 10)) = lr ((10 : Nat) : Int) :=
  cast_int_long_ir (by unfold InInt; omega)

theorem ge_ul (ce : Cfrontend.Ctypes.composite_env) (x y : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Oge (.Vlong x) tulong (.Vlong y) tulong m =
      some (Val.of_bool (!Lib.Integers.Int64.ltu x y)) := rfl

theorem mul_ul_i (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (n : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Omul (.Vlong x) tulong (.Vint n) tint m =
      some (.Vlong (Lib.Integers.Int64.mul x (Cfrontend.Cop.cast_int_long .Signed n))) := rfl

theorem cast_i_ul (n : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint n) tint tulong m = some (.Vlong (Cfrontend.Cop.cast_int_long .Signed n)) :=
  rfl

theorem ltu_lr {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Lib.Integers.Int64.ltu (lr a) (lr b) = decide (a < b) := by
  rw [bv64_ltu, toNat_lrN ha, toNat_lrN hb]

theorem tbool_true (m : mem) :
    Cfrontend.Cop.sem_cast (Val.of_bool true) tint tbool m = some (.Vint Lib.Integers.Int.one) := rfl

theorem tbool_false (m : mem) :
    Cfrontend.Cop.sem_cast (Val.of_bool false) tint tbool m = some (.Vint Lib.Integers.Int.zero) := rfl

theorem bool_one (m : mem) : Cfrontend.Cop.bool_val (.Vint Lib.Integers.Int.one) tint m = some true := rfl

theorem bool_zero (m : mem) : Cfrontend.Cop.bool_val (.Vint Lib.Integers.Int.zero) tint m = some false := rfl

theorem bool_ci0 (m : mem) :
    Cfrontend.Cop.bool_val (.Vint (Lib.Integers.Int.repr (zOfInt 0))) tint m = some false := rfl

theorem lsb_length_le {n : Nat} (hn : n ≤ 2 ^ 63) : (lsb n).length ≤ 19 :=
  length_lsb_le n 19 (by decide) (by omega)

/-- For `j ≥ 1`, `w ≥ 10^j` exactly while `j` is below the number of digits. -/
theorem ge_pow_iff {N j : Nat} (hj : 0 < j) : 10 ^ j ≤ N ↔ j < (lsb N).length := by
  have h := div_pow_eq_zero N j hj
  have h2 : N / 10 ^ j = 0 ↔ N < 10 ^ j := Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))
  constructor
  · intro h1
    rcases Nat.lt_or_ge j (lsb N).length with h3 | h3
    · exact h3
    · have := h2.1 (h.2 h3); omega
  · intro h1
    rcases Nat.lt_or_ge N (10 ^ j) with h3 | h3
    · have := h.1 (h2.2 h3); omega
    · exact h3

/-- The count loop: `len` becomes the number of digits of `w`. -/
theorem wp_putCount {ge : genv} {f : function} {Q : Post} {le : temp_env} {m : mem} (N : Nat)
    (hN : N ≤ 2 ^ 63)
    (hw : PTree.get PI.w le = some (.Vlong (lr N))) (hl : PTree.get PI.len le = some (.Vint (ir 1)))
    (ht : PTree.get PI.t le = some (.Vlong (lr 10)))
    (hQ : ∀ le', PTree.get PI.len le' = some (.Vint (ir (lsb N).length)) →
      (∀ k, k ≠ PI.len → k ≠ PI.t → k ≠ PI.tmp → PTree.get k le' = PTree.get k le) →
      Q.normal E0 empty_env le' m) :
    Wp Statement.xi ge f putCount Q empty_env le m := by
  unfold putCount
  let L := (lsb N).length
  have hL : 0 < L := length_lsb_pos N
  have hL19 : L ≤ 19 := lsb_length_le hN
  have hpow : ∀ j, j ≤ 19 → 10 ^ j < 2 ^ 64 := fun j hj =>
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj) (by decide)
  let I := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e' = empty_env ∧
    m' = m ∧ ∃ j, 1 ≤ j ∧ j ≤ L ∧ r = L - j ∧ PTree.get PI.len le' = some (.Vint (ir j)) ∧
      PTree.get PI.t le' = some (.Vlong (lr (10 ^ j : Nat))) ∧
      (∀ k, k ≠ PI.len → k ≠ PI.t → k ≠ PI.tmp → PTree.get k le' = PTree.get k le)
  refine wp_loop (I := I) (J := fun r t e' le' m' => ∃ r', r' < r ∧ I r' t e' le' m') (n := L - 1) ?_ ?_
    ⟨rfl, rfl, rfl, 1, Nat.le_refl _, hL, rfl, hl, by simpa using ht, fun _ _ _ _ => rfl⟩
  · rintro r t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hjL, rfl, hl', ht', ho⟩
    have hw' : PTree.get PI.w le' = some (.Vlong (lr N)) := by rw [ho _ (by decide) (by decide) (by decide), hw]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_if_eval
    simp only [Exec.evalExpr, hl', typeof, Exec.lt_ii, ir_lt' (show InInt (j : Int) by unfold InInt; omega)
      (show InInt 19 by unfold InInt; omega), Exec.bool_of_bool]
    by_cases hlt : j < L
    · have hge : 10 ^ j ≤ N := (ge_pow_iff (by omega)).2 hlt
      simp only [show (j : Int) < 19 by omega, decide_true, ↓reduceIte]
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, hw', ht', typeof, ge_ul, ltu_lr (show N < 2 ^ 64 by omega) (hpow j (by omega)),
        show ¬ N < 10 ^ j by omega, decide_false, Bool.not_false, tbool_true, Post.after, E0_append]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_one, ↓reduceIte]
      apply wp_skip
      simp only [Post.after, E0_append]
      apply wp_seq; simp only [seqPost]
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gso _ _ (show PI.t ≠ PI.tmp by decide), ht', typeof, mul_ul_i, c10,
        lrI_mul, Post.after, E0_append]
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gso _ _ (show PI.len ≠ PI.t by decide),
        temps_gso _ _ (show PI.len ≠ PI.tmp by decide), hl', typeof, Exec.add_ii, ir_add, Post.after,
        E0_append]
      refine ⟨L - (j + 1), by omega, rfl, rfl, rfl, j + 1, by omega, by omega, rfl, ?_, ?_, ?_⟩
      · rw [temps_gss]; congr 3
      · rw [temps_gso _ _ (by decide), temps_gss]; congr 3
      · intro k h1 h2 h3
        rw [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3]
        exact ho k h1 h2 h3
    · have hjL' : j = L := by omega
      have hng : ¬ 10 ^ j ≤ N := fun h => hlt ((ge_pow_iff (by omega)).1 h)
      by_cases h19 : j < 19
      · simp only [show (j : Int) < 19 by omega, decide_true, ↓reduceIte]
        apply wp_seq; simp only [seqPost]
        apply wp_skip
        apply wp_set_eval
        simp only [Exec.evalExpr, hw', ht', typeof, ge_ul, ltu_lr (show N < 2 ^ 64 by omega) (hpow j (by omega)),
          show N < 10 ^ j by omega, decide_true, Bool.not_true, tbool_false, Post.after, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_zero, Bool.false_eq_true, ↓reduceIte]
        apply wp_break
        simp only [Post.after, E0_append]
        refine hQ _ ?_ ?_
        · rw [temps_gso _ _ (by decide), hl', hjL']
        · intro k h1 h2 h3
          rw [temps_gso _ _ h3]
          exact ho k h1 h2 h3
      · simp only [show ¬ (j : Int) < 19 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply wp_set_eval
        simp only [Exec.evalExpr, Post.after, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_ci0, Bool.false_eq_true, ↓reduceIte]
        apply wp_break
        simp only [Post.after, E0_append]
        refine hQ _ ?_ ?_
        · rw [temps_gso _ _ (by decide), hl', hjL']
        · intro k h1 h2 h3
          rw [temps_gso _ _ h3]
          exact ho k h1 h2 h3
  · rintro r t e' le' m' ⟨r', hr', hI⟩
    apply wp_skip
    exact ⟨r', hr', by simpa using hI⟩

theorem divu_lr {a b : Nat} (ha : a < 2 ^ 64) (hb : 0 < b) (hb2 : b < 2 ^ 64) :
    Lib.Integers.Int64.divu (lr a) (lr b) = lr ((a / b : Nat) : Int) := by
  apply bv64_inj.1
  show bv64 (Lib.Integers.Int64.repr (ZArith.BinInt.Z.div (Lib.Integers.Int64.unsigned (lr a))
    (Lib.Integers.Int64.unsigned (lr b)))) = _
  rw [bv64_repr, intOfZ_div_pos _ _ (by rw [intOfZ_Int64_unsigned, toNat_lrN hb2]; omega),
    intOfZ_Int64_unsigned, intOfZ_Int64_unsigned, toNat_lrN ha, toNat_lrN hb2, bv64_repr, intOfZ_zOfInt]
  rfl

theorem modu_lr {a b : Nat} (ha : a < 2 ^ 64) (hb : 0 < b) (hb2 : b < 2 ^ 64) :
    Lib.Integers.Int64.modu (lr a) (lr b) = lr ((a % b : Nat) : Int) := by
  apply bv64_inj.1
  show bv64 (Lib.Integers.Int64.repr (ZArith.BinInt.Z.modulo (Lib.Integers.Int64.unsigned (lr a))
    (Lib.Integers.Int64.unsigned (lr b)))) = _
  rw [bv64_repr, intOfZ_mod_pos _ _ (by rw [intOfZ_Int64_unsigned, toNat_lrN hb2]; omega),
    intOfZ_Int64_unsigned, intOfZ_Int64_unsigned, toNat_lrN ha, toNat_lrN hb2, bv64_repr, intOfZ_zOfInt]
  rfl

theorem mod10_ul (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Omod (.Vlong x) tulong (.Vint (Lib.Integers.Int.repr (zOfInt 10))) tint m =
      some (.Vlong (Lib.Integers.Int64.modu x (lr ((10 : Nat) : Int)))) := by
  rw [← c10]; rfl

theorem div10_ul (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Odiv (.Vlong x) tulong (.Vint (Lib.Integers.Int.repr (zOfInt 10))) tint m =
      some (.Vlong (Lib.Integers.Int64.divu x (lr ((10 : Nat) : Int)))) := by
  rw [← c10]; rfl

theorem add48_ul (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Oadd (.Vint (Lib.Integers.Int.repr (zOfInt 48))) tint (.Vlong x) tulong m =
      some (.Vlong (Lib.Integers.Int64.add (lr ((48 : Nat) : Int)) x)) := by
  rw [show lr ((48 : Nat) : Int) = Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 48)) from
    (cast_int_long_ir (by unfold InInt; omega)).symm]; rfl

theorem cast_ul_uc (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vlong x) tulong tuchar m =
      some (.Vint (Lib.Integers.Int.zero_ext (zOfInt 8) (Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned x)))) :=
  rfl

theorem cast_uc_vuc (n : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint n) tuchar vuchar m = some (.Vint (Lib.Integers.Int.zero_ext (zOfInt 8) n)) :=
  rfl

theorem unsigned_lr {a : Nat} (ha : a < 2 ^ 64) : Lib.Integers.Int64.unsigned (lr a) = zOfInt a := by
  apply intOfZ_injective; rw [intOfZ_Int64_unsigned, toNat_lrN ha, intOfZ_zOfInt]

theorem lrN_add (a b : Nat) : Lib.Integers.Int64.add (lr a) (lr b) = lr ((a + b : Nat) : Int) := by
  rw [lrI_add]; push_cast; rfl

/-- `'0' + w % 10`, for `w` holding `V`. -/
theorem eval_digit {ge : genv} {le : temp_env} {m : mem} {V : Nat} (hV : V < 2 ^ 64)
    (hw : PTree.get PI.w le = some (.Vlong (lr V))) :
    Exec.evalExpr ge empty_env le m digitE =
      some (.Vint (Lib.Integers.Int.zero_ext (zOfInt 8) (ir (48 + V % 10 : Nat)))) := by
  have hd : V % 10 < 10 := Nat.mod_lt _ (by decide)
  simp only [Exec.evalExpr, hw, typeof, mod10_ul, modu_lr (b := 10) hV (by decide) (by decide), add48_ul,
    lrN_add, cast_ul_uc, unsigned_lr (show 48 + V % 10 < 2 ^ 64 by omega)]

theorem cast_digit {V : Nat} (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint (Lib.Integers.Int.zero_ext (zOfInt 8) (ir (48 + V % 10 : Nat))))
      (typeof digitE) vuchar m = some (.Vint (ir (48 + V % 10 : Nat))) := by
  have hd : V % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [show typeof digitE = tuchar from rfl, cast_uc_vuc, zext8 (by omega), zext8 (by omega)]

/-- The pending bytes after `nv_put` stores the digits of `N` after `B`. -/
def lineT (B : List Nat) (N : Nat) : List Nat := B ++ (dig N).map (48 + ·) ++ [10]

theorem length_dig (N : Nat) : (dig N).length = (lsb N).length := by
  rw [dig_eq_reverse_lsb, List.length_reverse]

theorem length_lineT (B : List Nat) (N : Nat) : (lineT B N).length = B.length + (lsb N).length + 1 := by
  simp [lineT, length_dig]; omega

theorem lineT_lt {B : List Nat} {N q : Nat} (h : q < B.length) : (lineT B N)[q]! = B[q]! := by
  rw [lineT, List.append_assoc, getD_append_left h]

theorem lineT_nl (B : List Nat) (N : Nat) : (lineT B N)[B.length + (lsb N).length]! = 10 := by
  rw [lineT, getD_append_right (by simp [length_dig])]
  simp [length_dig]

theorem lineT_digit (B : List Nat) {N k : Nat} (hk : k < (lsb N).length) :
    (lineT B N)[B.length + (lsb N).length - 1 - k]! = 48 + N / 10 ^ k % 10 := by
  rw [lineT, List.append_assoc, getD_append_right (by omega),
    getD_append_left (by simp [length_dig]; omega)]
  have hl : (lsb N).length - 1 - k < ((dig N).map (48 + ·)).length := by simp [length_dig]; omega
  rw [show B.length + (lsb N).length - 1 - k - B.length = (lsb N).length - 1 - k by omega,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, List.getElem_map]
  congr 1
  simp only [dig_eq_reverse_lsb, List.getElem_reverse]
  rw [lsb_get N _ (by omega)]
  congr 3
  omega

theorem lineT_le (B : List Nat) (N : Nat) (hB : ∀ c ∈ B, c < 256) : ∀ c ∈ lineT B N, c < 256 := by
  intro c hc
  simp only [lineT, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with (hc | ⟨d, hd, rfl⟩) | rfl
  · exact hB c hc
  · have := dig_lt N d hd; omega
  · decide

theorem sub_ii' (ce : Cfrontend.Ctypes.composite_env) (x y : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Osub (.Vint x) tint (.Vint y) tint m =
      some (.Vint (Lib.Integers.Int.sub x y)) := rfl

/-- The digit loop: the digits of `N` from the last, before the newline at `B.length + L`. -/
theorem wp_putDigits {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {t0 : trace} {P F : List Nat} (B : List Nat) (N : Nat)
    (hN : N ≤ 2 ^ 63) (hB : B.length ≤ 32745)
    (hW : Wrote ob t0 P F (fun q => q < B.length ∨ q = B.length + (lsb N).length)
      (fun q => (lineT B N)[q]!))
    (hi : PTree.get PI.i le = some (.Vint (ir (B.length + (lsb N).length : Nat))))
    (hpos : PTree.get PI.pos le = some (.Vint (ir B.length)))
    (hw : PTree.get PI.w le = some (.Vlong (lr N)))
    (hQ : ∀ t le', Wrote ob (t0 ++ t) P F (· < (lineT B N).length) (fun q => (lineT B N)[q]!) →
      (∀ k, k ≠ PI.i → k ≠ PI.w → PTree.get k le' = PTree.get k le) →
      Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (putDigits ob) Q empty_env le m := by
  unfold putDigits
  let L := (lsb N).length
  let p0 := B.length
  have hL : 0 < L := length_lsb_pos N
  have hL19 : L ≤ 19 := lsb_length_le hN
  let K := fun (k q : Nat) => q < p0 ∨ (p0 + L - k ≤ q ∧ q ≤ p0 + L)
  let I := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
    m' = m ∧ ∃ k, k < L ∧ r = L - k ∧ PTree.get PI.i le' = some (.Vint (ir (p0 + L - k : Nat))) ∧
      PTree.get PI.w le' = some (.Vlong (lr (N / 10 ^ k : Nat))) ∧
      Wrote ob (t0 ++ t) P F (K k) (fun q => (lineT B N)[q]!) ∧
      (∀ k', k' ≠ PI.i → k' ≠ PI.w → PTree.get k' le' = PTree.get k' le)
  let J := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
    m' = m ∧ ∃ k, k < L ∧ r = L - k ∧ PTree.get PI.i le' = some (.Vint (ir (p0 + L - (k + 1) : Nat))) ∧
      PTree.get PI.w le' = some (.Vlong (lr (N / 10 ^ (k + 1) : Nat))) ∧
      Wrote ob (t0 ++ t) P F (K (k + 1)) (fun q => (lineT B N)[q]!) ∧
      (∀ k', k' ≠ PI.i → k' ≠ PI.w → PTree.get k' le' = PTree.get k' le)
  have hpow : ∀ k, N / 10 ^ k < 2 ^ 64 := fun k => by
    have := Nat.div_le_self N (10 ^ k); omega
  refine wp_loop (I := I) (J := J) (n := L) ?_ ?_
    ⟨rfl, rfl, 0, hL, rfl, by simpa using hi, by simpa using hw,
      (by rw [append_E0]; exact hW.mono fun q hq => ⟨by omega, rfl⟩), fun _ _ _ => rfl⟩
  · rintro r t e' le' m' ⟨rfl, rfl, k, hk, rfl, hi', hw', hW', ho⟩
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hi', typeof, sub_ii', ir_sub, Post.after, E0_append]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    have hq : ((p0 + L - k : Nat) : Int) - 1 = ((p0 + L - 1 - k : Nat) : Int) := by omega
    rw [hq]
    have hw'' : PTree.get PI.w (PTree.set PI.i (.Vint (ir (p0 + L - 1 - k : Nat))) le') =
        some (.Vlong (lr (N / 10 ^ k : Nat))) := by rw [temps_gso _ _ (by decide), hw']
    refine wp_vst E PI.i (p0 + L - 1 - k) (by omega) (temps_gss _ _ _) digitE
      (48 + N / 10 ^ k % 10) (by have := Nat.mod_lt (N / 10 ^ k) (show 10 > 0 by decide); omega) _
      (eval_digit (hpow k) hw'') (cast_digit _) fun o ho' => ?_
    simp only [Post.after]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hw'', typeof, div10_ul, divu_lr (hpow k) (show 0 < 10 by decide)
      (show 10 < 2 ^ 64 by decide), Post.after, E0_append, append_E0]
    refine ⟨rfl, rfl, k, hk, rfl, ?_, ?_, ?_, ?_⟩
    · rw [temps_gso _ _ (by decide), temps_gss]; congr 4; omega
    · rw [temps_gss, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    · rw [← trace_append_assoc]
      refine (hW'.store ho' (by unfold nvCap; omega)
        (by have := Nat.mod_lt (N / 10 ^ k) (show 10 > 0 by decide); omega)).mono fun q hq => ?_
      by_cases hqe : q = p0 + L - 1 - k
      · subst hqe
        refine ⟨.inr rfl, ?_⟩
        rw [ite_eq_left rfl, lineT_digit B hk]
      · refine ⟨.inl (by simp only [K] at hq ⊢; omega), ?_⟩
        rw [ite_eq_right hqe]
    · intro k' h1 h2
      rw [temps_gso _ _ h2, temps_gso _ _ h1]
      exact ho k' h1 h2
  · rintro r t e' le' m' ⟨rfl, rfl, k, hk, rfl, hi', hw', hW', ho⟩
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_if_eval
    have hpos' : PTree.get PI.pos le' = some (.Vint (ir B.length)) := by
      rw [ho PI.pos (by decide) (by decide), hpos]
    simp only [Exec.evalExpr, hi', hpos', typeof, Exec.gt_ii,
      ir_lt' (show InInt (B.length : Int) by unfold InInt; omega)
        (show InInt ((p0 + L - (k + 1) : Nat) : Int) by unfold InInt; omega), Exec.bool_of_bool,
      Post.after, E0_append]
    by_cases hc : k + 1 < L
    · simp only [show (B.length : Int) < ((p0 + L - (k + 1) : Nat) : Int) by omega, decide_true, ↓reduceIte]
      apply wp_skip
      exact ⟨L - (k + 1), by omega, rfl, rfl, k + 1, hc, rfl, hi', hw', by simpa using hW', ho⟩
    · simp only [show ¬ (B.length : Int) < ((p0 + L - (k + 1) : Nat) : Int) by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      apply wp_break
      refine hQ _ le' ?_ ?_
      · rw [append_E0]
        refine hW'.mono fun q hq => ⟨?_, rfl⟩
        rw [length_lineT] at hq
        simp only [K]; omega
      · exact ho

theorem after_after_list (Q : Post) (t1 : trace) (l : List event) :
    (Q.after t1).after l = Q.after (t1 ++ (show trace from l)) := after_after Q t1 l

theorem after_E0 (Q : Post) : Q.after E0 = Q := by
  cases Q; simp only [Post.after, E0_append]

theorem lineT_eq {P F Bf : List Nat} (x : Int) (h : F ++ Bf = P) :
    F ++ lineT (Bf ++ sgn x) x.natAbs = P ++ lineD x := by
  rw [← h]
  simp only [lineT, lineD, sgn, List.append_assoc]

/-- The body of `nv_put` up to `tail`: with `P` pending, appends `lineD x`. -/
theorem wp_core {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {tail : statement} (P : List Nat) (x : Int) (hP : P.length ≤ putMax)
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hpos : PTree.get PI.pos le = some (.Vint (ir P.length)))
    (hxv : PTree.get PI.x le = some (.Vlong (lr x)))
    (hQ : ∀ t le' (P' : List Nat), P'.length ≤ putMax → Appends ob t P (lineD x) P' →
      Exec.evalExpr ge empty_env le' m nextPos = some (.Vint (ir P'.length)) →
      (∀ k, k ≠ PI.pos → k ≠ PI.w → k ≠ PI.t → k ≠ PI.len → k ≠ PI.i → k ≠ PI.tmp →
        PTree.get k le' = PTree.get k le) →
      Wp Statement.xi ge f tail (Q.after t) empty_env le' m) :
    Wp Statement.xi ge f (putCore sw ob tail) Q empty_env le m := by
  unfold putCore
  apply wp_seq
  refine wp_putFlush E P hP hpos fun t1 le1 F Bf hW1 hFB hBf hpos1 ho1 => ?_
  simp only [seqPost]
  have hxv1 : PTree.get PI.x le1 = some (.Vlong (lr x)) := by rw [ho1 _ (by decide), hxv]
  apply wp_seq
  refine wp_putSign E x hx1 hx2 Bf hBf hW1 hpos1 hxv1 fun t2 le2 hW2 hpos2 hw2 ho2 => ?_
  simp only [seqPost, after_after]
  -- `len = 1; t = 10;`
  apply wp_seq; simp only [seqPost]
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, after_after, after_E0, append_E0]
  apply wp_seq; simp only [seqPost]
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, typeof, cast_i_ul, c10, after_after, after_E0, append_E0]
  -- the count loop
  let B := Bf ++ sgn x
  let N := x.natAbs
  have hN : N ≤ 2 ^ 63 := by omega
  have hBl : B.length ≤ 32745 := by
    simp only [B, List.length_append, sgn]; split <;> simp <;> omega
  apply wp_seq
  refine wp_putCount N hN (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hw2])
    (by rw [temps_gso _ _ (by decide), temps_gss]) (by rw [temps_gss]; rfl) fun le3 hl3 ho3 => ?_
  simp only [seqPost, after_after, after_E0, append_E0]
  have hpos3 : PTree.get PI.pos le3 = some (.Vint (ir B.length)) := by
    rw [ho3 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
      hpos2]
  have hw3 : PTree.get PI.w le3 = some (.Vlong (lr N)) := by
    rw [ho3 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
      hw2]
  -- `i = pos + len;`
  apply wp_seq; simp only [seqPost]
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, hpos3, hl3, typeof, Exec.add_ii, ir_add, after_after, after_E0, append_E0]
  -- the newline
  have hL19 : (lsb N).length ≤ 19 := lsb_length_le hN
  apply wp_seq
  unfold putNl
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  simp only [after_E0]
  refine wp_vst E PI.i (B.length + (lsb N).length) (by omega)
    (by rw [temps_gss]; push_cast; rfl) (ci 10 tint) 10 (by decide) _ rfl
    (by simp only [typeof, Exec.cast_i_uc]
        exact congrArg (fun z => some (Common.Values.val.Vint z)) (zext8 (b := 10) (by decide)))
    fun o ho => ?_
  simp only [seqPost, after_after]
  -- the digits
  have hW3 := (hW2.store ho (by unfold nvCap; omega) (show 10 < 256 by decide)).mono
    (K' := fun q => q < B.length ∨ q = B.length + (lsb N).length) (W' := fun q => (lineT B N)[q]!)
    fun q hq => by
      by_cases hqe : q = B.length + (lsb N).length
      · subst hqe
        exact ⟨.inr rfl, by rw [ite_eq_left rfl, lineT_nl]⟩
      · have hq' : q < B.length := hq.resolve_right hqe
        exact ⟨.inl hq', by rw [ite_eq_right hqe, lineT_lt hq']⟩
  apply wp_seq
  refine wp_putDigits E B N hN hBl hW3 (temps_gss _ _ _)
    (by rw [temps_gso _ _ (by decide), hpos3])
    (by rw [temps_gso _ _ (by decide), hw3]) fun t4 le4 hW4 ho4 => ?_
  simp only [seqPost, after_after]
  have hlen : (lineT B N).length ≤ putMax := by
    rw [length_lineT]; unfold putMax nvCap; omega
  rw [after_after_list, after_after]
  refine hQ _ le4 (lineT B N) hlen (hW4.appends (fun q hq => ⟨hq, rfl⟩) (by unfold putMax at hlen; omega)
    (lineT_eq x hFB)) ?_ ?_
  · have hpos4 : PTree.get PI.pos le4 = some (.Vint (ir B.length)) := by
      rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide), hpos3]
    have hl4 : PTree.get PI.len le4 = some (.Vint (ir (lsb N).length)) := by
      rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide), hl3]
    simp only [nextPos, Exec.evalExpr, hpos4, hl4, typeof, Exec.add_ii, ir_add, length_lineT]
    push_cast; rfl
  · intro k h1 h2 h3 h4 h5 h6
    rw [ho4 _ h5 h2, temps_gso _ _ h5, ho3 _ h4 h3 h6, temps_gso _ _ h3, temps_gso _ _ h4,
      ho2 _ h1 h2, ho1 _ h1]

theorem cast_ii' (n : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint n) tint tint m = some (.Vint n) := rfl

end PutAux

open PutAux

/-- `nv_put` meets `putSpecB`, in a program where its Clight is `putBody` over
the shim's identifiers. -/
theorem put_satisfies {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function}
    (hbody : f.fn_body = putBody sw ob) (hparams : f.fn_params = [(PI.pos, tint), (PI.x, tlong)])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tint)
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [PI.pos, PI.x] (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f) (P : List Nat) (x : Int) :
    Satisfies Statement.xi ge (.Internal f) (putSpecB ob P x) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m => e = empty_env ∧
    le = PTree.set PI.x (.Vlong (lr x)) (PTree.set PI.pos (.Vint (ir P.length))
      (create_undef_temps f.fn_temps)) ∧ m = m₀) ?_ ?_ (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]
      exact .cons _ (fun h => by simp at h; exact absurd h (by decide)) (.cons _ (fun h => by cases h) (.nil _))
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨rfl, hP, hx1, hx2, -⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [hbody, putBody]
    refine wp_core E P x hP hx1 hx2 (by rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _)
      fun t le' P' hP' hA hnext _ => ?_
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_return_some_eval
    simp only [after_after, hnext, typeof, hret, cast_ii']
    show match Mem.free_list m [] with | some m' => _ | none => False
    simp only [Mem.free_list, Post.after, append_E0]
    exact ⟨rfl, P', hP', rfl, hA⟩


/-- `nv_flush` meets `flushSpecB`, in a program where its Clight is `flushBody`
over the shim's identifiers. -/
theorem flush_satisfies {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function}
    (hbody : f.fn_body = flushBody sw ob) (hparams : f.fn_params = [(PI.pos, tint)])
    (hvars : f.fn_vars = [])
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [PI.pos] (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f) (P : List Nat) :
    Satisfies Statement.xi ge (.Internal f) (flushSpecB ob P) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m => e = empty_env ∧
    le = PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]; exact .cons _ (fun h => by cases h) (.nil _)
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨rfl, hP, -⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    have hPm : P.length ≤ 32765 := hP
    rw [hbody, flushBody]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, Exec.gt_ii,
      ir_lt' (show InInt 0 by unfold InInt; omega) (show InInt (P.length : Int) by unfold InInt; omega),
      Exec.bool_of_bool]
    by_cases hc : (0 : Int) < P.length
    · simp only [decide_eq_true hc, ↓reduceIte]
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      refine wp_sw E P.length (by unfold putMax nvCap at *; omega) (temps_gss _ _ _) fun r => ?_
      show ∃ m', Mem.free_list m [] = some m' ∧ _
      refine ⟨m, rfl, rfl, ?_⟩
      simp only [E0_append]
      exact (Wrote.flush ob (by unfold putMax nvCap at *; omega) r (fun _ => 0)).appends
        (fun i h => absurd h (Nat.not_lt_zero i)) (Nat.zero_le _) (by simp)
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      apply wp_skip
      show ∃ m', Mem.free_list m [] = some m' ∧ _
      refine ⟨m, rfl, rfl, ?_⟩
      have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hP0
      exact Appends.nil ob []

namespace PutAux

theorem add_pl (ce : Cfrontend.Ctypes.composite_env) (b : block) (o : ptrofs) (y : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Oadd (.Vptr b o) (tptr tint) (.Vlong y) tlong m =
      some (.Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ce tint))
        (Ptrofs.of_int64 y)))) := rfl

theorem of_int64_lr {k : Nat} (hk : k < 2 ^ 31) : Ptrofs.of_int64 (lr k) = Ptrofs.of_ints (ir k) := by
  apply bvp_inj.1
  rw [bvp_of_int64, bvp_of_ints, bv64_repr, intOfZ_zOfInt, toInt_ir ⟨by omega, by omega⟩]

theorem lt_ll' (ce : Cfrontend.Ctypes.composite_env) (x y : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Olt (.Vlong x) tlong (.Vlong y) tlong m =
      some (Val.of_bool (Lib.Integers.Int64.lt x y)) := rfl

theorem lt_lr {a b : Int} (ha1 : -2 ^ 63 ≤ a) (ha2 : a < 2 ^ 63) (hb1 : -2 ^ 63 ≤ b) (hb2 : b < 2 ^ 63) :
    Lib.Integers.Int64.lt (lr a) (lr b) = decide (a < b) := by
  show WordCore.lt _ _ = _
  rw [toBV_lt (by decide)]
  apply decide_eq_decide.2
  have e : ∀ c : Int, -2 ^ 63 ≤ c → c < 2 ^ 63 → (bv64 (lr c)).toInt = c := fun c h1 h2 => by
    rw [bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  change (bv64 (lr a)).toInt < (bv64 (lr b)).toInt ↔ _
  rw [e a ha1 ha2, e b hb1 hb2]

theorem add_l_i (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (n : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Oadd (.Vlong x) tlong (.Vint n) tint m =
      some (.Vlong (Lib.Integers.Int64.add x (Cfrontend.Cop.cast_int_long .Signed n))) := rfl

/-- `(long)a[j]` for `a` an `int *` temporary at the array of `xs` and `j` a
`long` holding `k`. -/
theorem eval_xk {ge : genv} {le : temp_env} {m : mem} {b : block} {ofs : ptrofs}
    {xs : List Int} (harr : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs))
      (fun i => .Vint (ir xs[i]!)) xs.length) (hn : xs.length < 2 ^ 31)
    (ha : PTree.get PI.a le = some (.Vptr b ofs)) {k : Nat} (hk : k < xs.length)
    (hj : PTree.get PI.j le = some (.Vlong (lr k))) (hx : InInt xs[k]!) :
    Exec.evalExpr ge empty_env le m
      (.Ecast (.Ederef (.Ebinop .Oadd (.Etempvar PI.a (tptr tint)) (.Etempvar PI.j tlong) (tptr tint))
        tint) tlong) = some (.Vlong (lr xs[k]!)) := by
  have hl : Mem.loadv .Mint32 m (.Vptr b (Ptrofs.add ofs (Ptrofs.mul
      (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) (Ptrofs.of_ints (ir k))))) =
      some (.Vint (ir xs[k]!)) := by
    apply load_array harr hk
    apply addr_elem ofs _ .Mint32 rfl rfl (by omega)
    have hf := harr.fits
    have h4 : csize .Mint32 = 4 := rfl
    rw [h4] at hf ⊢
    omega
  simp only [Exec.evalExpr, ha, hj, typeof, add_pl, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
    of_int64_lr (show k < 2 ^ 31 by omega), hl, cast_i_l, cast_int_long_ir hx]

end PutAux

theorem flatMap_take_succ {xs : List Int} {k : Nat} (hk : k < xs.length) :
    (xs.take (k + 1)).flatMap lineD = (xs.take k).flatMap lineD ++ lineD xs[k]! := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]
  simp

/-- `nv_put_ints` meets `putIntsSpecB`, in a program where its Clight is
`putIntsBody` over the shim's identifiers. -/
theorem put_ints_satisfies {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function}
    (hbody : f.fn_body = putIntsBody sw ob)
    (hparams : f.fn_params = [(PI.pos, tint), (PI.a, tptr tint), (PI.n, tlong)])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tint)
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [PI.pos, PI.a, PI.n] (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f) (P : List Nat) (b : block) (ofs : ptrofs)
    (xs : List Int) :
    Satisfies Statement.xi ge (.Internal f) (putIntsSpecB ob P b ofs xs) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m => e = empty_env ∧
    le = PTree.set PI.n (.Vlong (lr xs.length)) (PTree.set PI.a (.Vptr b ofs)
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps))) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]
      exact .cons _ (fun h => by simp at h; rcases h with h | h <;> exact absurd h (by decide))
        (.cons _ (fun h => by simp at h; exact absurd h (by decide)) (.cons _ (fun h => by cases h) (.nil _)))
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨rfl, hP, hxs, -, hxb, harr⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [hbody, putIntsBody]
    let L := xs.length
    have hn : PTree.get PI.n (PTree.set PI.n (.Vlong (lr xs.length)) (PTree.set PI.a (.Vptr b ofs)
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps)))) =
        some (.Vlong (lr xs.length)) := temps_gss _ _ _
    generalize hle : PTree.set PI.n (.Vlong (lr xs.length)) (PTree.set PI.a (.Vptr b ofs)
      (PTree.set PI.pos (.Vint (ir P.length)) (create_undef_temps f.fn_temps))) = le0 at hn ⊢
    have ha0 : PTree.get PI.a le0 = some (.Vptr b ofs) := by
      rw [← hle, temps_gso _ _ (by decide), temps_gss]
    have hpos0 : PTree.get PI.pos le0 = some (.Vint (ir P.length)) := by
      rw [← hle, temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
    -- `j = 0;` and the loop
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_seq; simp only [seqPost]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cast_i_l, cast_int_long_ir (show InInt 0 by unfold InInt; omega),
      after_E0]
    let I := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
      m' = m ∧ ∃ k, k ≤ L ∧ r = L - k ∧ PTree.get PI.j le' = some (.Vlong (lr k)) ∧
        PTree.get PI.n le' = some (.Vlong (lr L)) ∧ PTree.get PI.a le' = some (.Vptr b ofs) ∧
        ∃ Pk : List Nat, Pk.length ≤ putMax ∧ PTree.get PI.pos le' = some (.Vint (ir Pk.length)) ∧
          Appends ob t P ((xs.take k).flatMap lineD) Pk
    let J := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
      m' = m ∧ ∃ k, k < L ∧ r = L - k ∧ PTree.get PI.j le' = some (.Vlong (lr k)) ∧
        PTree.get PI.n le' = some (.Vlong (lr L)) ∧ PTree.get PI.a le' = some (.Vptr b ofs) ∧
        ∃ Pk : List Nat, Pk.length ≤ putMax ∧ PTree.get PI.pos le' = some (.Vint (ir Pk.length)) ∧
          Appends ob t P ((xs.take (k + 1)).flatMap lineD) Pk
    refine wp_loop (I := I) (J := J) (n := L) ?_ ?_
      ⟨rfl, rfl, 0, Nat.zero_le _, rfl, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn,
        by rw [temps_gso _ _ (by decide)]; exact ha0, P, hP,
        by rw [temps_gso _ _ (by decide)]; exact hpos0, by rw [List.take_zero, List.flatMap_nil]; exact Appends.nil ob P⟩
    · rintro r t e' le' m' ⟨rfl, rfl, k, hk, rfl, hj, hn', ha', Pk, hPk, hpos', hA⟩
      unfold putIntsStep
      apply wp_seq; simp only [seqPost]
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      apply wp_if_eval
      simp only [Exec.evalExpr, hj, hn', typeof, lt_ll',
        lt_lr (a := (k : Int)) (b := (L : Int)) (by omega) (by omega) (by omega) (by omega),
        Exec.bool_of_bool]
      by_cases hkL : k < L
      · simp only [show (k : Int) < L by omega, decide_true, ↓reduceIte]
        apply wp_skip
        simp only [after_E0]
        apply wp_seq; simp only [seqPost]
        apply wp_seq; simp only [seqPost]
        apply wp_skip
        apply wp_set_eval
        have hxk := hxb xs[k]! (by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkL]; exact List.getElem_mem _)
        rw [eval_xk harr hxs ha' hkL hj (by unfold InInt; omega)]
        simp only [after_E0, after_after, append_E0]
        refine wp_core E Pk xs[k]! hPk (by omega) (by omega) (by rw [temps_gso _ _ (by decide)]; exact hpos')
          (temps_gss _ _ _) fun t2 le2 P' hP' hA2 hnext ho2 => ?_
        apply wp_seq; simp only [seqPost]
        apply wp_skip
        apply wp_set_eval
        simp only [hnext, after_after, Post.after, append_E0, E0_append]
        refine ⟨rfl, rfl, k, hkL, rfl, ?_, ?_, ?_, P', hP', temps_gss _ _ _, ?_⟩
        · rw [temps_gso _ _ (by decide), ho2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), temps_gso _ _ (by decide), hj]
        · rw [temps_gso _ _ (by decide), ho2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), temps_gso _ _ (by decide), hn']
        · rw [temps_gso _ _ (by decide), ho2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), temps_gso _ _ (by decide), ha']
        · rw [flatMap_take_succ hkL]
          exact hA.append hA2
      · have hkL' : k = L := by omega
        simp only [show ¬ (k : Int) < L by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply wp_break
        simp only [Post.after, append_E0]
        apply wp_seq; simp only [seqPost]
        apply wp_skip
        apply wp_return_some_eval
        simp only [Exec.evalExpr, hpos', typeof, hret, cast_ii', after_after, after_E0]
        show match Mem.free_list _ [] with | some m' => _ | none => False
        simp only [Mem.free_list, Post.after, append_E0]
        refine ⟨rfl, Pk, hPk, rfl, ?_⟩
        rw [hkL', List.take_of_length_le (Nat.le_refl _)] at hA
        exact hA
    · rintro r t e' le' m' ⟨rfl, rfl, k, hk, rfl, hj, hn', ha', Pk, hPk, hpos', hA⟩
      apply wp_seq; simp only [seqPost]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, hj, typeof, add_l_i, cast_int_long_ir (show InInt 1 by unfold InInt; omega),
        lrI_add, Post.after, E0_append, append_E0]
      refine ⟨L - (k + 1), by omega, rfl, rfl, k + 1, hk, rfl, ?_, ?_, ?_, Pk, hPk, ?_, hA⟩
      · rw [temps_gss]; push_cast; rfl
      · rw [temps_gso _ _ (by decide), hn']
      · rw [temps_gso _ _ (by decide), ha']
      · rw [temps_gso _ _ (by decide), hpos']

end NautyVerified.Proofs.IO
