import NautyVerified.Proofs.IO.Read

/-!
# `nv_write` meets its specification

`nv_write` (`c/harness/nv_io.c`) over the shim's `nv_putc`: called with the
`long` `x`, its trace is `nv_putc` events of the bytes `lineD x` (`Putcs`) and
memory is unchanged. As for `nv_read`, the body is stated over the shim's
identifier.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

namespace W
abbrev x : ident := Source.dense.id.x
abbrev w : ident := Source.dense.id.w
abbrev v : ident := Source.dense.id.v
abbrev cnt : ident := Source.dense.id.cnt
end W

/-! `nv_write`'s Clight, in pieces. -/

@[irreducible] def wrSign (putc : ident) : statement :=
  (.Ssequence
    .Sskip
    (.Sifthenelse (.Ebinop .Olt (.Etempvar W.x tlong) (ci 0 tint) tint)
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Scall none (.Evar putc (tfun [tint] .Tvoid)) [(ci 45 tint)]))
        (.Ssequence
          .Sskip
          (.Sset W.w (.Ebinop .Osub (cl 0 tulong) (.Ecast (.Etempvar W.x tlong) tulong) tulong))))
      (.Ssequence
        .Sskip
        (.Sset W.w (.Ecast (.Etempvar W.x tlong) tulong)))))

abbrev wrInit1 : statement :=
  (.Ssequence
    .Sskip
    (.Sset W.v (.Ecast (ci 0 tint) tulong)))

abbrev wrInit2 : statement :=
  (.Ssequence
    .Sskip
    (.Sset W.cnt (ci 0 tint)))

@[irreducible] def wrL1 : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        .Sskip
        (.Sset W.v (.Ebinop .Oadd (.Ebinop .Omul (.Etempvar W.v tulong) (ci 10 tint) tulong) (.Ebinop .Omod (.Etempvar W.w tulong) (ci 10 tint) tulong) tulong)))
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Sset W.w (.Ebinop .Odiv (.Etempvar W.w tulong) (ci 10 tint) tulong)))
        (.Ssequence
          .Sskip
          (.Sset W.cnt (.Ebinop .Oadd (.Etempvar W.cnt tint) (ci 1 tint) tint)))))
    (.Ssequence
      .Sskip
      (.Sifthenelse (.Ebinop .One (.Etempvar W.w tulong) (ci 0 tint) tint)
        .Sskip
        .Sbreak)))

@[irreducible] def wrL2 (putc : ident) : statement :=
  (.Sloop
    (.Ssequence
      (.Ssequence
        .Sskip
        (.Sifthenelse (.Ebinop .Ogt (.Etempvar W.cnt tint) (ci 0 tint) tint)
          .Sskip
          .Sbreak))
      (.Ssequence
        (.Ssequence
          .Sskip
          (.Scall none (.Evar putc (tfun [tint] .Tvoid)) [(.Ecast (.Ebinop .Oadd (ci 48 tint) (.Ebinop .Omod (.Etempvar W.v tulong) (ci 10 tint) tulong) tulong) tint)]))
        (.Ssequence
          (.Ssequence
            .Sskip
            (.Sset W.v (.Ebinop .Odiv (.Etempvar W.v tulong) (ci 10 tint) tulong)))
          (.Ssequence
            .Sskip
            (.Sset W.cnt (.Ebinop .Osub (.Etempvar W.cnt tint) (ci 1 tint) tint))))))
    .Sskip)

@[irreducible] def wrNl (putc : ident) : statement :=
  (.Ssequence
    .Sskip
    (.Scall none (.Evar putc (tfun [tint] .Tvoid)) [(ci 10 tint)]))

/-- `nv_write`'s Clight. -/
def writeBody (putc : ident) : statement :=
  .Ssequence (wrSign putc) (.Ssequence wrInit1 (.Ssequence wrInit2 (.Ssequence wrL1
    (.Ssequence (wrL2 putc) (wrNl putc)))))

/-- The `nv_putc` event of the byte `b`. -/
abbrev putcEv (b : Nat) (r : Lib.Integers.int) : event :=
  .Event_syscall Statement.namePutc [.EVint (Lib.Integers.Int.repr (zOfInt b))] (.EVint r)

/-- `nv_putc(b)`. -/
def putcSpec (b : Nat) : FunSpec where
  pre args _ := args = [.Vint (ir b)]
  post _ m t _ m' := (∃ r, t = [putcEv b r]) ∧ m' = m

theorem putc_satisfies {ge : genv} (b : Nat) :
    Satisfies Statement.xi ge
      (.External (.EF_external Statement.namePutc Statement.sigPutc) [tint] .Tvoid cc_default)
      (putcSpec b) :=
  satisfies_external fun args m hargs => by
    subst hargs
    refine ⟨[putcEv b Lib.Integers.Int.zero], .Vundef, m, ?_, ⟨_, rfl⟩, rfl⟩
    show Statement.extSem _ _ _ _ _ _ _ _
    simp only [Statement.extSem, and_self, ite_true]
    rw [ite_eq_right (by intro h; exact absurd h.1 (by decide +kernel))]
    exact .intro _ m _ _

/-- `nv_putc(a)` for an expression with the value of the byte `b`. -/
theorem wp_putc {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {a : expr} (b : Nat)
    (ha : Exec.evalExprlist ge empty_env le m [a] [tint] = some [.Vint (ir b)])
    (hQ : ∀ r, Q.normal [putcEv b r] empty_env le m) :
    Wp Statement.xi ge f (.Scall none (.Evar putc (tfun [tint] .Tvoid)) [a]) Q empty_env le m := by
  refine wp_call (vf := .Vptr S.bPutc Ptrofs.zero) (targs := [tint]) (tres := .Tvoid)
    (cc := cc_default) _ (putcSpec b) (putc_satisfies b) rfl
    (by simp [Exec.evalExpr, Exec.lvalOfVar, empty_env, S.find_putc,
      Exec.derefLoc, Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, S.funct_putc]) rfl rfl ?_
  rintro t' v m' ⟨⟨r, rfl⟩, rfl⟩
  exact hQ r

theorem toNat_lrN {a : Nat} (h : a < 2 ^ 64) : (bv64 (lr a)).toNat = a := by
  rw [bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega

theorem intOfZ_div_pos (p q : Z) (hq : 0 < intOfZ q) :
    intOfZ (ZArith.BinInt.Z.div p q) = Int.ediv (intOfZ p) (intOfZ q) := by
  simp only [ZArith.BinInt.Z.div, intOfZ_zOfInt]
  change (if intOfZ q = 0 then 0 else if 0 < intOfZ q then Int.ediv (intOfZ p) (intOfZ q) else
        let d := -intOfZ q
        let q' := Int.ediv (intOfZ p) d
        let r := Int.emod (intOfZ p) d
        if r = 0 then -q' else -(q' + 1)) = _
  rw [if_neg (by omega), if_pos hq]

theorem intOfZ_mod_pos (p q : Z) (hq : 0 < intOfZ q) :
    intOfZ (ZArith.BinInt.Z.modulo p q) = Int.emod (intOfZ p) (intOfZ q) := by
  simp only [ZArith.BinInt.Z.modulo, intOfZ_zOfInt]
  change (if intOfZ q = 0 then intOfZ p else if 0 < intOfZ q then Int.emod (intOfZ p) (intOfZ q) else
        let d := -intOfZ q
        let r := Int.emod (intOfZ p) d
        if r = 0 then 0 else r - d) = _
  rw [if_neg (by omega), if_pos hq]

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

theorem foldl_lt : ∀ (l : List Nat) (init k : Nat), (∀ d ∈ l, d < 10) → init < 10 ^ k →
    l.foldl (fun v d => v * 10 + d) init < 10 ^ (k + l.length)
  | [], _, _, _, h => by simpa using h
  | d :: l, init, k, hl, h => by
    simp only [List.foldl_cons, List.length_cons]
    have hd := hl d (by simp)
    have : (init + 1) * 10 ≤ 10 ^ k * 10 := Nat.mul_le_mul_right _ h
    have h2 : init * 10 + d < 10 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have := foldl_lt l (init * 10 + d) (k + 1) (fun x hx => hl x (by simp [hx])) h2
    rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this

theorem val_lt (l : List Nat) (h : ∀ d ∈ l, d < 10) : val l < 10 ^ l.length := by
  have := foldl_lt l 0 0 h (by decide)
  simpa [val] using this

theorem c10 : Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 10)) = lr ((10 : Nat) : Int) :=
  cast_int_long_ir (by unfold InInt; omega)

theorem lsb_length_le {n : Nat} (hn : n ≤ 2 ^ 63) : (lsb n).length ≤ 19 :=
  length_lsb_le n 19 (by decide) (by omega)

theorem val_take_lt {n j : Nat} (hn : n ≤ 2 ^ 63) : val ((lsb n).take j) < 2 ^ 64 := by
  have h := val_lt ((lsb n).take j) (fun d hd => lsb_lt n d (List.mem_of_mem_take hd))
  have hl : ((lsb n).take j).length ≤ 19 := by
    rw [List.length_take]; have := lsb_length_le hn; omega
  have : 10 ^ ((lsb n).take j).length ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) hl
  have : (10 : Nat) ^ 19 < 2 ^ 64 := by decide
  omega

theorem eq0_lr {a : Nat} (ha : a < 2 ^ 64) :
    Lib.Integers.Int64.eq (lr a) (Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 0))) =
      decide (a = 0) := by
  rw [cast_int_long_ir (by unfold InInt; omega), bv64_eq]
  apply decide_eq_decide.2
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rw [toNat_lrN ha, show (0 : Int) = ((0 : Nat) : Int) from rfl, toNat_lrN (by decide)] at this
    exact this
  · rintro rfl; rfl

macro "wsx" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| repeat (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])
  | (apply wp_set_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, decide_eq_true,
      decide_eq_false, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, reduceIte])
  | (apply wp_if_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, decide_eq_true,
      decide_eq_false, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, reduceIte])))

/-- The `do` loop: `v` gets the digits of `n` reversed, `cnt` their number. -/
theorem wp_l1 {ge : genv} {f : function} {Q : Post} {le : temp_env} {m : mem} (n : Nat)
    (hn : n ≤ 2 ^ 63)
    (hw : PTree.get W.w le = some (.Vlong (lr n))) (hv : PTree.get W.v le = some (.Vlong (lr 0)))
    (hc : PTree.get W.cnt le = some (.Vint (ir 0)))
    (hQ : ∀ le', PTree.get W.v le' = some (.Vlong (lr (val (lsb n)))) →
      PTree.get W.cnt le' = some (.Vint (ir (lsb n).length)) →
      (∀ k, k ≠ W.w → k ≠ W.v → k ≠ W.cnt → PTree.get k le' = PTree.get k le) →
      Q.normal E0 empty_env le' m) :
    Wp Statement.xi ge f wrL1 Q empty_env le m := by
  unfold wrL1
  let L := (lsb n).length
  let I := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e' = empty_env ∧
    m' = m ∧ ∃ j, j < L ∧ r = L - j ∧ PTree.get W.w le' = some (.Vlong (lr (n / 10 ^ j : Nat))) ∧
      PTree.get W.v le' = some (.Vlong (lr (val ((lsb n).take j)))) ∧
      PTree.get W.cnt le' = some (.Vint (ir j)) ∧
      ∀ k, k ≠ W.w → k ≠ W.v → k ≠ W.cnt → PTree.get k le' = PTree.get k le
  let J := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e' = empty_env ∧
    m' = m ∧ ∃ j, j < L ∧ r = L - j ∧ PTree.get W.w le' = some (.Vlong (lr (n / 10 ^ (j + 1) : Nat))) ∧
      PTree.get W.v le' = some (.Vlong (lr (val ((lsb n).take (j + 1))))) ∧
      PTree.get W.cnt le' = some (.Vint (ir (j + 1 : Nat))) ∧
      ∀ k, k ≠ W.w → k ≠ W.v → k ≠ W.cnt → PTree.get k le' = PTree.get k le
  have hL : 0 < L := length_lsb_pos n
  have hL19 : L ≤ 19 := lsb_length_le hn
  refine wp_loop (I := I) (J := J) (n := L) ?_ ?_
    ⟨rfl, rfl, rfl, 0, hL, rfl, by simpa using hw, by simpa [val_nil] using hv, by simpa using hc,
      fun _ _ _ _ => rfl⟩
  · rintro r t e' le' m' ⟨rfl, rfl, rfl, j, hj, rfl, hw', hv', hc', ho⟩
    wsx [hw', hv', hc']
    have hW : n / 10 ^ j < 2 ^ 64 := by
      have := Nat.div_le_self n (10 ^ j); omega
    refine ⟨rfl, rfl, rfl, j, hj, rfl, ?_, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) only [temps_gso, temps_gss]
      refine congrArg (fun z => some (Vlong z)) ?_
      show Lib.Integers.Int64.divu _ _ = _
      rw [c10, divu_lr hW (by decide) (by decide), Nat.pow_succ, Nat.div_div_eq_div_mul]
    · simp (config := {decide := true}) only [temps_gso, temps_gss]
      refine congrArg (fun z => some (Vlong z)) ?_
      show Lib.Integers.Int64.add (Lib.Integers.Int64.mul _ _) _ = _
      rw [c10, modu_lr hW (by decide) (by decide), lrI_mul, lrI_add, List.take_succ_eq_append_getElem hj,
        val_append_one, lsb_get n j hj]
      push_cast; rfl
    · simp (config := {decide := true}) only [temps_gso, temps_gss, ir_add]
      congr 3
    · intro k h1 h2 h3
      simp only [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3]
      exact ho k h1 h2 h3
  · rintro r t e' le' m' ⟨rfl, rfl, rfl, j, hj, rfl, hw', hv', hc', ho⟩
    have hW : n / 10 ^ (j + 1) < 2 ^ 64 := by
      have := Nat.div_le_self n (10 ^ (j + 1)); omega
    wsx [hw', eq0_lr hW]
    have hz := div_pow_eq_zero n (j + 1) (by omega)
    by_cases hlt : j + 1 < L
    · have hne : n / 10 ^ (j + 1) ≠ 0 := fun h => by have := hz.1 h; omega
      simp only [hne, decide_false, Bool.not_false, ite_true]
      apply wp_skip
      exact ⟨L - (j + 1), by omega, rfl, rfl, rfl, j + 1, hlt, rfl, hw', hv', hc', ho⟩
    · have he : n / 10 ^ (j + 1) = 0 := hz.2 (by omega)
      simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      apply wp_break
      have hjL : j + 1 = L := by omega
      rw [hjL, List.take_of_length_le (Nat.le_refl _)] at hv'
      rw [hjL] at hc'
      exact hQ le' hv' hc' ho

theorem mod10_ul (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Omod (.Vlong x) tulong (.Vint (Lib.Integers.Int.repr (zOfInt 10))) tint m =
      some (.Vlong (Lib.Integers.Int64.modu x (lr ((10 : Nat) : Int)))) := by
  rw [← c10]; rfl

theorem add48_ul (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Oadd (.Vint (Lib.Integers.Int.repr (zOfInt 48))) tint (.Vlong x) tulong m =
      some (.Vlong (Lib.Integers.Int64.add (lr ((48 : Nat) : Int)) x)) := by
  rw [show lr ((48 : Nat) : Int) = Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 48)) from
    (cast_int_long_ir (by unfold InInt; omega)).symm]; rfl

theorem cast_ul_i (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vlong x) tulong tint m =
      some (.Vint (Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned x))) := rfl

theorem cast_i_i (x : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint x) tint tint m = some (.Vint x) := rfl

theorem lrN_add (a b : Nat) : Lib.Integers.Int64.add (lr a) (lr b) = lr ((a + b : Nat) : Int) := by
  rw [lrI_add]; push_cast; rfl

theorem unsigned_lr {a : Nat} (ha : a < 2 ^ 64) : Lib.Integers.Int64.unsigned (lr a) = zOfInt a := by
  apply intOfZ_injective; rw [intOfZ_Int64_unsigned, toNat_lrN ha, intOfZ_zOfInt]

/-- The printing loop: the digits of `v`, least significant first, `cnt` of them. -/
theorem wp_l2 {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (n : Nat) (hn : n ≤ 2 ^ 63)
    (hv : PTree.get W.v le = some (.Vlong (lr (val (lsb n)))))
    (hc : PTree.get W.cnt le = some (.Vint (ir (lsb n).length)))
    (hQ : ∀ t le', Putcs t ((lsb n).reverse.map (48 + ·)) →
      (∀ k, k ≠ W.v → k ≠ W.cnt → PTree.get k le' = PTree.get k le) →
      Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (wrL2 putc) Q empty_env le m := by
  unfold wrL2
  let l := lsb n
  let I := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
    m' = m ∧ r ≤ l.length ∧ PTree.get W.v le' = some (.Vlong (lr (val (l.take r)))) ∧
      PTree.get W.cnt le' = some (.Vint (ir r)) ∧ Putcs t ((l.drop r).reverse.map (48 + ·)) ∧
      ∀ k, k ≠ W.v → k ≠ W.cnt → PTree.get k le' = PTree.get k le
  have hL19 : l.length ≤ 19 := lsb_length_le hn
  refine wp_loop (I := I) (J := fun r t e' le' m' => 0 < r ∧ I (r - 1) t e' le' m') (n := l.length) ?_ ?_
    ⟨rfl, rfl, Nat.le_refl _, by simpa [List.take_of_length_le] using hv, hc, by simp only [List.drop_length, List.reverse_nil, List.map_nil]; exact Putcs.nil,
      fun _ _ _ => rfl⟩
  · rintro r t e' le' m' ⟨rfl, rfl, hr, hv', hc', hp, ho⟩
    wsx [hv', hc', byte_gt]
    cases r with
    | zero =>
      simp only [Int.natCast_zero, Int.lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      simp only [List.drop_zero] at hp
      simpa using hQ t le' hp ho
    | succ k =>
      simp only [show (0 : Int) < ((k + 1 : Nat) : Int) by omega, decide_true, ite_true]
      apply wp_skip
      have hk : k < l.length := by omega
      have hV : val (l.take (k + 1)) < 2 ^ 64 := val_take_lt hn
      have hVe : val (l.take (k + 1)) = val (l.take k) * 10 + l[k] := by
        rw [List.take_succ_eq_append_getElem hk, val_append_one]
      have hd : l[k] < 10 := lsb_lt n _ (List.getElem_mem hk)
      wsx [hv']
      refine wp_putc S (48 + l[k]) ?_ ?_
      · have hm : val (l.take (k + 1)) % 10 = l[k] := by rw [hVe]; omega
        simp only [Exec.evalExprlist, Exec.evalExpr, hv', typeof, mod10_ul, add48_ul, cast_ul_i, cast_i_i,
          modu_lr (b := 10) hV (by decide) (by decide), hm, lrN_add, unsigned_lr (show 48 + l[k] < 2 ^ 64 by omega)]
      · intro rr
        wsx [hv', hc', c10]
        refine ⟨by omega, rfl, rfl, by omega, ?_, ?_, ?_, ?_⟩
        · simp (config := {decide := true}) only [temps_gso, temps_gss]
          refine congrArg (fun z => some (Vlong z)) ?_
          show Lib.Integers.Int64.divu _ _ = _
          rw [divu_lr hV (by decide) (by decide), hVe, Nat.add_sub_cancel]
          congr 2; omega
        · simp only [temps_gss, ir_sub]
          congr 3; omega
        · have hdrop : (l.drop k).reverse = (l.drop (k + 1)).reverse ++ [l[k]] := by
            rw [List.drop_eq_getElem_cons hk, List.reverse_cons]
          have := hp.append (.cons (48 + l[k]) rr .nil)
          rw [Nat.add_sub_cancel, hdrop, List.map_append]
          exact this
        · intro k' h1 h2
          simp only [temps_gso _ _ h1, temps_gso _ _ h2]
          exact ho k' h1 h2
  · rintro r t e' le' m' hJ
    apply wp_skip
    exact ⟨r - 1, by omega, by simpa using hJ.2⟩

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

theorem lt_l_i (ce : Cfrontend.Ctypes.composite_env) (x : Lib.Integers.int64) (y : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_binary_operation ce .Olt (.Vlong x) tlong (.Vint y) tint m =
      some (Val.of_bool (Lib.Integers.Int64.lt x (Cfrontend.Cop.cast_int_long .Signed y))) := rfl

theorem bool_val_of_bool (b : Bool) (m : mem) : Cfrontend.Cop.bool_val (Val.of_bool b) tint m = some b := by
  cases b <;> rfl

theorem cast_l_ul (x : Lib.Integers.int64) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vlong x) tlong tulong m = some (.Vlong x) := rfl

/-- After the `do` loop: print the digits of `n` and the newline. -/
theorem wp_tail {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (n : Nat) (hn : n ≤ 2 ^ 63)
    (hv : PTree.get W.v le = some (.Vlong (lr (val (lsb n)))))
    (hc : PTree.get W.cnt le = some (.Vint (ir (lsb n).length)))
    (hQ : ∀ t le', Putcs t ((dig n).map (48 + ·) ++ [10]) → Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (.Ssequence (wrL2 putc) (wrNl putc)) Q empty_env le m := by
  rs
  refine wp_l2 S n hn hv hc ?_
  intro t1 le2 hp _
  unfold wrNl
  wsx [cur]
  refine wp_putc S 10 ?_ ?_
  · simp only [Exec.evalExprlist, Exec.evalExpr, typeof, cast_i_i]; rfl
  intro r
  have := hp.append (.cons 10 r .nil)
  exact hQ _ le2 (by rw [dig_eq_reverse_lsb]; exact this)

/-- `nv_write(x)`'s body: `nv_putc` events of the bytes `lineD x`. -/
theorem wp_write {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function} {Q : Post}
    {le : temp_env} {m : mem} (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hx : PTree.get W.x le = some (.Vlong (lr x)))
    (hQ : ∀ t le', Putcs t (lineD x) → Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (writeBody putc) Q empty_env le m := by
  rw [writeBody]
  rs
  unfold wrSign
  wsx [hx, lt_l_i, lt0_lr hx1 hx2, bool_val_of_bool]
  by_cases hneg : x < 0
  · simp only [hneg, decide_true, ite_true]
    rs; rs; rs
    refine wp_putc S 45 rfl ?_
    intro r
    wsx [hx, cast_l_ul, sub_ul]
    refine wp_l1 x.natAbs (by omega) ?_
      (by simp (config := {decide := true}) only [temps_gso, temps_gss])
      (by simp (config := {decide := true}) only [temps_gss]) ?_
    · simp (config := {decide := true}) only [temps_gso, temps_gss]
      refine congrArg (fun z => some (Vlong z)) ?_
      rw [show Lib.Integers.Int64.repr (zOfInt 0) = lr 0 from rfl, lrI_sub]
      congr 2; omega
    intro le1 hv1 hc1 _
    refine wp_tail S x.natAbs (by omega) hv1 hc1 ?_
    · intro t le' hp
      apply hQ
      rw [lineD, ite_eq_left hneg]
      exact (Putcs.cons 45 r .nil).append hp
  · simp only [hneg, decide_false, Bool.false_eq_true, ite_false]
    wsx [hx, cast_l_ul]
    refine wp_l1 x.natAbs (by omega) ?_
      (by simp (config := {decide := true}) only [temps_gso, temps_gss])
      (by simp (config := {decide := true}) only [temps_gss]) ?_
    · simp (config := {decide := true}) only [temps_gso, temps_gss]
      congr 3; omega
    intro le1 hv1 hc1 _
    refine wp_tail S x.natAbs (by omega) hv1 hc1 ?_
    · intro t le' hp
      apply hQ
      rw [lineD, ite_eq_right hneg]
      exact hp

/-- `nv_write(x)`: the bytes `lineD x`, memory unchanged. -/
def writeSpecB (x : Int) : FunSpec where
  pre args _ := args = [.Vlong (lr x)]
  post _ m t _ m' := Putcs t (lineD x) ∧ m' = m

/-- `nv_write` meets `writeSpecB x`, for any `long` `x`, in a program where its
Clight is `writeBody` over the shim's identifier. -/
theorem write_satisfies {ge : genv} {getc putc : ident} (S : ShimEnv ge getc putc) {f : function}
    (hbody : f.fn_body = writeBody putc) (hparams : f.fn_params = [(W.x, tlong)]) (hvars : f.fn_vars = [])
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [W.x] (var_names f.fn_temps)) (hne : f ≠ Source.dense.fn.nextelement)
    (hrec : Unrecorded f) (x : Int) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) :
    Satisfies Statement.xi ge (.Internal f) (writeSpecB x) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m => e = empty_env ∧
    le = PTree.set W.x (.Vlong (lr x)) (create_undef_temps f.fn_temps) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m rfl
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]; exact .cons _ (fun h => by cases h) (.nil _)
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ rfl
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [hbody]
    exact wp_write S x hx1 hx2 (temps_gss _ _ _) fun t _ hp => ⟨m, rfl, hp, rfl⟩

end NautyVerified.Proofs.IO
