import NautyVerified.Proofs.IO.Token
import NautyVerified.Proofs.IO.ReadSyntax
import NautyVerified.Proofs.IO.ReadArith
import NautyVerified.Logic.Wp
import NautyVerified.Logic.Simp
import NautyVerified.Exec.Cop

/-!
# `nv_read` and `nv_read_ints` meet their specifications

`nv_read` (`c/harness/nv_io.c`) over the shim's block read: from a cursor
`Cursor ib σ pos len rem` with `Consumes x rem rem'`, the execution in which
every byte load returns the byte the cursor knows and every `nv_sysread`
returns the length of the next chunk (0 once the text is exhausted) passes
`inRunS`, leaves the cursor at `rem'` and returns `x`'s low 32 bits
(`read_satisfies`, for `readSpecB`). `nv_read_ints` runs the same parse for
each number and stores it (`readInts_satisfies`, for `readIntsSpecB`).

Both are stated for any program whose functions have this Clight
(`readBody`, `readIntsBody`) over the identifiers of the shim's `nv_sysread`,
`nv_fail` and `nv_inbuf` and of the locals `st` and `u`, in an environment
giving the shim's blocks (`InEnv`); `nv_fail` is never called.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs
open NautyVerified.Statement (InState Cells offsetOf longOf nvCap inStep)

/-- The shim's `nv_sysread` and `nv_inbuf` in a global environment: an
external function at its declared signature, and a public volatile global. -/
structure InEnv (ge : genv) (sr ib : ident) where
  bSr : block
  bIb : block
  find_sr : Genv.find_symbol ge.genv_genv sr = some bSr
  find_ib : Genv.find_symbol ge.genv_genv ib = some bIb
  funct_sr : Genv.find_funct_ptr ge.genv_genv bSr =
    some (.External (.EF_external Statement.nameSysread Statement.sigSysread) [tptr tvuchar, tlong] tlong
      cc_default)
  public_ib : Genv.public_symbol ge.genv_genv ib = true
  volatile_ib : Genv.block_is_volatile ge.genv_genv bIb = true

section
variable {ge : genv} {sr ib : ident}

/-- `nv_sysread(nv_inbuf, nvCap)` returning `r`. -/
def sysreadSpec (bIb : block) (ib : ident) (r : Nat) : FunSpec where
  pre args _ := args = [.Vptr bIb Ptrofs.zero, .Vlong (lr nvCap)]
  post _ m t v m' := t = [readEv ib r] ∧ v = .Vlong (lr r) ∧ m' = m

theorem sysread_satisfies (E : InEnv ge sr ib) (r : Nat) :
    Satisfies Statement.xi ge
      (.External (.EF_external Statement.nameSysread Statement.sigSysread) [tptr tvuchar, tlong] tlong
        cc_default) (sysreadSpec E.bIb ib r) :=
  satisfies_external fun args m hargs => by
    subst hargs
    refine ⟨[readEv ib r], .Vlong (lr r), m, ?_, rfl, rfl, rfl⟩
    show Statement.extSem _ _ _ _ _ _ _ _
    simp only [Statement.extSem, and_self, ite_true]
    exact .intro _ m E.bIb Ptrofs.zero ib _ (.EVlong (lr r)) (.Vlong (lr r))
      (.ev_match_ptr _ _ _ E.public_ib E.find_ib) (.ev_match_long _)

theorem lval_ib (E : InEnv ge sr ib) :
    Exec.lvalOfVar ge empty_env ib tyIb = some (E.bIb, Ptrofs.zero, .Full) := by
  simp [Exec.lvalOfVar, empty_env, E.find_ib]

theorem deref_ib (m : mem) (b : block) (o : ptrofs) :
    Exec.derefLoc tyIb m b o .Full = some (.Vptr b o) := rfl

theorem eval_ib (E : InEnv ge sr ib) (le : temp_env) (m : mem) :
    Exec.evalExpr ge empty_env le m (.Evar ib tyIb) = some (.Vptr E.bIb Ptrofs.zero) := by
  simp only [Exec.evalExpr, lval_ib E, deref_ib]

/-- `t = nv_sysread(nv_inbuf, NV_CAP)` returning `r`. -/
theorem wp_sysread (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    (t : ident) (r : Nat)
    (hQ : Q.normal [readEv ib r] empty_env (PTree.set t (.Vlong (lr r)) le) m) :
    Wp Statement.xi ge f (.Scall (some t) (.Evar sr tySr) [.Evar ib tyIb, ci 32768 tint]) Q
      empty_env le m := by
  refine wp_call (vf := .Vptr E.bSr Ptrofs.zero) (targs := [tptr tvuchar, tlong]) (tres := tlong)
    (cc := cc_default) _ (sysreadSpec E.bIb ib r) (sysread_satisfies E r) rfl
    (by simp [Exec.evalExpr, Exec.lvalOfVar, empty_env, E.find_sr, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ?_ (by simp [Genv.find_funct, E.funct_sr]) rfl rfl ?_
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_ib E, deref_ib, typeof, Rd.cast_ap, Rd.cast_is]
    rw [cast_int_long_ir (by unfold InInt; omega)]
    rfl
  · rintro t' v m' ⟨rfl, rfl, rfl⟩
    exact hQ

/-- `t = nv_inbuf[pos]` returning `b`, then `c = t`. -/
theorem wp_load (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {t : ident} (htc : t ≠ R.c) {pos b : Nat} (hp : pos < 2 ^ 16) (hb : b < 256)
    (hpos : PTree.get R.pos le = some (.Vlong (lr pos)))
    (hQ : ∀ le', PTree.get R.c le' = some (.Vint (ir b)) →
      (∀ x, x ≠ R.c → x ≠ t → PTree.get x le' = PTree.get x le) →
      Q.normal [byteEv ib pos b] empty_env le' m) :
    Wp Statement.xi ge f (load ib t) Q empty_env le m := by
  unfold load
  apply wp_seq
  apply wp_seq
  apply wp_skip
  simp only [seqPost, Post.after]
  refine wp_builtin (vargs := [.Vptr E.bIb (Ptrofs.repr (zOfInt pos))]) (t := [byteEv ib pos b])
    (vres := Val.load_result .Mint8unsigned (.Vint (ir b))) (m' := m) ?_ ?_ ?_
  · simp only [Exec.evalExprlist, Exec.evalExpr, Exec.evalLvalue, lval_ib E, deref_ib, hpos, typeof,
      Rd.add_as, Rd.ofs_pos, Exec.cast_pp]
  · exact volatile_load_sem_intro _ _ _ _ _ (volatile_load_vol _ m E.bIb _ ib (.EVint (ir b)) _
      E.volatile_ib E.find_ib (.ev_match_int _))
  simp only [set_opttemp, seqPost, Post.after]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  rw [show Val.load_result .Mint8unsigned (.Vint (ir b)) = .Vint (Lib.Integers.Int.zero_ext (zOfInt 8) (ir b))
    from rfl, Rd.zext8_ir hb]
  refine hQ _ (temps_gss _ _ _) fun x h1 h2 => ?_
  rw [temps_gso _ _ h1, temps_gso _ _ h2]

/-! ## The cursor in the temporaries -/

/-- `pos` and `len` hold the cursor. -/
def PL (le : temp_env) (pos len : Nat) : Prop :=
  PTree.get R.pos le = some (.Vlong (lr pos)) ∧ PTree.get R.len le = some (.Vlong (lr len))

/-- After the trace `t` from `σ0`, the cursor is at `(pos, len)` with `rem` to go. -/
def At (ib : ident) (σ0 : InState) (t : trace) (pos len : Nat) (rem : List Nat) : Prop :=
  ∃ σ, inRunS σ0 t = some σ ∧ SysOK ib ib t ∧ Cursor ib σ pos len rem

theorem At.le {σ0 : InState} {t : trace} {pos len : Nat} {rem : List Nat}
    (h : At ib σ0 t pos len rem) : pos ≤ len ∧ len ≤ 32768 :=
  let ⟨_, _, _, hc⟩ := h; hc.le

theorem At.e0 {σ0 : InState} {t : trace} {pos len : Nat} {rem : List Nat}
    (h : At ib σ0 t pos len rem) : At ib σ0 (t ++ E0) pos len rem := by
  rw [append_E0]; exact h

/-- Decide a condition by `omega`. -/
macro "ifc" : tactic => `(tactic| first
  | rw [if_pos (by omega)]
  | rw [if_neg (by omega)]
  | rw [if_pos (by simp; omega)]
  | rw [if_neg (by simp; omega)])

/-- Steps of straight-line code, evaluating with the given facts. -/
macro "rdx" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| repeat (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])
  | (apply wp_set_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, Rd.eq_ss, Rd.le_si, Rd.lt_ss, Rd.add_si, Rd.mul_ui,
      Rd.sub_uu, Rd.gt_uiui, Rd.cast_is, Rd.cast_su, Rd.cast_us, Rd.cast_ss, Rd.cast_iui, Rd.cast_us_i,
      Rd.lr_incr, Rd.cast_ir0, Rd.byte_eq, Rd.byte_lt, Rd.byte_gt, Rd.not_digit_ltu, Rd.lr_digit,
      Rd.lr_neg, Rd.cast_ib_ofbool, Rd.notbool_ofbool, Rd.cast_ib_zero, Rd.one_ne_zero, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
      ite_true, ite_false, Bool.false_eq_true, reduceIte])
  | (apply wp_if_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, Rd.eq_ss, Rd.le_si, Rd.lt_ss, Rd.add_si, Rd.mul_ui,
      Rd.sub_uu, Rd.gt_uiui, Rd.cast_is, Rd.cast_su, Rd.cast_us, Rd.cast_ss, Rd.cast_iui, Rd.cast_us_i,
      Rd.lr_incr, Rd.cast_ir0, Rd.byte_eq, Rd.byte_lt, Rd.byte_gt, Rd.not_digit_ltu, Rd.lr_digit,
      Rd.lr_neg, Rd.cast_ib_ofbool, Rd.notbool_ofbool, Rd.cast_ib_zero, Rd.one_ne_zero, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
      ite_true, ite_false, Bool.false_eq_true, reduceIte])))

/-- Exactly one step of straight-line code, evaluating with the given facts. -/
macro "rds" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])
  | (apply wp_set_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, Rd.eq_ss, Rd.le_si, Rd.lt_ss, Rd.add_si, Rd.mul_ui,
      Rd.sub_uu, Rd.gt_uiui, Rd.cast_is, Rd.cast_su, Rd.cast_us, Rd.cast_ss, Rd.cast_iui, Rd.cast_us_i,
      Rd.lr_incr, Rd.cast_ir0, Rd.byte_eq, Rd.byte_lt, Rd.byte_gt, Rd.not_digit_ltu, Rd.lr_digit,
      Rd.lr_neg, Rd.cast_ib_ofbool, Rd.notbool_ofbool, Rd.cast_ib_zero, Rd.one_ne_zero, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
      ite_true, ite_false, Bool.false_eq_true, reduceIte])
  | (apply wp_if_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, Rd.eq_ss, Rd.le_si, Rd.lt_ss, Rd.add_si, Rd.mul_ui,
      Rd.sub_uu, Rd.gt_uiui, Rd.cast_is, Rd.cast_su, Rd.cast_us, Rd.cast_ss, Rd.cast_iui, Rd.cast_us_i,
      Rd.lr_incr, Rd.cast_ir0, Rd.byte_eq, Rd.byte_lt, Rd.byte_gt, Rd.not_digit_ltu, Rd.lr_digit,
      Rd.lr_neg, Rd.cast_ib_ofbool, Rd.notbool_ofbool, Rd.cast_ib_zero, Rd.one_ne_zero, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
      ite_true, ite_false, Bool.false_eq_true, reduceIte])))

theorem flatten_ne_nil {rest : List (List Nat)} (h : rest.flatten ≠ []) :
    ∃ c r, rest = c :: r := by
  cases rest with
  | nil => exact absurd rfl h
  | cons c r => exact ⟨c, r, rfl⟩

/-- The refill before a byte the parse needs: `nv_fail` is not called. -/
theorem wp_refill (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {fl t : ident} (htp : t ≠ R.pos) (htl : t ≠ R.len)
    {σ0 : InState} {t0 : trace} {pos len : Nat} {rem : List Nat}
    (hA : At ib σ0 t0 pos len rem) (hne : rem ≠ []) (hPL : PL le pos len)
    (hQ : ∀ tr le' pos' len', At ib σ0 (t0 ++ tr) pos' len' rem → pos' < len' → PL le' pos' len' →
      (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ t → PTree.get x le' = PTree.get x le) →
      Q.normal tr empty_env le' m) :
    Wp Statement.xi ge f (refill sr fl ib t) Q empty_env le m := by
  obtain ⟨σ, hrun, hok, hc⟩ := hA
  obtain ⟨hpl, hln⟩ := hc.le
  have hnv : nvCap = 32768 := rfl
  have h1 := hPL.1
  have h2 := hPL.2
  unfold refill
  rdx [h1, h2, Rd.lr_eq_nat]
  by_cases he : pos = len
  · rw [if_pos he]
    obtain ⟨c, rest, hr⟩ := flatten_ne_nil (cursor_at_end hc he ▸ hne)
    obtain ⟨hrun1, hc1, hcpos, hccap⟩ := cursor_refill hc he hr
    have hcz : c.length ≠ 0 := by omega
    rdx [temps_gss]
    refine wp_sysread E t c.length ?_
    rdx [Rd.lr_le_zero, hcz]
    refine hQ _ _ 0 c.length ⟨_, inRunS_append_of hrun hrun1, hok.append (sysOK_read ib _), hc1⟩ hcpos
      ?_ ?_
    · exact ⟨by simp, by rw [temps_gso _ _ (by decide)]; simp⟩
    · intro x hx1 hx2 hx3
      rw [temps_gso _ _ hx1, temps_gso _ _ hx2, temps_gso _ _ hx3]
  · rw [if_neg he]
    apply wp_skip
    exact hQ E0 le pos len (At.e0 ⟨σ, hrun, hok, hc⟩) (by omega) hPL fun _ _ _ _ => rfl

/-- The refill in the digit loop: at the end of the text, `len = 0` and the
loop ends. -/
theorem wp_refillEof (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {t : ident} (htp : t ≠ R.pos) (htl : t ≠ R.len)
    {σ0 : InState} {t0 : trace} {pos len : Nat} {rem : List Nat}
    (hA : At ib σ0 t0 pos len rem) (hPL : PL le pos len)
    (hQ : ∀ tr le' pos' len', rem ≠ [] → At ib σ0 (t0 ++ tr) pos' len' rem → pos' < len' →
      PL le' pos' len' → (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ t → PTree.get x le' = PTree.get x le) →
      Q.normal tr empty_env le' m)
    (hB : ∀ tr le', rem = [] → At ib σ0 (t0 ++ tr) 0 0 [] → PL le' 0 0 →
      (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ t → PTree.get x le' = PTree.get x le) →
      Q.brk tr empty_env le' m) :
    Wp Statement.xi ge f (refillEof sr ib t) Q empty_env le m := by
  obtain ⟨σ, hrun, hok, hc⟩ := hA
  obtain ⟨hpl, hln⟩ := hc.le
  have hnv : nvCap = 32768 := rfl
  have h1 := hPL.1
  have h2 := hPL.2
  unfold refillEof
  rdx [h1, h2, Rd.lr_eq_nat]
  by_cases he : pos = len
  · rw [if_pos he]
    by_cases hne : rem = []
    · subst hne
      obtain ⟨-, hrest, hrun1, hc1⟩ := cursor_eof hc
      rdx [temps_gss]
      refine wp_sysread E t 0 ?_
      rdx [Rd.lr_le_zero]
      apply wp_break
      refine hB _ _ rfl ⟨_, inRunS_append_of hrun hrun1, hok.append (sysOK_read ib _), hc1⟩ ?_ ?_
      · exact ⟨by rw [temps_gso _ _ (by decide)]; simp, by simp⟩
      · intro x hx1 hx2 hx3
        rw [temps_gso _ _ hx2, temps_gso _ _ hx1, temps_gso _ _ hx2, temps_gso _ _ hx3]
    · obtain ⟨c, rest, hr⟩ := flatten_ne_nil (cursor_at_end hc he ▸ hne)
      obtain ⟨hrun1, hc1, hcpos, hccap⟩ := cursor_refill hc he hr
      have hcz : c.length ≠ 0 := by omega
      rdx [temps_gss]
      refine wp_sysread E t c.length ?_
      rdx [Rd.lr_le_zero, hcz]
      refine hQ _ _ 0 c.length hne ⟨_, inRunS_append_of hrun hrun1, hok.append (sysOK_read ib _), hc1⟩
        hcpos ?_ ?_
      · exact ⟨by simp, by rw [temps_gso _ _ (by decide)]; simp⟩
      · intro x hx1 hx2 hx3
        rw [temps_gso _ _ hx1, temps_gso _ _ hx2, temps_gso _ _ hx3]
  · rw [if_neg he]
    apply wp_skip
    exact hQ E0 le pos len (cursor_ne_nil hc (by omega)) (At.e0 ⟨σ, hrun, hok, hc⟩) (by omega) hPL
      fun _ _ _ _ => rfl

theorem Post.after_after (Q : Post) (a b : trace) : (Q.after a).after b = Q.after (a ++ b) := by
  cases Q
  simp only [Post.after, trace_append_assoc]

theorem Post.after_nil (Q : Post) : Q.after E0 = Q := by
  cases Q
  simp only [Post.after, E0_append]

/-- `pos++`. -/
theorem wp_incr {f : function} {Q : Post} {le : temp_env} {m : mem} {p : Nat}
    (hp : PTree.get R.pos le = some (.Vlong (lr p)))
    (hQ : Q.normal E0 empty_env (PTree.set R.pos (.Vlong (lr (p + 1 : Nat))) le) m) :
    Wp Statement.xi ge f incr Q empty_env le m := by
  rdx [hp]
  simpa using hQ

/-- The next byte: refill if needed, then `c = nv_inbuf[pos]`; `X` follows. -/
theorem wp_fetch (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {fl t1 t2 : ident} (h1p : t1 ≠ R.pos) (h1l : t1 ≠ R.len) (h2c : t2 ≠ R.c) (h2p : t2 ≠ R.pos)
    (h2l : t2 ≠ R.len) {X : statement}
    {σ0 : InState} {t0 : trace} {pos len b : Nat} {rem : List Nat}
    (hA : At ib σ0 t0 pos len (b :: rem)) (hPL : PL le pos len)
    (hX : ∀ tr le' pos' len', At ib σ0 (t0 ++ tr) (pos' + 1) len' rem → PL le' pos' len' →
      PTree.get R.c le' = some (.Vint (ir b)) → b < 256 →
      (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ t1 → x ≠ t2 → PTree.get x le' = PTree.get x le) →
      Wp Statement.xi ge f X (Q.after tr) empty_env le' m) :
    Wp Statement.xi ge f (.Ssequence (refill sr fl ib t1) (.Ssequence (load ib t2) X)) Q empty_env le m := by
  apply wp_seq
  refine wp_refill E h1p h1l hA (List.cons_ne_nil _ _) hPL ?_
  intro tr1 le1 pos1 len1 hA1 hlt1 hPL1 hfr1
  simp only [seqPost]
  obtain ⟨σ1, hrun1, hok1, hc1⟩ := hA1
  obtain ⟨hcell, hb, hc2⟩ := cursor_load hc1 hlt1
  have hl1 := hc1.le
  have hnv : nvCap = 32768 := rfl
  apply wp_seq
  refine wp_load E h2c (pos := pos1) (by omega) hb hPL1.1 ?_
  intro le2 hc2' hfr2
  simp only [seqPost, Post.after_after]
  refine hX _ le2 pos1 len1 ⟨σ1, ?_, ?_, hc2⟩ ⟨?_, ?_⟩ hc2' hb ?_
  · have := inRunS_append_of hrun1 (inRunS_byte (by omega) hcell)
    exact (List.append_assoc t0 tr1 [byteEv ib pos1 b]) ▸ this
  · have := hok1.append (sysOK_byte ib pos1 b)
    exact (List.append_assoc t0 tr1 [byteEv ib pos1 b]) ▸ this
  · rw [hfr2 _ (by decide) h2p.symm]; exact hPL1.1
  · rw [hfr2 _ (by decide) h2l.symm]; exact hPL1.2
  · intro x hx1 hx2 hx3 hx4 hx5
    rw [hfr2 x hx3 hx5, hfr1 x hx1 hx2 hx4]

/-- `wsTest` at a byte `b`, then the loop's exit test: on to `Q.normal` at a
white-space byte, `Q.brk` at any other. -/
theorem wp_wsTest {f : function} {Q : Post} {le : temp_env} {m : mem} {b : Nat} (hb : b < 256)
    (hc : PTree.get R.c le = some (.Vint (ir b)))
    (hsp : Statement.IsSpace b → ∀ le', (∀ x, x ≠ R.t705 → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m)
    (hns : ¬ Statement.IsSpace b → ∀ le', (∀ x, x ≠ R.t705 → PTree.get x le' = PTree.get x le) →
      Q.brk E0 empty_env le' m) :
    Wp Statement.xi ge f (.Ssequence wsTest
      (.Sifthenelse (.Eunop .Onotbool (.Etempvar R.t705 tint) tint) .Sbreak .Sskip)) Q empty_env le m := by
  unfold wsTest
  rdx [hc]
  by_cases h32 : (b : Int) = 32
  · rw [if_pos h32]
    rdx [temps_gss]
    exact hsp (.inl (by omega)) _ fun x hx => temps_gso _ _ hx
  · rw [if_neg h32]
    rdx [hc]
    by_cases h9 : (b : Int) < 9
    · ifc
      rdx [temps_gss]
      apply wp_break
      exact hns (by unfold Statement.IsSpace; omega) _ fun x hx => temps_gso _ _ hx
    · ifc
      rdx [hc]
      by_cases h13 : 13 < (b : Int)
      · ifc
        apply wp_break
        refine hns (by unfold Statement.IsSpace; omega) _ fun x hx => ?_
        rw [temps_gso _ _ hx, temps_gso _ _ hx]
      · ifc
        apply wp_skip
        refine hsp (by unfold Statement.IsSpace; omega) _ fun x hx => ?_
        rw [temps_gso _ _ hx, temps_gso _ _ hx]

theorem wp_sk_skip {f : function} {s : statement} {Q : Post} {le : temp_env} {m : mem}
    (h : Wp Statement.xi ge f s Q empty_env le m) :
    Wp Statement.xi ge f (.Ssequence (sk .Sskip) s) Q empty_env le m := by
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost]
  apply wp_skip
  simp only [seqPost, Post.after_after, append_E0, Post.after_nil]
  exact h

theorem At.congr {σ0 : InState} {t t' : trace} {pos len : Nat} {rem : List Nat}
    (h : At ib σ0 t pos len rem) (e : t = t') : At ib σ0 t' pos len rem := e ▸ h

theorem tnil_app (a : trace) : (show trace from []) ++ a = a := List.nil_append a

theorem tassoc3 (a b c d : trace) : a ++ (b ++ c) ++ d = a ++ (b ++ (c ++ d)) := by
  rw [trace_append_assoc, trace_append_assoc]

/-- Prove an equation of traces. -/
macro "tassoc" : tactic => `(tactic| first
  | rfl
  | exact List.append_assoc _ _ _
  | exact (List.append_assoc _ _ _).symm
  | exact tassoc3 _ _ _ _)

macro "treq" : tactic => `(tactic| first
  | rfl
  | (simp only [List.append_assoc, List.nil_append, List.append_nil, trace_append_assoc, tapp_nil,
      tnil_app, append_E0, E0_append]; try tassoc; done)
  | (simp only [E0, List.append_assoc, List.append_nil, List.nil_append]; try tassoc; done)
  | exact tassoc3 _ _ _ _)

/-- The white-space loop, over the spaces `sp` to the byte `b`. -/
theorem wp_ws (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem} {fl : ident}
    {σ0 : InState} {t0 : trace} {pos len : Nat} (sp : List Nat) (b : Nat) (more : List Nat)
    (hsp : ∀ s ∈ sp, Statement.IsSpace s) (hb : ¬ Statement.IsSpace b)
    (hA : At ib σ0 t0 pos len (sp ++ b :: more)) (hPL : PL le pos len)
    (hQ : ∀ tr le' pos' len', At ib σ0 (t0 ++ tr) pos' len' more → PL le' pos' len' →
      PTree.get R.c le' = some (.Vint (ir b)) → b < 256 →
      (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ R.t703 → x ≠ R.t704 → x ≠ R.t705 →
        PTree.get x le' = PTree.get x le) →
      Q.normal tr empty_env le' m) :
    Wp Statement.xi ge f (wsLoop sr fl ib) Q empty_env le m := by
  unfold wsLoop
  let I := fun (n : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧ m' = m ∧
    ∃ pre rest p l, sp = pre ++ rest ∧ n = rest.length ∧ At ib σ0 (t0 ++ t) p l (rest ++ b :: more) ∧
      PL le' p l ∧ ∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ R.t703 → x ≠ R.t704 → x ≠ R.t705 →
        PTree.get x le' = PTree.get x le
  refine wp_loop (I := I) (J := fun n t e' le' m' => 0 < n ∧ I (n - 1) t e' le' m') (n := sp.length) ?_ ?_
    ⟨rfl, rfl, [], sp, pos, len, rfl, rfl, hA.congr (by treq), hPL, fun _ _ _ _ _ _ _ => rfl⟩
  · rintro n t e' le' m' ⟨rfl, rfl, pre, rest, p, l, hsplit, rfl, hA', hPL', hfr⟩
    apply wp_sk_skip
    cases rest with
    | nil =>
      refine wp_fetch E (t1 := R.t703) (t2 := R.t704) (by decide) (by decide) (by decide) (by decide)
        (by decide) hA' hPL' ?_
      intro tr le2 p2 l2 hA2 hPL2 hc2 hb2 hfr2
      apply wp_seq
      refine wp_incr hPL2.1 ?_
      simp only [seqPost, Post.after_after]
      refine wp_wsTest hb2 (by rw [temps_gso _ _ (by decide)]; exact hc2) (fun h => absurd h hb) ?_
      intro _ le3 hfr3
      simp only [Post.after]
      refine hQ _ le3 (p2 + 1) l2 (hA2.congr (by treq)) ⟨?_, ?_⟩ ?_ hb2 ?_
      · rw [hfr3 _ (by decide)]; simp
      · rw [hfr3 _ (by decide), temps_gso _ _ (by decide)]; exact hPL2.2
      · rw [hfr3 _ (by decide), temps_gso _ _ (by decide)]; exact hc2
      · intro x hx1 hx2 hx3 hx4 hx5 hx6
        rw [hfr3 x hx6, temps_gso _ _ hx1, hfr2 x hx1 hx2 hx3 hx4 hx5, hfr x hx1 hx2 hx3 hx4 hx5 hx6]
    | cons s rest =>
      have hs : Statement.IsSpace s := hsp s (by rw [hsplit]; simp)
      refine wp_fetch E (t1 := R.t703) (t2 := R.t704) (by decide) (by decide) (by decide) (by decide)
        (by decide) hA' hPL' ?_
      intro tr le2 p2 l2 hA2 hPL2 hc2 hb2 hfr2
      apply wp_seq
      refine wp_incr hPL2.1 ?_
      simp only [seqPost, Post.after_after]
      refine wp_wsTest hb2 (by rw [temps_gso _ _ (by decide)]; exact hc2) ?_ (fun h => absurd hs h)
      intro _ le3 hfr3
      simp only [Post.after]
      refine ⟨by simp, rfl, rfl, pre ++ [s], rest, p2 + 1, l2, by rw [hsplit]; simp, by simp,
        hA2.congr (by treq), ⟨?_, ?_⟩, ?_⟩
      · rw [hfr3 _ (by decide)]; simp
      · rw [hfr3 _ (by decide), temps_gso _ _ (by decide)]; exact hPL2.2
      · intro x hx1 hx2 hx3 hx4 hx5 hx6
        rw [hfr3 x hx6, temps_gso _ _ hx1, hfr2 x hx1 hx2 hx3 hx4 hx5, hfr x hx1 hx2 hx3 hx4 hx5 hx6]
  · rintro n t e' le' m' hJ
    apply wp_skip
    exact ⟨n - 1, by omega, by simpa using hJ.2⟩

theorem At.load {σ0 : InState} {t : trace} {p l b : Nat} {rem : List Nat}
    (h : At ib σ0 t p l (b :: rem)) (hlt : p < l) :
    At ib σ0 (t ++ (show trace from [byteEv ib p b])) (p + 1) l rem ∧ b < 256 := by
  obtain ⟨σ, hrun, hok, hc⟩ := h
  obtain ⟨hcell, hb, hc2⟩ := cursor_load hc hlt
  have hl := hc.le
  have hnv : nvCap = 32768 := rfl
  exact ⟨⟨σ, inRunS_append_of hrun (inRunS_byte (by omega) hcell), hok.append (sysOK_byte _ _ _), hc2⟩, hb⟩

/-- The sign, at `+` or `-`: `k = (c == '-')`, then the next byte `d`. -/
theorem wp_sign (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem} {fl : ident}
    {σ0 : InState} {t0 : trace} {pos len : Nat} {b d : Nat} {rem : List Nat}
    (hb : b = 43 ∨ b = 45) (hc : PTree.get R.c le = some (.Vint (ir b)))
    (hA : At ib σ0 t0 pos len (d :: rem)) (hPL : PL le pos len)
    (hQ : ∀ tr le' pos' len', At ib σ0 (t0 ++ tr) pos' len' rem → PL le' pos' len' →
      PTree.get R.c le' = some (.Vint (ir d)) → d < 256 →
      PTree.get R.k le' = some (Val.of_bool (decide ((b : Int) = 45))) →
      (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ R.k → x ≠ R.t706 → x ≠ R.t707 → x ≠ R.t708 →
        PTree.get x le' = PTree.get x le) →
      Q.normal tr empty_env le' m) :
    Wp Statement.xi ge f (signS sr fl ib) Q empty_env le m := by
  unfold signS
  have hb256 : b < 256 := by omega
  have hnv : nvCap = 32768 := rfl
  rdx [hc]
  have tail : ∀ v8 : Common.Values.val,
      Wp Statement.xi ge f (refill sr fl ib R.t706)
        (seqPost Statement.xi ge f (.Ssequence (load ib R.t707) incr) (Q.after E0)) empty_env
        (PTree.set R.k (Val.of_bool (decide ((b : Int) = 45))) (PTree.set R.t708 v8 le)) m := by
    intro v8
    refine wp_refill E (t := R.t706) (by decide) (by decide) hA (List.cons_ne_nil _ _) ⟨?_, ?_⟩ ?_
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hPL.1
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hPL.2
    intro tr1 le1 p1 l1 hA1 hlt1 hPL1 hfr1
    simp only [seqPost]
    apply wp_seq
    obtain ⟨hA2, hd⟩ := hA1.load hlt1
    have hl1 := hA1.le
    refine wp_load E (by decide) (pos := p1) (by omega) hd hPL1.1 ?_
    intro le2 hc2 hfr2
    simp only [seqPost, Post.after_after]
    refine wp_incr (p := p1) (by rw [hfr2 _ (by decide) (by decide)]; exact hPL1.1) ?_
    simp only [Post.after]
    refine hQ _ _ (p1 + 1) l1 (hA2.congr (by treq)) ⟨by simp, ?_⟩ ?_ hd ?_ ?_
    · rw [temps_gso _ _ (by decide), hfr2 _ (by decide) (by decide)]; exact hPL1.2
    · rw [temps_gso _ _ (by decide)]; exact hc2
    · rw [temps_gso _ _ (by decide), hfr2 _ (by decide) (by decide),
        hfr1 _ (by decide) (by decide) (by decide)]
      simp
    · intro x hx1 hx2 hx3 hx4 hx5 hx6 hx7
      rw [temps_gso _ _ hx1, hfr2 x hx3 hx6, hfr1 x hx1 hx2 hx5, temps_gso _ _ hx4, temps_gso _ _ hx7]
  rcases hb with rfl | rfl
  · rw [if_neg (by decide)]
    rdx [hc]
    exact tail _
  · rw [if_pos (by decide)]
    rdx [hc]
    exact tail _

/-- The sign, at a digit: nothing. -/
theorem wp_sign_digit {f : function} {Q : Post} {le : temp_env} {m : mem} {sr fl : ident} {b : Nat}
    (hb : Statement.IsDigit b) (hc : PTree.get R.c le = some (.Vint (ir b)))
    (hQ : ∀ le', (∀ x, x ≠ R.t708 → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m) :
    Wp Statement.xi ge f (signS sr fl ib) Q empty_env le m := by
  unfold signS
  unfold Statement.IsDigit at hb
  have hb256 : b < 256 := by omega
  rdx [hc]
  ifc
  rdx [hc]
  ifc
  apply wp_skip
  exact hQ _ fun x hx => temps_gso _ _ hx

/-- The digit check, at a digit: `nv_fail` is not called. -/
theorem wp_chk {f : function} {Q : Post} {le : temp_env} {m : mem} {fl : ident} {b : Nat}
    (hb : Statement.IsDigit b) (hc : PTree.get R.c le = some (.Vint (ir b)))
    (hQ : Q.normal E0 empty_env le m) :
    Wp Statement.xi ge f (chkS fl) Q empty_env le m := by
  unfold chkS
  unfold Statement.IsDigit at hb
  have hb256 : b < 256 := by omega
  rdx [hc]
  ifc
  apply wp_skip
  exact hQ

/-- The value of decimal digits `ds` after `V`, as `v = v * 10 + (c - '0')` computes it. -/
def dval (V : Int) (ds : List Nat) : Int := ds.foldl (fun (v : Int) (b : Nat) => v * 10 + ((b : Int) - 48)) V

theorem dval_snoc (V : Int) (ds : List Nat) (d : Nat) :
    dval V (ds ++ [d]) = dval V ds * 10 + ((d : Int) - 48) := by
  simp [dval, List.foldl_append]

theorem digitsValue_dval (ds : List Nat) (h : ∀ d ∈ ds, Statement.IsDigit d) :
    (Statement.digitsValue ds : Int) = dval 0 ds := by
  have key : ∀ (a : Nat), ((ds.foldl (fun (v : Nat) (b : Nat) => 10 * v + (b - 48)) a : Nat) : Int) =
      dval (a : Int) ds := by
    induction ds with
    | nil => intro a; rfl
    | cons d ds ih =>
      intro a
      have hd := h d (by simp); unfold Statement.IsDigit at hd
      simp only [List.foldl_cons]
      rw [ih (fun x hx => h x (by simp [hx]))]
      show dval _ ds = dval _ ds
      rw [show ((10 * a + (d - 48) : Nat) : Int) = (a : Int) * 10 + ((d : Int) - 48) by omega]
  exact key 0

/-- The digit loop, over the digits `d0 :: ds` (the first in `c`), then the
text `after`: a byte that is not a digit (consumed) or the end of the text. -/
theorem wp_dl (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {σ0 : InState} {t0 : trace} {pos len : Nat} (V : Int) (d0 : Nat) (ds : List Nat)
    (hdig : ∀ d ∈ d0 :: ds, Statement.IsDigit d) (after rem' : List Nat)
    (hafter : (∃ c', after = c' :: rem' ∧ ¬ Statement.IsDigit c') ∨ (after = [] ∧ rem' = []))
    (hA : At ib σ0 t0 pos len (ds ++ after)) (hPL : PL le pos len)
    (hc : PTree.get R.c le = some (.Vint (ir d0))) (hv : PTree.get R.v le = some (.Vlong (lr V)))
    (hQ : ∀ tr le' pos' len', At ib σ0 (t0 ++ tr) pos' len' rem' → PL le' pos' len' →
      PTree.get R.v le' = some (.Vlong (lr (dval V (d0 :: ds)))) →
      (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ R.v → x ≠ R.t709 → x ≠ R.t710 →
        PTree.get x le' = PTree.get x le) →
      Q.normal tr empty_env le' m) :
    Wp Statement.xi ge f (dlLoop sr ib) Q empty_env le m := by
  unfold dlLoop
  have hnv : nvCap = 32768 := rfl
  let I := fun (n : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧ m' = m ∧
    ∃ (pre : List Nat) (d : Nat) (rest : List Nat) (p l : Nat), d0 :: ds = pre ++ d :: rest ∧
      n = rest.length ∧
      At ib σ0 (t0 ++ t) p l (rest ++ after) ∧ PL le' p l ∧
      PTree.get R.c le' = some (.Vint (ir d)) ∧ PTree.get R.v le' = some (.Vlong (lr (dval V pre))) ∧
      ∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ R.v → x ≠ R.t709 → x ≠ R.t710 →
        PTree.get x le' = PTree.get x le
  refine wp_loop (I := I) (J := fun n t e' le' m' => 0 < n ∧ I (n - 1) t e' le' m') (n := ds.length) ?_ ?_
    ⟨rfl, rfl, [], d0, ds, pos, len, rfl, rfl, hA.congr (by treq), hPL, hc, hv,
      fun _ _ _ _ _ _ _ => rfl⟩
  · rintro n t e' le' m' ⟨rfl, rfl, pre, d, rest, p, l, hsplit, rfl, hA', hPL', hc', hv', hfr⟩
    have hd : Statement.IsDigit d := hdig d (by rw [hsplit]; simp)
    have hd' := hd
    unfold Statement.IsDigit at hd'
    have hd256 : d < 256 := by omega
    apply wp_sk_skip
    rds [hc', hv']; rds [hc', hv']; rds [hc', hv']; rds [hc', hv']
    rw [← dval_snoc]
    have hP1 : PTree.get R.pos (PTree.set R.v (.Vlong (lr (dval V (pre ++ [d])))) le') = some (.Vlong (lr p)) := by
      rw [temps_gso _ _ (by decide)]; exact hPL'.1
    have hP2 : PTree.get R.len (PTree.set R.v (.Vlong (lr (dval V (pre ++ [d])))) le') = some (.Vlong (lr l)) := by
      rw [temps_gso _ _ (by decide)]; exact hPL'.2
    apply wp_seq
    refine wp_refillEof E (t := R.t709) (by decide) (by decide) hA' ⟨hP1, hP2⟩ ?_ ?_
    · intro tr1 le1 p1 l1 hne hA1 hlt1 hPL1 hfr1
      simp only [seqPost]
      obtain ⟨b, more, hbm⟩ : ∃ b more, rest ++ after = b :: more := by
        cases h : rest ++ after with
        | nil => exact absurd h hne
        | cons b more => exact ⟨b, more, rfl⟩
      rw [hbm] at hA1
      obtain ⟨hA2, hb⟩ := hA1.load hlt1
      have hl1 := hA1.le
      apply wp_seq
      refine wp_load E (t := R.t710) (by decide) (pos := p1) (by omega) hb hPL1.1 ?_
      intro le2 hc2 hfr2
      simp only [seqPost, Post.after_after]
      apply wp_seq
      refine wp_incr (p := p1) (by rw [hfr2 _ (by decide) (by decide)]; exact hPL1.1) ?_
      simp only [seqPost, Post.after_after]
      have hc3 : PTree.get R.c (PTree.set R.pos (.Vlong (lr (p1 + 1 : Nat))) le2) = some (.Vint (ir b)) := by
        rw [temps_gso _ _ (by decide)]; exact hc2
      have hfr3 : ∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ R.v → x ≠ R.t709 → x ≠ R.t710 →
          PTree.get x (PTree.set R.pos (.Vlong (lr (p1 + 1 : Nat))) le2) = PTree.get x le := by
        intro x hx1 hx2 hx3 hx4 hx5 hx6
        rw [temps_gso _ _ hx1, hfr2 x hx3 hx6, hfr1 x hx1 hx2 hx5, temps_gso _ _ hx4,
          hfr x hx1 hx2 hx3 hx4 hx5 hx6]
      have hPL3 : PL (PTree.set R.pos (.Vlong (lr (p1 + 1 : Nat))) le2) (p1 + 1) l1 :=
        ⟨by simp, by rw [temps_gso _ _ (by decide), hfr2 _ (by decide) (by decide)]; exact hPL1.2⟩
      by_cases hdb : Statement.IsDigit b
      · have hdb' := hdb
        unfold Statement.IsDigit at hdb'
        obtain ⟨b', rest', rfl, hbr⟩ : ∃ b' rest', rest = b' :: rest' ∧ b' = b := by
          cases rest with
          | cons b' rest' => exact ⟨b', rest', rfl, (List.cons.inj hbm).1⟩
          | nil =>
            simp only [List.nil_append] at hbm
            rcases hafter with ⟨c', rfl, hc'⟩ | ⟨rfl, -⟩
            · exact absurd ((List.cons.inj hbm).1 ▸ hdb) hc'
            · exact absurd hbm (List.cons_ne_nil _ _).symm
        subst hbr
        have hmore : more = rest' ++ after := (List.cons.inj hbm).2.symm
        subst hmore
        rdx [hc3]
        ifc
        apply wp_skip
        simp only [Post.after]
        refine ⟨by simp, rfl, rfl, pre ++ [d], b', rest', p1 + 1, l1, by rw [hsplit]; simp, by simp,
          hA2.congr (by treq), hPL3, hc3, ?_, hfr3⟩
        rw [temps_gso _ _ (by decide), hfr2 _ (by decide) (by decide), hfr1 _ (by decide) (by decide)
          (by decide)]
        simp
      · have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b' rest' => exact absurd (hdig b' (by rw [hsplit]; simp) |> ((List.cons.inj hbm).1 ▸ ·)) hdb
        subst hrest
        simp only [List.nil_append] at hbm
        have hrem : more = rem' := by
          rcases hafter with ⟨c', rfl, -⟩ | ⟨rfl, -⟩
          · exact (List.cons.inj hbm).2.symm
          · exact absurd hbm (List.cons_ne_nil _ _).symm
        subst hrem
        have hb' := hdb
        unfold Statement.IsDigit at hb'
        rdx [hc3]
        ifc
        apply wp_break
        simp only [Post.after]
        refine hQ _ _ (p1 + 1) l1 (hA2.congr (by treq)) hPL3 ?_ hfr3
        rw [temps_gso _ _ (by decide), hfr2 _ (by decide) (by decide), hfr1 _ (by decide) (by decide)
          (by decide), temps_gss, hsplit]
    · intro tr1 le1 hnil hA1 hPL1 hfr1
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
      have hrem : rem' = [] := by
        rcases hafter with ⟨c', h, -⟩ | ⟨-, h⟩
        · exact absurd h (List.cons_ne_nil _ _).symm
        · exact h
      subst hrem
      simp only [seqPost, Post.after]
      refine hQ _ _ 0 0 (hA1.congr (by treq)) hPL1 ?_ ?_
      · rw [hfr1 _ (by decide) (by decide) (by decide), temps_gss, hsplit]
      · intro x hx1 hx2 hx3 hx4 hx5 hx6
        rw [hfr1 x hx1 hx2 hx5, temps_gso _ _ hx4, hfr x hx1 hx2 hx3 hx4 hx5 hx6]
  · rintro n t e' le' m' hJ
    apply wp_skip
    exact ⟨n - 1, by omega, by simpa using hJ.2⟩

end

end NautyVerified.Proofs.IO
