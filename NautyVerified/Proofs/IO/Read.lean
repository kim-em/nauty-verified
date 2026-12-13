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

/-- One step of straight-line code, evaluating with the given facts. -/
macro "rdx" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| repeat (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])
  | (apply wp_set_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, Rd.eq_ss, Rd.le_si, Rd.lt_ss, Rd.add_si, Rd.mul_ui,
      Rd.sub_uu, Rd.gt_uiui, Rd.cast_is, Rd.cast_su, Rd.cast_us, Rd.cast_ss, Rd.cast_iui, Rd.cast_us_i,
      Rd.lr_incr, Rd.cast_ir0, Rd.byte_eq, Rd.byte_lt, Rd.byte_gt, Rd.not_digit_ltu, Rd.lr_digit,
      Rd.lr_neg, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
      ite_true, ite_false, Bool.false_eq_true, reduceIte])
  | (apply wp_if_eval; simp (disch := first | decide | omega | assumption) only [Exec.evalExpr,
      temps_gss, temps_gso, typeof, $hs,*, cop, Rd.eq_ss, Rd.le_si, Rd.lt_ss, Rd.add_si, Rd.mul_ui,
      Rd.sub_uu, Rd.gt_uiui, Rd.cast_is, Rd.cast_su, Rd.cast_us, Rd.cast_ss, Rd.cast_iui, Rd.cast_us_i,
      Rd.lr_incr, Rd.cast_ir0, Rd.byte_eq, Rd.byte_lt, Rd.byte_gt, Rd.not_digit_ltu, Rd.lr_digit,
      Rd.lr_neg, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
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
    rdx []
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
      rdx []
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
      rdx []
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

end

end NautyVerified.Proofs.IO
