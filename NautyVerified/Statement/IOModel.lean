import CompCert4Lean.Prototype.Main
import CompCert4Lean.Common.Behaviors

/-!
# The block I/O model

The verified program's only external calls are the trusted shim's
(`c/harness/nv_sys.h`, implemented by `c/harness/io_stdio.c`):

* `long nv_sysread(volatile unsigned char *buf, long cap)`: recorded as a
  system-call event with the buffer (a global and an offset) and `cap` as
  arguments and any `long` as result. Memory is unchanged: the buffer is
  volatile, so the program sees its bytes only through volatile loads, which
  CompCert records as events too. The shim is `read(0, buf, cap)`.
* `void nv_syswrite(volatile unsigned char *buf, long len)`: recorded the same
  way, with any `int` as the (ignored) result. The shim writes the `len`
  bytes at `buf` to standard output.

`Consistent` and `writes` in `Statement/Harness.lean` give these events and
the volatile byte loads and stores their meaning. `nv_fail` has no model: a
call gets stuck, and the theorems show valid input never reaches it. These
are the semantics `xi` gives external calls. -/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Behaviors CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers

abbrev RString := Foundation.RocqString.Rocq.Coq.Strings.String.string

def nameSysread : RString := Prototype.rocqString "nv_sysread"
def nameSyswrite : RString := Prototype.rocqString "nv_syswrite"

/-- `nv_sysread(buf, cap)`, for `buf` the address of a public global: returns
any `long` (any value of that type, as receptiveness requires), recorded with
the global, the offset and `cap`. -/
inductive SysreadStep : Senv.t → List val → Common.Memory.mem → trace → val → Common.Memory.mem → Prop
  where
  | intro (ge : Senv.t) (m : Common.Memory.mem) (b : Common.Values.block) (ofs : Lib.Integers.ptrofs)
      (id : Common.AST.ident) (cap : Lib.Integers.int64) (ev : eventval) (v : val)
      (h : eventval_match ge (.EVptr_global id ofs) Common.AST.Tptr (.Vptr b ofs))
      (hr : eventval_match ge ev .Tlong v) :
      SysreadStep ge [.Vptr b ofs, .Vlong cap] m
        [.Event_syscall nameSysread [.EVptr_global id ofs, .EVlong cap] ev] v m

/-- `nv_syswrite(buf, len)`, for `buf` the address of a public global:
recorded with the global, the offset and `len`; the event's (ignored) result
is any `int`. -/
inductive SyswriteStep : Senv.t → List val → Common.Memory.mem → trace → val → Common.Memory.mem → Prop
  where
  | intro (ge : Senv.t) (m : Common.Memory.mem) (b : Common.Values.block) (ofs : Lib.Integers.ptrofs)
      (id : Common.AST.ident) (len : Lib.Integers.int64) (r : Lib.Integers.int)
      (h : eventval_match ge (.EVptr_global id ofs) Common.AST.Tptr (.Vptr b ofs)) :
      SyswriteStep ge [.Vptr b ofs, .Vlong len] m
        [.Event_syscall nameSyswrite [.EVptr_global id ofs, .EVlong len] (.EVint r)] .Vundef m

def sysreadSem : extcall_sem := SysreadStep
def syswriteSem : extcall_sem := SyswriteStep

/-- The signatures `nv_sys.h` declares: `long nv_sysread(volatile unsigned char *, long)`,
`void nv_syswrite(volatile unsigned char *, long)`. -/
def sigSysread : Common.AST.signature :=
  { sig_args := [.Xptr, .Xlong], sig_res := .Xlong, sig_cc := Common.AST.cc_default }
def sigSyswrite : Common.AST.signature :=
  { sig_args := [.Xptr, .Xlong], sig_res := .Xvoid, sig_cc := Common.AST.cc_default }

/-- No behaviour: a call gets stuck. -/
def noSem : extcall_sem := fun _ _ _ _ _ _ => False

/-- The external functions: `nv_sysread` and `nv_syswrite` at their declared
signatures, and nothing else. -/
def extSem (name : RString) (sg : Common.AST.signature) : extcall_sem :=
  if name = nameSysread ∧ sg = sigSysread then sysreadSem
  else if name = nameSyswrite ∧ sg = sigSyswrite then syswriteSem
  else noSem

theorem empty_properties (sg : Common.AST.signature) : extcall_properties noSem sg := by
  constructor <;> intros <;> simp_all [noSem]

theorem sysread_properties : extcall_properties sysreadSem sigSysread := by
  constructor
  · intro _ _ _ _ _ _ hs
    cases hs with
    | intro _ b ofs id x ev v h hr =>
      have := eventval_match_type _ _ _ _ hr
      cases hr <;> simp_all [sigSysread, Val.has_rettype, Val.has_type, Common.AST.Tptr]
  · intro ge1 ge2 _ _ _ _ _ heq hs
    cases hs with
    | intro _ b ofs id x ev v h hr =>
      exact .intro _ _ _ _ _ _ _ _ (eventval_match_preserved ge1 ge2 heq.2.1 heq.1 _ _ _ h)
        (eventval_match_preserved ge1 ge2 heq.2.1 heq.1 _ _ _ hr)
  · intro _ _ _ _ _ _ _ hs h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ hs _ h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ _ hs _ h _; cases hs; exact h
  · intro ge _ _ _ _ _ m1' vargs' hs hext hld
    cases hs with
    | intro _ b ofs id x ev v h hr =>
      cases hld with
      | lessdef_list_cons _ _ _ _ h1 h2 =>
        cases h2 with
        | lessdef_list_cons _ _ _ _ h3 h4 =>
          cases h4
          cases h1; cases h3
          exact ⟨_, m1', .intro _ _ _ _ _ _ _ _ h hr, .lessdef_refl _, hext,
            Common.Memory.Mem.unchanged_on_refl _ _⟩
  · intro ge1 ge2 _ _ _ _ _ f m1' vargs' hsi hs hinj hvi
    cases hs with
    | intro _ b ofs id x ev v h hr =>
      cases hvi with
      | inject_list_cons _ _ _ _ h1 h2 =>
        cases h2 with
        | inject_list_cons _ _ _ _ h3 h4 =>
          cases h4
          cases h3
          have hm2 := eventval_match_inject f ge1 ge2 hsi _ _ _ _ h h1
          obtain ⟨v2, hv2, hvi2⟩ := eventval_match_inject_2 f ge1 ge2 hsi _ _ _ hr
          cases hm2 with
          | ev_match_ptr _ b2 _ hp hf =>
            exact ⟨f, v2, m1', .intro _ _ _ _ _ _ _ _ (.ev_match_ptr _ b2 _ hp hf) hv2, hvi2, hinj,
              Common.Memory.Mem.unchanged_on_refl _ _, Common.Memory.Mem.unchanged_on_refl _ _,
              Common.Values.inject_incr_refl f, fun _ _ _ h1 h2 => by simp_all⟩
  · intro _ _ _ _ _ _ hs; cases hs; simp
  · intro ge _ m _ _ _ t2 hs hmt
    cases hs with
    | intro _ b ofs id x ev v h hr =>
      cases hmt with
      | match_traces_syscall _ _ _ res2 _ hv2 hty =>
        obtain ⟨v2, hm2⟩ := eventval_match_receptive ge ev _ _ res2 hr
          (eventval_match_valid _ _ _ _ hr) hv2 hty
        exact ⟨v2, _, .intro _ _ _ _ _ _ _ _ h hm2⟩
  · intro ge _ m _ _ _ _ _ _ hs1 hs2
    cases hs1 with
    | intro _ b ofs id1 x ev1 v1 h1 hr1 =>
      cases hs2 with
      | intro _ _ _ id2 _ ev2 v2 h2 hr2 =>
        have hid : id1 = id2 := by
          cases h1 with
          | ev_match_ptr _ _ _ _ f1 =>
            cases h2 with
            | ev_match_ptr _ _ _ _ f2 => exact ge.find_symbol_injective _ _ f1 f2
        subst hid
        refine ⟨.match_traces_syscall _ _ _ _ (eventval_match_valid _ _ _ _ hr1)
          (eventval_match_valid _ _ _ _ hr2) (eventval_match_same_type _ _ _ _ _ _ hr1 hr2),
          fun he => ?_⟩
        have he' : ev1 = ev2 := by
          injection he with h; injection h
        subst he'
        exact ⟨eventval_match_determ_1 _ _ _ _ _ hr1 hr2, rfl⟩

theorem syswrite_properties : extcall_properties syswriteSem sigSyswrite := by
  constructor
  · intro _ _ _ _ _ _ hs; cases hs; simp [sigSyswrite, Val.has_rettype]
  · intro ge1 ge2 _ _ _ _ _ heq hs
    cases hs with
    | intro _ b ofs id x r h =>
      exact .intro _ _ _ _ _ _ _ (eventval_match_preserved ge1 ge2 heq.2.1 heq.1 _ _ _ h)
  · intro _ _ _ _ _ _ _ hs h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ hs _ h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ _ hs _ h _; cases hs; exact h
  · intro ge _ _ _ _ _ m1' vargs' hs hext hld
    cases hs with
    | intro _ b ofs id x r h =>
      cases hld with
      | lessdef_list_cons _ _ _ _ h1 h2 =>
        cases h2 with
        | lessdef_list_cons _ _ _ _ h3 h4 =>
          cases h4
          cases h1; cases h3
          exact ⟨_, m1', .intro _ _ _ _ _ _ _ h, .lessdef_refl _, hext,
            Common.Memory.Mem.unchanged_on_refl _ _⟩
  · intro ge1 ge2 _ _ _ _ _ f m1' vargs' hsi hs hinj hvi
    cases hs with
    | intro _ b ofs id x r h =>
      cases hvi with
      | inject_list_cons _ _ _ _ h1 h2 =>
        cases h2 with
        | inject_list_cons _ _ _ _ h3 h4 =>
          cases h4
          cases h3
          have hm2 := eventval_match_inject f ge1 ge2 hsi _ _ _ _ h h1
          cases hm2 with
          | ev_match_ptr _ b2 _ hp hf =>
            exact ⟨f, _, m1', .intro _ _ _ _ _ _ _ (.ev_match_ptr _ b2 _ hp hf), .val_inject_undef _, hinj,
              Common.Memory.Mem.unchanged_on_refl _ _, Common.Memory.Mem.unchanged_on_refl _ _,
              Common.Values.inject_incr_refl f, fun _ _ _ h1 h2 => by simp_all⟩
  · intro _ _ _ _ _ _ hs; cases hs; simp
  · intro ge _ m _ _ _ t2 hs hmt
    cases hs with
    | intro _ b ofs id x r h =>
      cases hmt with
      | match_traces_syscall _ _ _ res2 _ _ hty =>
        cases res2 <;> simp only [eventval_type] at hty
        all_goals first
          | exact ⟨_, _, .intro _ _ _ _ _ _ _ h⟩
          | exact absurd hty (by simp [Common.AST.Tptr]; decide)
          | exact absurd hty (by decide)
  · intro ge _ m _ _ _ _ _ _ hs1 hs2
    cases hs1 with
    | intro _ b ofs id1 x r1 h1 =>
      cases hs2 with
      | intro _ _ _ id2 _ r2 h2 =>
        have hid : id1 = id2 := by
          cases h1 with
          | ev_match_ptr _ _ _ _ f1 =>
            cases h2 with
            | ev_match_ptr _ _ _ _ f2 => exact ge.find_symbol_injective _ _ f1 f2
        subst hid
        refine ⟨.match_traces_syscall _ _ _ _ trivial trivial rfl, fun he => ?_⟩
        have : r1 = r2 := by
          injection he with h; injection h with _ _ h; injection h
        subst this; exact ⟨rfl, rfl⟩

/-- The environment of the end-to-end theorem. -/
theorem extSem_properties (name : RString) (sg : Common.AST.signature) :
    extcall_properties (extSem name sg) sg := by
  unfold extSem
  by_cases h1 : name = nameSysread ∧ sg = sigSysread
  · rw [ite_eq_left h1]; obtain ⟨-, rfl⟩ := h1; exact sysread_properties
  · rw [ite_eq_right h1]
    by_cases h2 : name = nameSyswrite ∧ sg = sigSyswrite
    · rw [ite_eq_left h2]; obtain ⟨-, rfl⟩ := h2; exact syswrite_properties
    · rw [ite_eq_right h2]; exact empty_properties sg

def xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls where
  external := { sem := extSem, properties := extSem_properties }
  inlineAssembly := { sem := fun _ _ => noSem, properties := fun _ sg => empty_properties sg }


/-! ## Text -/

/-- The text `printf("%ld\n", x)` writes for `x`, as bytes: Lean's decimal
`toString x` and a newline. -/
def line (x : Int) : List Nat := (toString x ++ "\n").toList.map Char.toNat

/-- The text of a list of numbers, one per line. -/
def render (l : List Int) : List Nat := l.flatMap line

end NautyVerified.Statement
