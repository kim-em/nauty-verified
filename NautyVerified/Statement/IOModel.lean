import CompCert4Lean.Prototype.Main
import CompCert4Lean.Common.Behaviors

/-!
# The byte-level I/O model

The verified program's only external calls are the trusted shim's
(`c/harness/nv_sys.h`, implemented by `c/harness/io_stdio.c`):

* `int nv_getc(void)`: returns any `int`, recorded as a system-call event (as
  for any input function in CompCert's semantics). The shim returns the next
  byte of standard input, or -1 at its end; `Consistent` in
  `Statement/Harness.lean` ties the results to an input text, one whose
  bytes `nv_read` parses as the input numbers (`InputText`).
* `void nv_putc(int c)`: records `c`; the event's (ignored) result is any
  `int`. The shim appends the byte `c mod 256` to standard output.

`nv_fail` has no model: a call gets stuck, and the theorems show valid input
never reaches it. These are the semantics `xi` gives external calls. -/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Behaviors CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers

abbrev RString := Foundation.RocqString.Rocq.Coq.Strings.String.string

def nameGetc : RString := Prototype.rocqString "nv_getc"
def namePutc : RString := Prototype.rocqString "nv_putc"

/-- `nv_getc()`: returns any `int`, recorded as a system-call event. -/
inductive GetcStep : Senv.t → List val → Common.Memory.mem → trace → val → Common.Memory.mem → Prop
  where
  | intro (ge : Senv.t) (m : Common.Memory.mem) (ev : eventval) (v : val)
      (h : eventval_match ge ev .Tint v) :
      GetcStep ge [] m [.Event_syscall nameGetc [] ev] v m

/-- `nv_putc(c)`: records `c`; the event's (ignored) result is any `int`. -/
inductive PutcStep : Senv.t → List val → Common.Memory.mem → trace → val → Common.Memory.mem → Prop
  where
  | intro (ge : Senv.t) (m : Common.Memory.mem) (c : Lib.Integers.int) (r : Lib.Integers.int) :
      PutcStep ge [.Vint c] m [.Event_syscall namePutc [.EVint c] (.EVint r)] .Vundef m

def getcSem : extcall_sem := GetcStep
def putcSem : extcall_sem := PutcStep

/-- The signatures `nv_sys.h` declares: `int nv_getc(void)`, `void nv_putc(int)`. -/
def sigGetc : Common.AST.signature := { sig_args := [], sig_res := .Xint, sig_cc := Common.AST.cc_default }
def sigPutc : Common.AST.signature :=
  { sig_args := [.Xint], sig_res := .Xvoid, sig_cc := Common.AST.cc_default }

/-- No behaviour: a call gets stuck. -/
def noSem : extcall_sem := fun _ _ _ _ _ _ => False

/-- The external functions: `nv_getc` and `nv_putc` at their declared
signatures, and nothing else. -/
def extSem (name : RString) (sg : Common.AST.signature) : extcall_sem :=
  if name = nameGetc ∧ sg = sigGetc then getcSem
  else if name = namePutc ∧ sg = sigPutc then putcSem
  else noSem

theorem empty_properties (sg : Common.AST.signature) : extcall_properties noSem sg := by
  constructor <;> intros <;> simp_all [noSem]

theorem getc_properties : extcall_properties getcSem sigGetc := by
  constructor
  · intro _ _ _ _ _ _ hs
    cases hs with
    | intro _ ev v h =>
      have := eventval_match_type _ _ _ _ h
      cases h <;> simp_all [sigGetc, Val.has_rettype, Val.has_type]
  · intro ge1 ge2 _ _ _ _ _ heq hs
    cases hs with
    | intro _ ev v h => exact .intro _ _ _ _ (eventval_match_preserved ge1 ge2 heq.2.1 heq.1 _ _ _ h)
  · intro _ _ _ _ _ _ _ hs h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ hs _ h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ _ hs _ h _; cases hs; exact h
  · intro ge _ _ _ _ _ m1' vargs' hs hext hld
    cases hs with
    | intro _ ev v h =>
      cases hld
      exact ⟨_, m1', .intro _ _ _ _ h, .lessdef_refl _, hext,
        Common.Memory.Mem.unchanged_on_refl _ _⟩
  · intro ge1 ge2 _ _ _ _ _ f m1' vargs' hsi hs hinj hvi
    cases hs with
    | intro _ ev v h =>
      cases hvi
      obtain ⟨v2, hm2, hv2⟩ := eventval_match_inject_2 f ge1 ge2 hsi _ _ _ h
      exact ⟨f, v2, m1', .intro _ _ _ _ hm2, hv2, hinj, Common.Memory.Mem.unchanged_on_refl _ _,
        Common.Memory.Mem.unchanged_on_refl _ _, Common.Values.inject_incr_refl f,
        fun _ _ _ h1 h2 => by simp_all⟩
  · intro _ _ _ _ _ _ hs; cases hs; simp
  · intro ge _ m _ _ _ t2 hs hmt
    cases hs with
    | intro _ ev v h =>
      cases hmt with
      | match_traces_syscall _ _ _ res2 _ hv2 hty =>
        obtain ⟨v2, hm2⟩ := eventval_match_receptive ge ev _ _ res2 h
          (eventval_match_valid _ _ _ _ h) hv2 hty
        exact ⟨v2, _, .intro _ _ _ _ hm2⟩
  · intro ge _ m _ _ _ _ _ _ hs1 hs2
    cases hs1 with
    | intro _ ev1 v1 h1 =>
      cases hs2 with
      | intro _ ev2 v2 h2 =>
        refine ⟨.match_traces_syscall _ _ _ _ (eventval_match_valid _ _ _ _ h1)
          (eventval_match_valid _ _ _ _ h2) (eventval_match_same_type _ _ _ _ _ _ h1 h2),
          fun he => ?_⟩
        have he' : ev1 = ev2 := by
          injection he with h; injection h
        subst he'
        exact ⟨eventval_match_determ_1 _ _ _ _ _ h1 h2, rfl⟩

theorem putc_properties : extcall_properties putcSem sigPutc := by
  constructor
  · intro _ _ _ _ _ _ hs; cases hs; simp [sigPutc, Val.has_rettype]
  · intro ge1 ge2 _ _ _ _ _ _ hs; cases hs; exact .intro _ _ _ _
  · intro _ _ _ _ _ _ _ hs h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ hs _ h; cases hs; exact h
  · intro _ _ _ _ _ _ _ _ _ _ hs _ h _; cases hs; exact h
  · intro ge _ _ _ _ _ m1' vargs' hs hext hld
    cases hs
    cases hld with
    | lessdef_list_cons _ _ _ _ h1 h2 =>
      cases h1; cases h2
      exact ⟨.Vundef, m1', .intro _ _ _ _, .lessdef_refl _, hext,
        Common.Memory.Mem.unchanged_on_refl _ _⟩
  · intro ge1 ge2 _ _ _ _ _ f m1' vargs' _ hs hinj hvi
    cases hs
    cases hvi with
    | inject_list_cons _ _ _ _ h1 h2 =>
      cases h1; cases h2
      exact ⟨f, .Vundef, m1', .intro _ _ _ _, .val_inject_undef _, hinj,
        Common.Memory.Mem.unchanged_on_refl _ _, Common.Memory.Mem.unchanged_on_refl _ _,
        Common.Values.inject_incr_refl f, fun _ _ _ h1 h2 => by simp_all⟩
  · intro _ _ _ _ _ _ hs; cases hs; simp
  · intro ge _ m _ _ _ t2 hs hmt
    cases hs
    cases hmt with
    | match_traces_syscall _ _ _ res2 _ _ hty =>
      cases res2 <;> simp only [eventval_type] at hty
      · exact ⟨_, _, .intro _ _ _ _⟩
      all_goals exact absurd hty (by decide)
  · intro ge _ m _ _ _ _ _ _ hs1 hs2
    cases hs1; cases hs2
    refine ⟨.match_traces_syscall _ _ _ _ trivial trivial rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The environment of the end-to-end theorem. -/
theorem extSem_properties (name : RString) (sg : Common.AST.signature) :
    extcall_properties (extSem name sg) sg := by
  unfold extSem
  by_cases h1 : name = nameGetc ∧ sg = sigGetc
  · rw [ite_eq_left h1]; obtain ⟨-, rfl⟩ := h1; exact getc_properties
  · rw [ite_eq_right h1]
    by_cases h2 : name = namePutc ∧ sg = sigPutc
    · rw [ite_eq_left h2]; obtain ⟨-, rfl⟩ := h2; exact putc_properties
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
