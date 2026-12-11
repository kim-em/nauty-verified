import CompCert4Lean.Common.AST

/-! Lift checked function results through CompCert's global traversal. -/

namespace NautyVerified.Build.GlobalPass

open CompCert4Lean.Common AST Errors

variable {A B V : Type}

/-- Result for one global in a pass that transforms functions and preserves variables. -/
def one (pass : A → res B) : globdef A V → res (globdef B V)
  | .Gfun f =>
    match pass f with
    | .OK out => .OK (.Gfun out)
    | .Error e => .Error e
  | .Gvar v => .OK (.Gvar v)

def defs (pass : A → res B) := transf_globdefs (fun _ => pass) (fun _ (v : V) => .OK v)

theorem cons {pass : A → res B} (i : ident) {src : globdef A V} {dst : globdef B V} {xs ys}
    (head : one pass src = .OK dst) (tail : defs pass xs = .OK ys) :
    defs pass ((i, src) :: xs) = .OK ((i, dst) :: ys) := by
  unfold defs at *
  cases src with
  | Gfun f =>
    cases h : pass f with
    | OK out =>
      simp [one, h] at head
      subst dst
      simp [transf_globdefs, h, tail]
    | Error e => simp [one, h] at head
  | Gvar v =>
    simp [one] at head
    subst dst
    simp [transf_globdefs, transf_globvar, tail]

theorem program_of_defs {pass : A → res B} (p : program A V) (xs : List (ident × globdef B V))
    (h : defs pass p.prog_defs = .OK xs) :
    transform_partial_program pass p = .OK ⟨xs, p.prog_public, p.prog_main⟩ := by
  unfold defs at h
  unfold transform_partial_program transform_partial_program2
  rw [h]

end NautyVerified.Build.GlobalPass
