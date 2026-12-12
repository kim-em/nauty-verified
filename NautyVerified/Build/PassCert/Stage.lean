import NautyVerified.Build.PassCert.Certify

/-!
# Joining per-function pass certificates into a program equation

`certify_va_stage kind out cfg rm input cert` reads the program constant `input`, whose
globals are `input.global.<key>` and whose definition list is `input.defs` (as emitted by
`Source.emitDefs`). It emits `out.global.<key>`, `out.defs` and `out : RTL.program`, and proves

* Constprop: `out.pass_eq : Constprop.transf_program cfg input = out`;
* CSE and Deadcode: `out.pass_eq : <Pass>.transf_program cfg input = .OK out`,

from `rm.rm_eq : romem_for cfg input = rm.rmV` and, for every internal function, the
certificate `cert.<key>.transf_eq` of `certify_va_pass`, whose `dm` must be
`prog_defmap input` up to unfolding.
-/

namespace NautyVerified.Build.PassCert

open Lean Elab Command Meta CompCert4Lean Backend Common.AST Common.Errors Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.ValueDomain CompCert4Lean.Lib.Maps

theorem defs_total {A B V : Type} (g : A → B) :
    ∀ (xs : List (ident × globdef A V)) ys,
      GlobalPass.defs (fun f => .OK (g f)) xs = .OK ys →
      xs.map (transform_program_globdef g) = ys
  | [], ys, h => by
    simp only [GlobalPass.defs, transf_globdefs, res.OK.injEq] at h
    subst h; rfl
  | (i, d) :: xs, ys, h => by
    unfold GlobalPass.defs at h
    cases d with
    | Gfun f =>
      simp only [transf_globdefs] at h
      cases hr : transf_globdefs (fun _ f => res.OK (g f)) (fun _ (v : V) => res.OK v) xs with
      | Error e => rw [hr] at h; cases h
      | OK zs =>
        rw [hr] at h
        simp only [res.OK.injEq] at h
        subst h
        simp only [List.map, transform_program_globdef, defs_total g xs zs hr]
    | Gvar v =>
      simp only [transf_globdefs, transf_globvar] at h
      cases hr : transf_globdefs (fun _ f => res.OK (g f)) (fun _ (v : V) => res.OK v) xs with
      | Error e => rw [hr] at h; cases h
      | OK zs =>
        rw [hr] at h
        simp only [res.OK.injEq] at h
        subst h
        simp only [List.map, transform_program_globdef, defs_total g xs zs hr]

section
variable [b64 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [b32 : Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

theorem constprop_of_defs {cfg : Config.CompilerConfig} {p : RTL.program} {rm : romem}
    {ys : List (ident × globdef RTL.fundef Unit)}
    (hrm : ValueAnalysis.romem_for cfg p = rm) (h : GlobalPass.defs (cpPass cfg rm) p.prog_defs = .OK ys) :
    Constprop.transf_program cfg p = ⟨ys, p.prog_public, p.prog_main⟩ := by
  unfold Constprop.transf_program
  simp only [hrm, transform_program]
  rw [defs_total _ _ _ h]

theorem cse_of_defs {cfg : Config.CompilerConfig} {p : RTL.program} {rm : romem}
    {dm : PTree.t (globdef RTL.fundef Unit)} {ys : List (ident × globdef RTL.fundef Unit)}
    (hrm : ValueAnalysis.romem_for cfg p = rm) (hdm : prog_defmap p = dm)
    (h : GlobalPass.defs (CSE.transf_fundef cfg dm rm) p.prog_defs = .OK ys) :
    CSE.transf_program cfg p = .OK ⟨ys, p.prog_public, p.prog_main⟩ := by
  unfold CSE.transf_program
  rw [hrm, hdm]
  exact GlobalPass.program_of_defs p ys h

theorem dc_of_defs {cfg : Config.CompilerConfig} {p : RTL.program} {rm : romem}
    {dm : PTree.t (globdef RTL.fundef Unit)} {ys : List (ident × globdef RTL.fundef Unit)}
    (hrm : ValueAnalysis.romem_for cfg p = rm) (hdm : prog_defmap p = dm)
    (h : GlobalPass.defs (Deadcode.transf_fundef cfg dm rm) p.prog_defs = .OK ys) :
    Deadcode.transf_program cfg p = .OK ⟨ys, p.prog_public, p.prog_main⟩ := by
  unfold Deadcode.transf_program
  rw [hrm, hdm]
  exact GlobalPass.program_of_defs p ys h

end

private def evalProgram (n : Name) : CommandElabM RTL.program :=
  liftTermElabM <| unsafe evalExpr RTL.program (mkConst ``RTL.program) (mkConst n)

/-- See the module docstring. `nameOf` names the globals. -/
def certifyStage (kind : Kind) (out cfgN rmNs input cert : Name) (nameOf : ident → Name) :
    CommandElabM Unit := do
  let p ← evalProgram input
  let cfg := Source.rootIdent cfgN
  let rmV := Source.rootIdent (rmNs ++ `rmV)
  let pass ← match kind with
    | .cp => `(cpPass $cfg $rmV)
    | .cse => `(CSE.transf_fundef $cfg (prog_defmap $(Source.rootIdent input)) $rmV)
    | .dc => `(Deadcode.transf_fundef $cfg (prog_defmap $(Source.rootIdent input)) $rmV)
  let gty := mkApp2 (mkConst ``globdef) (mkConst ``RTL.fundef) (mkConst ``Unit)
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``ident) gty
  let mut entries : Array Expr := #[]
  let mut proof ← `((rfl : GlobalPass.defs (V := Unit) $pass [] = .OK []))
  let mut steps : Array (Term × Ident) := #[]
  for (i, d) in p.prog_defs do
    let key := nameOf i
    let src := input ++ `global ++ key
    let dst := out ++ `global ++ key
    let step := Source.rootIdent (out ++ `step ++ key)
    match d with
    | .Gfun (.Internal _) =>
      Source.addDef dst gty (mkApp3 (mkConst ``globdef.Gfun) (mkConst ``RTL.fundef)
        (mkConst ``Unit) (mkApp2 (mkConst ``CompCert4Lean.Common.AST.fundef.Internal) (mkConst ``RTL.function)
          (mkConst (cert ++ key ++ `out))))
      elabCommand (← `(theorem $step :
          GlobalPass.one $pass $(Source.rootIdent src) = .OK $(Source.rootIdent dst) :=
        $(Source.rootIdent (cert ++ key ++ `transf_eq))))
    | _ =>
      Source.addDef dst gty (mkConst src)
      Source.addKernelRfl (out ++ `step ++ key) (← Source.elabType
        (← `(GlobalPass.one $pass $(Source.rootIdent src) = .OK $(Source.rootIdent dst))))
    entries := entries.push (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``ident) gty (toExpr i)
      (mkConst dst))
    steps := steps.push (← liftTermElabM <| PrettyPrinter.delab (toExpr i), step)
  for (i, step) in steps.reverse do
    proof ← `(GlobalPass.cons $i $step $proof)
  Source.addDef (out ++ `defs) (mkApp (mkConst ``List [0]) pairTy)
    (entries.foldr (fun e acc => mkApp3 (mkConst ``List.cons [0]) pairTy e acc)
      (mkApp (mkConst ``List.nil [0]) pairTy))
  let id (n : Name) : Ident := Source.rootIdent (out ++ n)
  let inp := Source.rootIdent input
  elabCommand (← `(theorem $(Source.rootIdent (out ++ `defs_eq)) :
      GlobalPass.defs $pass ($inp).prog_defs = .OK $(id `defs) := $proof))
  elabCommand (← `(def $(Source.rootIdent out) : RTL.program :=
      ⟨$(id `defs), ($inp).prog_public, ($inp).prog_main⟩))
  let rmEq := Source.rootIdent (rmNs ++ `rm_eq)
  match kind with
  | .cp => elabCommand (← `(theorem $(id `pass_eq) :
      Constprop.transf_program $cfg $inp = $(Source.rootIdent out) :=
      constprop_of_defs $rmEq $(Source.rootIdent (out ++ `defs_eq))))
  | .cse => elabCommand (← `(theorem $(id `pass_eq) :
      CSE.transf_program $cfg $inp = .OK $(Source.rootIdent out) :=
      cse_of_defs $rmEq rfl $(Source.rootIdent (out ++ `defs_eq))))
  | .dc => elabCommand (← `(theorem $(id `pass_eq) :
      Deadcode.transf_program $cfg $inp = .OK $(Source.rootIdent out) :=
      dc_of_defs $rmEq rfl $(Source.rootIdent (out ++ `defs_eq))))

/-- `certify_va_stage kind out cfg rm input cert names`, where `names` is a constant
`List (Nat × String)` naming the globals (`Source.nameLookup`). -/
elab "certify_va_stage " kind:ident out:ident cfg:ident rm:ident input:ident cert:ident
    names:ident : command => do
  let some kd := Kind.ofName kind.getId | throwError "unknown pass {kind}"
  let r (i : Ident) : CommandElabM Name := liftCoreM <| realizeGlobalConstNoOverload i
  let namesN ← r names
  let namesV ← liftTermElabM do
    unsafe evalExpr (List (Nat × String)) (← Meta.inferType (mkConst namesN)) (mkConst namesN)
  let base ← getCurrNamespace
  certifyStage kd (base ++ out.getId) (← r cfg) (base ++ rm.getId) (← r input) (base ++ cert.getId)
    (Source.nameLookup namesV)

end NautyVerified.Build.PassCert
