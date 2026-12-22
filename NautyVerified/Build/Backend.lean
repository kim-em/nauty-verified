import NautyVerified.Build.Compile

namespace NautyVerified.Build

open CompCert4Lean Backend Driver.Compiler

/-- The remaining passes at the shared O0 configuration. -/
def finishBackend (p : RTL.program) : Common.Errors.res X86.Asm.program :=
  let allocated := Allocation.transf_program false config (Allocator.regalloc config .empty) p
  let tunneled := apply_total _ _ allocated Tunneling.tunnel_program
  let linear := apply_partial _ _ tunneled (Linearize.transf_program false Prototype.enumeration)
  let cleaned := apply_total _ _ linear CleanupLabels.transf_program
  let mach := apply_partial _ _ cleaned (Stacking.transf_program config)
  apply_partial _ _ mach X86.Asmgen.transf_program

private theorem map_print {α : Type} (r : Common.Errors.res α) (printer : α → Unit) :
    apply_total _ _ r (print printer) = r := by cases r <;> rfl

private theorem skip_pass {α : Type} (r : Common.Errors.res α) (f : α → Common.Errors.res α) :
    apply_partial _ _ r (partial_if (fun _ => false) f) = r := by cases r <;> rfl

private theorem map_value {α β : Type} (x : α) (f : α → β) :
    apply_total _ _ (.OK x) f = .OK (f x) := rfl

private theorem bind_value {α β : Type} (x : α) (f : α → Common.Errors.res β) :
    apply_partial _ _ (.OK x) f = f x := rfl

/-- Successful pass results give the same assembly as the configured Cminor compiler. -/
theorem backend_of_passes {cm : Cminor.program} {selected : CminorSel.program}
    {rtl inlined renumbered live : RTL.program} {tp : X86.Asm.program}
    (hs : Selection.sel_program config (Prototype.selectionFor config) cm = .OK selected)
    (hr : RTLgen.transl_program selected = .OK rtl)
    (hi : Inlining.transf_program inlining rtl = .OK inlined)
    (hn : Renumber.transf_program inlined = renumbered)
    (hl : Unusedglob.transform_program renumbered = .OK live)
    (hf : finishBackend live = .OK tp) :
    transf_cminor_program false config (Prototype.selectionFor config) inlining
      (Allocator.regalloc config .empty) Prototype.enumeration cm = .OK tp := by
  simp only [transf_cminor_program, print, time, apply_total, apply_partial, hs, hr]
  unfold transf_rtl_program
  simp only [time, total_if,
    show Driver.Compopts.optim_tailcalls config = false from rfl,
    show Driver.Compopts.optim_constprop config = false from rfl,
    show Driver.Compopts.optim_CSE config = false from rfl,
    show Driver.Compopts.optim_redundancy config = false from rfl,
    show Driver.Compopts.debug config = false from rfl, Bool.false_eq_true, ite_false,
    map_print, skip_pass, map_value, bind_value, hi, hn, hl]
  exact hf

end NautyVerified.Build
