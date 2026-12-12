import ExternalProgram
import NautyVerified.Build.DenseBackendRun

namespace NautyVerified.Hybrid

open CompCert4Lean Cfrontend Backend Common.AST Driver.Compiler Common.Errors
open Common.Switch Foundation.Numbers.Rocq.Coq

private def replaceDef (g : ident × globdef (fundef α) V) : ident × globdef (fundef α) V :=
  (g.1, replaced g.1 (.External leafFunction) (.External cellsFunction) g.2)

private def replaceLeaf (p : program (fundef α) V) : program (fundef α) V :=
  {p with prog_defs := p.prog_defs.map replaceDef}

-- The pointwise backend passes preserve an external declaration. Reuse their
-- certified results for every other global.
private theorem replaceDefs_pass {f : fundef α → res (fundef β)}
    (ext : f (.External leafFunction) = .OK (.External leafFunction))
    (ext' : f (.External cellsFunction) = .OK (.External cellsFunction))
    {xs : List (ident × globdef (fundef α) V)}
    {zs : List (ident × globdef (fundef β) V)}
    (h : transf_globdefs (fun _ => f) (fun _ v => .OK v) xs = .OK zs) :
    transf_globdefs (fun _ => f) (fun _ v => .OK v) (xs.map replaceDef) = .OK (zs.map replaceDef) := by
  induction xs generalizing zs with
  | nil => cases h; rfl
  | cons head tail ih =>
    obtain ⟨id, g⟩ := head
    simp only [List.map_cons, replaceDef]
    cases ht : transf_globdefs (fun _ => f) (fun _ v => .OK v) tail with
    | Error e =>
      cases g with
      | Gfun fn => cases hf : f fn <;> simp [transf_globdefs, hf, ht] at h
      | Gvar v => simp [transf_globdefs, transf_globvar, ht] at h
    | OK out =>
      have tailEq := ih ht
      cases g with
      | Gfun fn =>
        cases hf : f fn with
        | Error e => simp [transf_globdefs, hf] at h
        | OK new =>
          simp [transf_globdefs, hf, ht] at h
          subst zs
          by_cases key : id = Source.dense.id.nextelement
          · simp [replaceDef, replaced, key, transf_globdefs, ext, tailEq]
          · by_cases key' : id = Source.dense.id.refine_cells
            · subst key'; simp [replaceDef, replaced, key, transf_globdefs, ext', tailEq]
            · simp [replaceDef, replaced, key, key', transf_globdefs, hf, tailEq]
      | Gvar v =>
        cases v
        simp [transf_globdefs, transf_globvar, ht] at h
        subst zs
        by_cases key : id = Source.dense.id.nextelement
        · simp [replaceDef, replaced, key, transf_globdefs, ext, tailEq]
        · by_cases key' : id = Source.dense.id.refine_cells
          · subst key'; simp [replaceDef, replaced, key, transf_globdefs, ext', tailEq]
          · simp [replaceDef, replaced, key, key', transf_globdefs, transf_globvar, tailEq]

private theorem replace_pass {f : fundef α → res (fundef β)}
    (ext : f (.External leafFunction) = .OK (.External leafFunction))
    (ext' : f (.External cellsFunction) = .OK (.External cellsFunction))
    {p : program (fundef α) V} {q : program (fundef β) V}
    (pass : transform_partial_program f p = .OK q) :
    transform_partial_program f (replaceLeaf p) = .OK (replaceLeaf q) := by
  unfold transform_partial_program transform_partial_program2 at *
  cases h : transf_globdefs (fun _ => f) (fun _ v => .OK v) p.prog_defs with
  | Error e => simp [h] at pass
  | OK defs =>
    simp [h] at pass
    subst q
    have ht := replaceDefs_pass ext ext' h
    simp [replaceLeaf, ht]

private theorem replace_total {f : fundef α → fundef β}
    (ext : f (.External leafFunction) = .External leafFunction)
    (ext' : f (.External cellsFunction) = .External cellsFunction) (p : program (fundef α) V) :
    transform_program f (replaceLeaf p) = replaceLeaf (transform_program f p) := by
  unfold transform_program replaceLeaf
  simp only [List.map_map]
  congr 1
  congr 1
  funext x
  obtain ⟨id, g⟩ := x
  by_cases key : id = Source.dense.id.nextelement
  · subst id
    cases g <;> simp [replaceDef, replaced, transform_program_globdef, ext]
  · by_cases key' : id = Source.dense.id.refine_cells
    · subst id
      cases g <;> simp [replaceDef, replaced, key, transform_program_globdef, ext']
    · cases g <;> simp [replaceDef, replaced, transform_program_globdef, key, key']

set_option maxRecDepth 100000 in
private theorem external_backend : Build.finishBackend (replaceLeaf Build.denseRTL.live) = .OK externalTarget := by
  have alloc := replace_pass (f := Allocation.transf_fundef Build.config (Allocator.regalloc Build.config .empty)) rfl rfl Build.denseLTL.allocation_eq
  have tunnel := replace_total (f := Tunneling.tunnel_fundef) rfl rfl Build.denseLTL.program
  have linear := replace_pass (f := Linearize.transf_fundef Prototype.enumeration) rfl rfl Build.denseLinear.linearized_eq
  have clean := replace_total (f := CleanupLabels.transf_fundef) rfl rfl Build.denseLinear.linearized
  have mach := replace_pass (f := Stacking.transf_fundef Build.config) rfl rfl Build.denseMach.program_eq
  have asm := replace_pass (f := X86.Asmgen.transf_fundef) rfl rfl Build.denseAsm.program_eq
  have allocated : Allocation.transf_program Build.config (Allocator.regalloc Build.config .empty)
      (replaceLeaf Build.denseRTL.live) = .OK (replaceLeaf Build.denseLTL.program) := alloc
  have tunneled : Tunneling.tunnel_program (replaceLeaf Build.denseLTL.program) =
      replaceLeaf Build.denseLTL.tunneled :=
    tunnel.trans (congrArg replaceLeaf Build.denseLTL.tunneled_eq)
  have linearized : Linearize.transf_program Prototype.enumeration (replaceLeaf Build.denseLTL.tunneled) =
      .OK (replaceLeaf Build.denseLinear.linearized) := linear
  have cleaned : CleanupLabels.transf_program (replaceLeaf Build.denseLinear.linearized) =
      replaceLeaf Build.denseLinear.cleaned :=
    clean.trans (congrArg replaceLeaf Build.denseLinear.cleaned_eq)
  have stacked : Stacking.transf_program Build.config (replaceLeaf Build.denseLinear.cleaned) =
      .OK (replaceLeaf Build.denseMach.program) := mach
  have assembled : X86.Asmgen.transf_program (replaceLeaf Build.denseMach.program) =
      .OK externalTarget := asm
  simp only [Build.finishBackend, allocated, apply_total, apply_partial,
    tunneled, linearized, cleaned, stacked, assembled]

-- Certify the switch table used by instruction selection for processnode.
private def cases : List (Z × Nat) :=
  (List.range 5).map fun i => (ZArith.BinInt.Z.of_nat i, i)

private def tree : comptree :=
  let z := ZArith.BinInt.Z.of_nat
  .CTiflt (z 2) (.CTifeq (z 0) 0 (.CTaction 1))
    (.CTifeq (z 2) 2 (.CTifeq (z 3) 3 (.CTifeq (z 4) 4 (.CTaction 5))))

private theorem tree_eq : Prototype.compileSwitch Lib.Integers.Int.modulus 5 cases = tree := by cbv

private def checkedSwitch (m : Z) (d : Nat) (cs : table) : comptree :=
  if m = Lib.Integers.Int.modulus ∧ d = 5 ∧ (show List (Z × Nat) from cs) = cases
  then tree else Prototype.compileSwitch m d cs

private def checkedSelector : Selection.SelectionOracle :=
  { Prototype.selectionFor Build.config with compileSwitch := checkedSwitch }

private theorem checkedSelector_eq : checkedSelector = Prototype.selectionFor Build.config := by
  have h : checkedSwitch = Prototype.compileSwitch := by
    funext m d cs
    unfold checkedSwitch
    split
    · next h => obtain ⟨rfl, rfl, rfl⟩ := h; exact tree_eq.symm
    · rfl
  unfold checkedSelector
  rw [h]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
kernel_rfl cminor_eq : apply_partial _ _ (Cshmgen.transl_program externalSource) Cminorgen.transl_program = .OK (replaceLeaf Build.denseCminor)
private def select := Selection.sel_program Build.config checkedSelector

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_rfl select_checked : select (replaceLeaf Build.denseCminor) = .OK (replaceLeaf Build.denseCminorSel)

private theorem select_eq :
    Selection.sel_program Build.config (Prototype.selectionFor Build.config) (replaceLeaf Build.denseCminor) =
      .OK (replaceLeaf Build.denseCminorSel) := by
  rw [← checkedSelector_eq]
  exact select_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run rtl_eq : RTLgen.transl_program (replaceLeaf Build.denseCminorSel) = .OK (replaceLeaf Build.denseRTL.generated)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run inline_eq : Build.denseRTL.inline (replaceLeaf Build.denseRTL.generated) = .OK (replaceLeaf Build.denseRTL.inlined)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run renumber_eq : Renumber.transf_program (replaceLeaf Build.denseRTL.inlined) = replaceLeaf Build.denseRTL.renumbered
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run unused_eq : Unusedglob.transform_program (replaceLeaf Build.denseRTL.renumbered) = .OK (replaceLeaf Build.denseRTL.live)

set_option maxRecDepth 100000 in
/-- The configured Clight compiler produces exactly the assembly program used
    by the hybrid external calls. -/
theorem compileExternal_eq : compileExternal = .OK externalTarget := by
  unfold compileExternal transf_clight2_program
  rw [cminor_eq]
  exact Build.backend_of_passes select_eq rtl_eq inline_eq renumber_eq unused_eq external_backend

end NautyVerified.Hybrid
