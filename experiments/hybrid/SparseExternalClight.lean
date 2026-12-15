import SparseCalls
import NautyVerified.Statement.SparseFinal

/-!
# The sparse reference run with the replaced routines as externals

The sparse counterpart of `ExternalClight.lean`. The verified sparse run (`Steps`)
records every call of `nextelement` with its result and every call of a function of
`Logic.recordedFunctions` with its certificate. Here each recorded `nextelement` call
becomes one step of the Kraken-defined external, each recorded `refine_sg_pure` call
one step of its footprint semantics `Footprint.Sem RefineSg.spec`, to a memory with the
contents of the C function's exit memory (`RefineSg.Cert`), and each recorded
`bestcell_sg_core` call one step of `Footprint.Sem BestcellSgCore.spec` (`BestcellSgCore.Cert`), and
each recorded call of the sparse `nv_put_core` one step of `Footprint.Sem PutCore.spec`
(`PutCore.Cert`). A recorded call of
`refine_cells`, `refine_trivial`, `bestcell_core`, `isautom_core`, `refine_core` or `permset_core` is unreachable: they belong to
`naugraph.c`, which the sparse harness does not link. So is one of the dense `nv_put_core`, a
different function (its temporaries differ) that the sparse program does not define.

`SgRegistered` is what the sparse C proof provides through the registry: `refine_sg_pure`
and `bestcell_sg_core` are recorded functions, with `RefineSg.Cert` and
`BestcellSgCore.Cert` as their certificates, and every recorded function is one of them,
`refine_cells`, `refine_trivial`, `bestcell_core`, `isautom_core`, `refine_core` or `permset_core`.
`sgRegistered` proves it from
`Logic.recordedFunctions`.
-/

namespace NautyVerified.Hybrid.Sparse

/-- `refine_sg_pure`, `bestcell_sg_core` and the sparse `nv_put_core` are recorded by `Steps`
    with the certificates `RefineSg.Cert`, `BestcellSgCore.Cert` and `PutCore.Cert`, and every
    recorded function is one of them or dense's `refine_cells`, `refine_trivial`,
    `bestcell_core`, `isautom_core`, `refine_core`, `permset_core` or `nv_put_core`. -/
structure SgRegistered : Prop where
  recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.sparse.fn.refine_sg_pure
  recordedBcsg : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.sparse.fn.bestcell_sg_core
  recordedPu : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.sparse.fn.nv_put_core
  recordedIg : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.sparse.fn.isautom_sg_core
  recordedCa : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.cheapautom
  cases : ∀ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.refine_cells ∨
    R.fn = Source.dense.fn.refine_trivial ∨ R.fn = Source.dense.fn.bestcell_core ∨
    R.fn = Source.dense.fn.isautom_core ∨ R.fn = Source.dense.fn.refine_core ∨
    R.fn = Source.dense.fn.permset_core ∨ R.fn = Source.dense.fn.nv_put_core ∨
    (R.fn = Source.sparse.fn.refine_sg_pure ∧ ∀ ge args m v m', R.cert ge args m v m' →
      Sparse.RefineSg.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.sparse.fn.bestcell_sg_core ∧ ∀ ge args m v m', R.cert ge args m v m' →
      Sparse.BestcellSgCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.sparse.fn.nv_put_core ∧ ∀ ge args m v m', R.cert ge args m v m' →
      PutCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.sparse.fn.isautom_sg_core ∧ ∀ ge args m v m', R.cert ge args m v m' →
      Sparse.IsautomSgCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.cheapautom ∧ ∀ ge args m v m', R.cert ge args m v m' →
      CheapautomLeaf.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m')

/-- `Logic.recordedFunctions` lists `refine_cells`, `refine_sg_pure`, `refine_trivial`,
    `bestcell_core`, `bestcell_sg_core`, `isautom_core`, `refine_core`, `permset_core` and the
    dense and sparse `nv_put_core`, `refine_sg_pure` with `RefineSg.Cert`, `bestcell_sg_core`
    with `BestcellSgCore.Cert` and the sparse `nv_put_core` with `PutCore.Cert` as their
    certificates. -/
theorem sgRegistered : SgRegistered where
  recorded := by delta Logic.recordedFunctions; simp
  recordedBcsg := by delta Logic.recordedFunctions; simp
  recordedPu := by delta Logic.recordedFunctions; simp
  recordedIg := by delta Logic.recordedFunctions; simp
  recordedCa := by delta Logic.recordedFunctions; simp
  cases := by
    intro R hR
    delta Logic.recordedFunctions at hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩)))))))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩))))))))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨rfl, fun _ _ _ _ _ h => h⟩)))))))))))

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000

open CompCert4Lean Cfrontend Clight Ctypes Common.AST Common.Events Common.Globalenvs
open Common.Smallstep Common.ExternalCalls Common.Values NautyVerified.Logic
open NautyVerified.Proofs.Nextelement NautyVerified.Hybrid.SameContents

private abbrev originalProgram := program_of_program Source.sparse.locals
private abbrev changedProgram := program_of_program externalSource

private def leafDecl : Clight.fundef := externalDecl leafFunction Source.dense.fn.nextelement
private def sgDecl : Clight.fundef := externalDecl sgFunction Source.sparse.fn.refine_sg_pure
private def bcsgDecl : Clight.fundef := externalDecl bcsgFunction Source.sparse.fn.bestcell_sg_core
private def puDecl : Clight.fundef := externalDecl puFunction Source.sparse.fn.nv_put_core
private def igDecl : Clight.fundef := externalDecl igFunction Source.sparse.fn.isautom_sg_core
private def caDecl : Clight.fundef := externalDecl caSgFunction Source.sparse.fn.cheapautom_sg

private noncomputable def changedFun : Clight.fundef → Clight.fundef
  | .External ef ts ty cc => .External ef ts ty cc
  | .Internal fn => by
    classical
    exact if fn = Source.dense.fn.nextelement then leafDecl
      else if fn = Source.sparse.fn.refine_sg_pure then sgDecl
      else if fn = Source.sparse.fn.bestcell_sg_core then bcsgDecl
      else if fn = Source.sparse.fn.nv_put_core then puDecl
      else if fn = Source.sparse.fn.isautom_sg_core then igDecl
      else if fn = Source.dense.fn.cheapautom then caDecl else .Internal fn

-- The parameter identifiers distinguish this function among the fixed globals.
-- The state translation itself compares the entire internal function.
private def identifiesLeaf : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.nextelement.fn_params.map Prod.fst)
  | _ => false

private abbrev originalLeaf : ident × globdef Clight.fundef type :=
  (Source.sparse.id.nextelement, .Gfun (.Internal Source.dense.fn.nextelement))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem leafShape_unique :
    originalProgram.prog_defs.filter (identifiesLeaf ∘ Prod.snd) = [originalLeaf] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem leafIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.nextelement) = [originalLeaf] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.sparse.id.nextelement) : g = originalLeaf := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.nextelement) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (leafIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.nextelement) : id = Source.sparse.id.nextelement := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.nextelement : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesLeaf ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (leafShape_unique ▸ h))

-- `refine_sg_pure` and `bestcell_sg_core` both take one parameter `a`; their locals
-- distinguish them.
private def identifiesSg : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.refine_sg_pure.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.refine_sg_pure.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.refine_sg_pure.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalSg : ident × globdef Clight.fundef type :=
  (Source.sparse.id.refine_sg_pure, .Gfun (.Internal Source.sparse.fn.refine_sg_pure))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem sgShape_unique :
    originalProgram.prog_defs.filter (identifiesSg ∘ Prod.snd) = [originalSg] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem sgIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.refine_sg_pure) = [originalSg] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_sg_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.sparse.id.refine_sg_pure) : g = originalSg := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.refine_sg_pure) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (sgIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_sg_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.sparse.fn.refine_sg_pure) : id = Source.sparse.id.refine_sg_pure := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.sparse.fn.refine_sg_pure : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesSg ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (sgShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem sg_ne_leaf : Source.sparse.fn.refine_sg_pure ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

private def identifiesBcsg : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.bestcell_sg_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.bestcell_sg_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.bestcell_sg_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalBcsg : ident × globdef Clight.fundef type :=
  (Source.sparse.id.bestcell_sg_core, .Gfun (.Internal Source.sparse.fn.bestcell_sg_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bcsgShape_unique :
    originalProgram.prog_defs.filter (identifiesBcsg ∘ Prod.snd) = [originalBcsg] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bcsgIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.bestcell_sg_core) = [originalBcsg] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_bcsg_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.sparse.id.bestcell_sg_core) : g = originalBcsg := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.bestcell_sg_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (bcsgIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_bcsg_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.sparse.fn.bestcell_sg_core) : id = Source.sparse.id.bestcell_sg_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.sparse.fn.bestcell_sg_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesBcsg ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (bcsgShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bcsg_ne_leaf : Source.sparse.fn.bestcell_sg_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bcsg_ne_sg : Source.sparse.fn.bestcell_sg_core ≠ Source.sparse.fn.refine_sg_pure := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

-- The sparse `nv_put_core` takes `a`, `n`, `j`, `pos` and `buf`.
private def identifiesPu : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.nv_put_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.nv_put_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.nv_put_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalPu : ident × globdef Clight.fundef type :=
  (Source.sparse.id.nv_put_core, .Gfun (.Internal Source.sparse.fn.nv_put_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem puShape_unique :
    originalProgram.prog_defs.filter (identifiesPu ∘ Prod.snd) = [originalPu] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem puIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.nv_put_core) = [originalPu] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_pu_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.sparse.id.nv_put_core) : g = originalPu := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.nv_put_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (puIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_pu_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.sparse.fn.nv_put_core) : id = Source.sparse.id.nv_put_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.sparse.fn.nv_put_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesPu ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (puShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_leaf : Source.sparse.fn.nv_put_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_sg : Source.sparse.fn.nv_put_core ≠ Source.sparse.fn.refine_sg_pure := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_bcsg : Source.sparse.fn.nv_put_core ≠ Source.sparse.fn.bestcell_sg_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

-- `isautom_sg_core` takes the struct pointer `a`.
private def identifiesIg : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.isautom_sg_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.isautom_sg_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.isautom_sg_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalIg : ident × globdef Clight.fundef type :=
  (Source.sparse.id.isautom_sg_core, .Gfun (.Internal Source.sparse.fn.isautom_sg_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem igShape_unique :
    originalProgram.prog_defs.filter (identifiesIg ∘ Prod.snd) = [originalIg] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem igIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.isautom_sg_core) = [originalIg] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ig_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.sparse.id.isautom_sg_core) : g = originalIg := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.isautom_sg_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (igIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ig_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.sparse.fn.isautom_sg_core) : id = Source.sparse.id.isautom_sg_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.sparse.fn.isautom_sg_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesIg ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (igShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ig_ne_leaf : Source.sparse.fn.isautom_sg_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ig_ne_sg : Source.sparse.fn.isautom_sg_core ≠ Source.sparse.fn.refine_sg_pure := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ig_ne_bcsg : Source.sparse.fn.isautom_sg_core ≠ Source.sparse.fn.bestcell_sg_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ig_ne_pu : Source.sparse.fn.isautom_sg_core ≠ Source.sparse.fn.nv_put_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

-- `cheapautom_sg` is dense `cheapautom` (`Source.sparse.fn.cheapautom_sg_eq`).
private def identifiesCa : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.cheapautom_sg.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.cheapautom_sg.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.cheapautom_sg.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalCa : ident × globdef Clight.fundef type :=
  (Source.sparse.id.cheapautom_sg, .Gfun (.Internal Source.sparse.fn.cheapautom_sg))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem caShape_unique :
    originalProgram.prog_defs.filter (identifiesCa ∘ Prod.snd) = [originalCa] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem caIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.cheapautom_sg) = [originalCa] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ca_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.sparse.id.cheapautom_sg) : g = originalCa := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.sparse.id.cheapautom_sg) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (caIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ca_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.cheapautom) : id = Source.sparse.id.cheapautom_sg := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.cheapautom : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesCa ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (caShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_leaf : Source.dense.fn.cheapautom ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_sg : Source.dense.fn.cheapautom ≠ Source.sparse.fn.refine_sg_pure := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_bcsg : Source.dense.fn.cheapautom ≠ Source.sparse.fn.bestcell_sg_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_pu : Source.dense.fn.cheapautom ≠ Source.sparse.fn.nv_put_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_ig : Source.dense.fn.cheapautom ≠ Source.sparse.fn.isautom_sg_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem externalized_eq :
    transform_program changedFun originalProgram = changedProgram := by
  classical
  change CompCert4Lean.Common.AST.program.mk _ originalProgram.prog_public originalProgram.prog_main =
    CompCert4Lean.Common.AST.program.mk _ originalProgram.prog_public originalProgram.prog_main
  congr 1
  change List.map (transform_program_globdef changedFun) originalProgram.prog_defs =
    List.map (fun (id, gd) => (id, replaced id leafDecl sgDecl bcsgDecl puDecl igDecl caDecl gd)) originalProgram.prog_defs
  apply List.map_congr_left
  intro g mem
  by_cases key : g.1 = Source.sparse.id.nextelement
  · have selected := selected_def mem key
    subst g
    simp [transform_program_globdef, changedFun, replaced]
  · by_cases key' : g.1 = Source.sparse.id.refine_sg_pure
    · have selected := selected_sg_def mem key'
      subst g
      simp [transform_program_globdef, changedFun, replaced, sg_ne_leaf, key]
    · by_cases key3 : g.1 = Source.sparse.id.bestcell_sg_core
      · have selected := selected_bcsg_def mem key3
        subst g
        simp [transform_program_globdef, changedFun, replaced, bcsg_ne_leaf, bcsg_ne_sg, key, key']
      · by_cases key4 : g.1 = Source.sparse.id.nv_put_core
        · have selected := selected_pu_def mem key4
          subst g
          simp [transform_program_globdef, changedFun, replaced, pu_ne_leaf, pu_ne_sg, pu_ne_bcsg, key,
            key', key3]
        · by_cases key5 : g.1 = Source.sparse.id.isautom_sg_core
          · have selected := selected_ig_def mem key5
            subst g
            simp [transform_program_globdef, changedFun, replaced, ig_ne_leaf, ig_ne_sg, ig_ne_bcsg, ig_ne_pu, key, key', key3, key4]
          · by_cases key6 : g.1 = Source.sparse.id.cheapautom_sg
            · have selected := selected_ca_def mem key6
              subst g
              simp [transform_program_globdef, changedFun, replaced, Source.sparse.fn.cheapautom_sg_eq,
                ca_ne_leaf, ca_ne_sg, ca_ne_bcsg, ca_ne_pu, ca_ne_ig, key, key', key3, key4, key5]
            · obtain ⟨id, gd⟩ := g
              cases gd with
              | Gvar v => simp [transform_program_globdef, replaced, key, key', key3, key4, key5, key6]
              | Gfun f =>
                cases f with
                | External =>
                  simp [transform_program_globdef, changedFun, replaced, key, key', key3, key4, key5, key6]
                | Internal fn =>
                  have other : fn ≠ Source.dense.fn.nextelement :=
                    fun same => key (selected_fun mem same)
                  have other' : fn ≠ Source.sparse.fn.refine_sg_pure :=
                    fun same => key' (selected_sg_fun mem same)
                  have other3 : fn ≠ Source.sparse.fn.bestcell_sg_core :=
                    fun same => key3 (selected_bcsg_fun mem same)
                  have other4 : fn ≠ Source.sparse.fn.nv_put_core :=
                    fun same => key4 (selected_pu_fun mem same)
                  have other5 : fn ≠ Source.sparse.fn.isautom_sg_core :=
                    fun same => key5 (selected_ig_fun mem same)
                  have other6 : fn ≠ Source.dense.fn.cheapautom :=
                    fun same => key6 (selected_ca_fun mem same)
                  simp [transform_program_globdef, changedFun, replaced, other, other', other3, other4,
                    other5, other6, key, key', key3, key4, key5, key6]

open Common.Linking

private def changedRelation (_ : Unit) (f tf : Clight.fundef) : Prop := tf = changedFun f

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem matched :
    match_program_gen changedRelation Eq () originalProgram changedProgram := by
  rw [← externalized_eq]
  refine ⟨?_, rfl, rfl⟩
  change Lib.Coqlib.list_forall2 _ originalProgram.prog_defs (originalProgram.prog_defs.map _)
  generalize originalProgram.prog_defs = ds
  induction ds with
  | nil => exact .nil _
  | cons g gs ih =>
    obtain ⟨id, gd⟩ := g
    refine .cons _ _ ?_ ih
    cases gd with
    | Gfun f => exact ⟨rfl, .match_globdef_fun _ _ _ () _ _ trivial rfl⟩
    | Gvar v =>
      cases v
      exact ⟨rfl, .match_globdef_var _ _ _ _ _ (.match_globvar_intro _ _ _ _ _ _ rfl)⟩

private abbrev oldEnv := globalenv Source.sparse.locals
private abbrev newEnv := globalenv externalSource

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem sameSymbols : Senv.equiv (Genv.to_senv oldEnv.genv_genv) (Genv.to_senv newEnv.genv_genv) :=
  Genv.senv_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_eval {e le m} :
    (∀ a v, eval_expr oldEnv e le m a v → eval_expr newEnv e le m a v) ∧
    (∀ a b ofs bf, eval_lvalue oldEnv e le m a b ofs bf → eval_lvalue newEnv e le m a b ofs bf) := by
  apply eval_expr_lvalue_ind
  · exact fun _ _ => .const_int _ _
  · exact fun _ _ => .const_float _ _
  · exact fun _ _ => .const_single _ _
  · exact fun _ _ => .const_long _ _
  · exact fun _ _ _ h => .eval_Etempvar _ _ _ h
  · exact fun _ _ _ _ _ ih => .eval_Eaddrof _ _ _ _ ih
  · exact fun _ _ _ _ _ _ ih h => .unary _ _ _ _ _ ih h
  · exact fun _ _ _ _ _ _ _ _ ih₁ _ ih₂ h => .binary _ _ _ _ _ _ _ ih₁ ih₂ h
  · exact fun _ _ _ _ _ ih h => .cast _ _ _ _ ih h
  · exact fun _ _ => .sizeof_type _ _
  · exact fun _ _ => .alignof_type _ _
  · exact fun _ _ _ _ _ _ ih h => .eval_Elvalue _ _ _ _ _ ih h
  · exact fun _ _ _ h => .eval_Evar_local _ _ _ h
  · intro id loc ty hlocal hglobal
    refine .eval_Evar_global _ _ _ hlocal ?_
    rw [show Genv.find_symbol newEnv.genv_genv id = Genv.find_symbol oldEnv.genv_genv id from sameSymbols.1 id]
    exact hglobal
  · exact fun _ _ _ _ _ ih => .eval_Ederef _ _ _ _ ih
  · exact fun _ _ _ _ _ _ _ _ _ _ _ ih htype hco hoff =>
      .eval_Efield_struct _ _ _ _ _ _ _ _ _ _ ih htype hco hoff
  · exact fun _ _ _ _ _ _ _ _ _ _ _ ih htype hco hoff =>
      .eval_Efield_union _ _ _ _ _ _ _ _ _ _ ih htype hco hoff

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_exprlist {e le m args ts vals}
    (h : eval_exprlist oldEnv e le m args ts vals) : eval_exprlist newEnv e le m args ts vals := by
  induction h with
  | nil => exact .nil
  | cons a rest ty types v1 v2 vs he hc _ ih =>
    exact .cons _ _ _ _ _ _ _ (transfer_eval.1 _ _ he) hc ih


omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_alloc {e m vars e' m'}
    (h : alloc_variables oldEnv e m vars e' m') : alloc_variables newEnv e m vars e' m' := by
  induction h with
  | nil => exact .nil _ _
  | cons _ _ _ _ _ _ _ _ _ heap _ ih => exact .cons _ _ _ _ _ _ _ _ _ heap ih

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_entry {f args m e le m'}
    (h : function_entry2 oldEnv f args m e le m') : function_entry2 newEnv f args m e le m' := by
  cases h with
  | intro vars params disj alloc bind => exact .intro vars params disj (transfer_alloc alloc) bind

omit [SentinelFree] in
private theorem transfer_external (oracle : MachineState → UInt64) {ef args m t v m'}
    (h : external_call Statement.xi ef (Genv.to_senv oldEnv.genv_genv) args m t v m') :
    external_call (hybridCalls oracle) ef (Genv.to_senv newEnv.genv_genv) args m t v m' := by
  have call := external_call_symbols_preserved_proof Statement.xi ef _ _ _ _ _ _ _ sameSymbols h
  have ext {name sg} (c : external_functions_sem Statement.xi name sg
      (Genv.to_senv newEnv.genv_genv) args m t v m') :
      external_functions_sem (hybridCalls oracle) name sg (Genv.to_senv newEnv.genv_genv) args m t v m' := by
    change Statement.extSem name sg _ _ _ _ _ _ at c
    by_cases leaf : name = leafName ∧ sg = leafSignature
    · obtain ⟨rfl, rfl⟩ := leaf
      exact False.elim (by
        have nr : leafName ≠ Statement.nameSysread := by decide +kernel
        have nw : leafName ≠ Statement.nameSyswrite := by decide +kernel
        simp [Statement.extSem, Statement.noSem, nr, nw] at c)
    · by_cases sgc : name = sgName ∧ sg = sgSignature
      · obtain ⟨rfl, rfl⟩ := sgc
        exact False.elim (by
          have nr : sgName ≠ Statement.nameSysread := by decide +kernel
          have nw : sgName ≠ Statement.nameSyswrite := by decide +kernel
          simp [Statement.extSem, Statement.noSem, nr, nw] at c)
      · by_cases bcsgc : name = bcsgName ∧ sg = bcsgSignature
        · obtain ⟨rfl, rfl⟩ := bcsgc
          exact False.elim (by
            have nr : bcsgName ≠ Statement.nameSysread := by decide +kernel
            have nw : bcsgName ≠ Statement.nameSyswrite := by decide +kernel
            simp [Statement.extSem, Statement.noSem, nr, nw] at c)
        · by_cases puc : name = puName ∧ sg = puSignature
          · obtain ⟨rfl, rfl⟩ := puc
            exact False.elim (by
              have nr : puName ≠ Statement.nameSysread := by decide +kernel
              have nw : puName ≠ Statement.nameSyswrite := by decide +kernel
              simp [Statement.extSem, Statement.noSem, nr, nw] at c)
          · by_cases igc : name = igName ∧ sg = igSignature
            · obtain ⟨rfl, rfl⟩ := igc
              exact False.elim (by
                have nr : igName ≠ Statement.nameSysread := by decide +kernel
                have nw : igName ≠ Statement.nameSyswrite := by decide +kernel
                simp [Statement.extSem, Statement.noSem, nr, nw] at c)
            · by_cases cac : name = caSgName ∧ sg = caSignature
              · obtain ⟨rfl, rfl⟩ := cac
                exact False.elim (by
                  have nr : caSgName ≠ Statement.nameSysread := by decide +kernel
                  have nw : caSgName ≠ Statement.nameSyswrite := by decide +kernel
                  simp [Statement.extSem, Statement.noSem, nr, nw] at c)
              · change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
                  else if name = sgName ∧ sg = sgSignature then Footprint.Sem Sparse.RefineSg.spec
                  else if name = bcsgName ∧ sg = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
                  else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
                  else if name = igName ∧ sg = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
                  else if name = caSgName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
                  else Statement.extSem name sg) _ _ _ _ _ _
                simpa only [ite_eq_right leaf, ite_eq_right sgc, ite_eq_right bcsgc, ite_eq_right puc,
                  ite_eq_right igc, ite_eq_right cac] using c
  have builtin {name sg} (c : builtin_or_external_sem Statement.xi name sg
      (Genv.to_senv newEnv.genv_genv) args m t v m') :
      builtin_or_external_sem (hybridCalls oracle) name sg (Genv.to_senv newEnv.genv_genv) args m t v m' := by
    unfold builtin_or_external_sem at c ⊢
    cases found : Common.Builtins.lookup_builtin_function name sg with
    | some bf => simpa only [found] using c
    | none =>
      simp only [found] at c ⊢
      exact ext c
  cases ef <;> first | exact call | exact ext call | exact builtin call

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_find {v f} (h : Genv.find_funct oldEnv.genv_genv v = some f) :
    Genv.find_funct newEnv.genv_genv v = some (changedFun f) := by
  obtain ⟨_, f', found, rfl, _⟩ :=
    Genv.find_funct_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched _ _ h
  exact found

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem same_type (f : Clight.fundef) : type_of_fundef (changedFun f) = type_of_fundef f := by
  classical
  cases f with
  | External => rfl
  | Internal fn =>
    by_cases key : fn = Source.dense.fn.nextelement
    · subst fn
      simp [changedFun, leafDecl, externalDecl, type_of_fundef, type_of_function]
    · by_cases key' : fn = Source.sparse.fn.refine_sg_pure
      · subst fn
        simp [changedFun, sgDecl, externalDecl, type_of_fundef, type_of_function, sg_ne_leaf]
      · by_cases key3 : fn = Source.sparse.fn.bestcell_sg_core
        · subst fn
          simp [changedFun, bcsgDecl, externalDecl, type_of_fundef, type_of_function, bcsg_ne_leaf,
            bcsg_ne_sg]
        · by_cases key4 : fn = Source.sparse.fn.nv_put_core
          · subst fn
            simp [changedFun, puDecl, externalDecl, type_of_fundef, type_of_function, pu_ne_leaf,
              pu_ne_sg, pu_ne_bcsg]
          · by_cases key5 : fn = Source.sparse.fn.isautom_sg_core
            · subst fn
              simp [changedFun, igDecl, externalDecl, type_of_fundef, type_of_function, ig_ne_leaf, ig_ne_sg, ig_ne_bcsg, ig_ne_pu]
            · by_cases key6 : fn = Source.dense.fn.cheapautom
              · subst fn
                simp [changedFun, caDecl, externalDecl, type_of_fundef, type_of_function,
                  Source.sparse.fn.cheapautom_sg_eq, ca_ne_leaf, ca_ne_sg, ca_ne_bcsg, ca_ne_pu, ca_ne_ig]
              · simp [changedFun, key, key', key3, key4, key5, key6]

-- Only a pending call changes its function declaration. Ordinary executions
-- retain the caller body and continuation, including at the leaf return.
private noncomputable def changedState : state → state
  | .Callstate f args k m => .Callstate (changedFun f) args k m
  | s => s

omit [SentinelFree] in
private theorem transfer_step (oracle : MachineState → UInt64) (reg : SgRegistered) {s t s'}
    (ok : Ordinary s) (h : step2 Statement.xi oldEnv s t s') :
    step2 (hybridCalls oracle) newEnv (changedState s) t (changedState s') := by
  cases h
  case step_assign =>
    exact .step_assign _ _ _ _ _ _ _ _ _ _ _ _ _
      (transfer_eval.2 _ _ _ _ ‹_›) (transfer_eval.1 _ _ ‹_›) ‹_› ‹_›
  case step_set => exact .step_set _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›)
  case step_call =>
    exact .step_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›
      (transfer_eval.1 _ _ ‹_›) (transfer_exprlist ‹_›) (transfer_find ‹_›) ((same_type _).trans ‹_›)
  case step_builtin =>
    exact .step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ (transfer_exprlist ‹_›) (transfer_external oracle ‹_›)
  case step_ifthenelse =>
    exact .step_ifthenelse _ _ _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›) ‹_›
  case step_return_1 =>
    exact .step_return_1 _ _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›) ‹_› ‹_›
  case step_switch =>
    exact .step_switch _ _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›) ‹_›
  case step_internal_function =>
    rename_i f args k m e le m' entry
    change f ≠ Source.dense.fn.nextelement ∧ _ at ok
    have notSg : f ≠ Source.sparse.fn.refine_sg_pure := fun e => by
      obtain ⟨R, mem, hR⟩ := reg.recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notBcsg : f ≠ Source.sparse.fn.bestcell_sg_core := fun e => by
      obtain ⟨R, mem, hR⟩ := reg.recordedBcsg
      exact ok.2 R mem (hR.trans e.symm)
    have notPu : f ≠ Source.sparse.fn.nv_put_core := fun e => by
      obtain ⟨R, mem, hR⟩ := reg.recordedPu
      exact ok.2 R mem (hR.trans e.symm)
    have notIg : f ≠ Source.sparse.fn.isautom_sg_core := fun e => by
      obtain ⟨R, mem, hR⟩ := reg.recordedIg
      exact ok.2 R mem (hR.trans e.symm)
    have notCa : f ≠ Source.dense.fn.cheapautom := fun e => by
      obtain ⟨R, mem, hR⟩ := reg.recordedCa
      exact ok.2 R mem (hR.trans e.symm)
    simpa [changedState, changedFun, ok.1, notSg, notBcsg, notPu, notIg, notCa, step2] using
      (step_internal_function f args k m e le m' (transfer_entry entry) :
      step2 (hybridCalls oracle) newEnv (.Callstate (.Internal f) args k m) E0 _)
  case step_external_function =>
    exact .step_external_function _ _ _ _ _ _ _ _ _ _ (transfer_external oracle ‹_›)
  all_goals constructor <;> assumption

private theorem external_leaf_call (oracle : MachineState → UInt64) {args m r}
    (cert : LeafResult oldEnv args m r) (k : cont) :
    step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal Source.dense.fn.nextelement) args k m)) E0
      (.Returnstate (.Vint (NautyVerified.Word.ir r)) k m) := by
  classical
  simp only [changedState, changedFun]
  apply step_external_function
  have leaf := external_of_leaf oracle cert (Genv.to_senv newEnv.genv_genv)
  change (if leafName = leafName ∧ leafSignature = leafSignature then LeafExternal oracle
    else if leafName = sgName ∧ leafSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if leafName = bcsgName ∧ leafSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if leafName = puName ∧ leafSignature = puSignature then Footprint.Sem PutCore.spec
    else if leafName = igName ∧ leafSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if leafName = caSgName ∧ leafSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem leafName leafSignature) _ _ _ _ _ _
  simpa using leaf

omit [SentinelFree] in
/-- A recorded call of `refine_sg_pure` is one step of the external `refine_sg_pure`, to a
memory with the contents of the call's exit memory. -/
private theorem external_sg_call (oracle : MachineState → UInt64) {R : RecordedFunction}
    (hfn : R.fn = Source.sparse.fn.refine_sg_pure)
    (hcert : ∀ ge args m v m', R.cert ge args m v m' →
      Sparse.RefineSg.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m')
    {args m v m'} (cert : R.cert oldEnv args m v m') (k : cont) :
    ∃ m'', step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal R.fn) args k m)) E0 (.Returnstate v k m'') ∧ Same m' m'' := by
  classical
  obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
  rw [hfn]
  refine ⟨m'', ?_, same⟩
  simp only [changedState, changedFun, sg_ne_leaf, ite_false, sgDecl, externalDecl]
  apply step_external_function
  change (if sgName = leafName ∧ sgSignature = leafSignature then LeafExternal oracle
    else if sgName = sgName ∧ sgSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if sgName = bcsgName ∧ sgSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if sgName = puName ∧ sgSignature = puSignature then Footprint.Sem PutCore.spec
    else if sgName = igName ∧ sgSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if sgName = caSgName ∧ sgSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem sgName sgSignature) _ _ _ _ _ _
  have ne : ¬ (sgName = leafName ∧ sgSignature = leafSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  rw [ite_eq_right ne, ite_eq_left ⟨rfl, rfl⟩]
  cases sem with
  | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
    exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

omit [SentinelFree] in
/-- A recorded call of `bestcell_sg_core` is one step of the external `bestcell_sg_core`, to
a memory with the contents of the call's exit memory. -/
private theorem external_bcsg_call (oracle : MachineState → UInt64) {R : RecordedFunction}
    (hfn : R.fn = Source.sparse.fn.bestcell_sg_core)
    (hcert : ∀ ge args m v m', R.cert ge args m v m' →
      Sparse.BestcellSgCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m')
    {args m v m'} (cert : R.cert oldEnv args m v m') (k : cont) :
    ∃ m'', step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal R.fn) args k m)) E0 (.Returnstate v k m'') ∧ Same m' m'' := by
  classical
  obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
  rw [hfn]
  refine ⟨m'', ?_, same⟩
  simp only [changedState, changedFun, bcsg_ne_leaf, bcsg_ne_sg, ite_false, bcsgDecl, externalDecl]
  apply step_external_function
  change (if bcsgName = leafName ∧ bcsgSignature = leafSignature then LeafExternal oracle
    else if bcsgName = sgName ∧ bcsgSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if bcsgName = bcsgName ∧ bcsgSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if bcsgName = puName ∧ bcsgSignature = puSignature then Footprint.Sem PutCore.spec
    else if bcsgName = igName ∧ bcsgSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if bcsgName = caSgName ∧ bcsgSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem bcsgName bcsgSignature) _ _ _ _ _ _
  have ne : ¬ (bcsgName = leafName ∧ bcsgSignature = leafSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne' : ¬ (bcsgName = sgName ∧ bcsgSignature = sgSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  rw [ite_eq_right ne, ite_eq_right ne', ite_eq_left ⟨rfl, rfl⟩]
  cases sem with
  | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
    exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

omit [SentinelFree] in
/-- A recorded call of the sparse `nv_put_core` is one step of the external `nv_put_core`, to
a memory with the contents of the call's exit memory. -/
private theorem external_pu_call (oracle : MachineState → UInt64) {R : RecordedFunction}
    (hfn : R.fn = Source.sparse.fn.nv_put_core)
    (hcert : ∀ ge args m v m', R.cert ge args m v m' →
      PutCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m')
    {args m v m'} (cert : R.cert oldEnv args m v m') (k : cont) :
    ∃ m'', step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal R.fn) args k m)) E0 (.Returnstate v k m'') ∧ Same m' m'' := by
  classical
  obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
  rw [hfn]
  refine ⟨m'', ?_, same⟩
  simp only [changedState, changedFun, pu_ne_leaf, pu_ne_sg, pu_ne_bcsg, ite_false, puDecl, externalDecl]
  apply step_external_function
  change (if puName = leafName ∧ puSignature = leafSignature then LeafExternal oracle
    else if puName = sgName ∧ puSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if puName = bcsgName ∧ puSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if puName = puName ∧ puSignature = puSignature then Footprint.Sem PutCore.spec
    else if puName = igName ∧ puSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if puName = caSgName ∧ puSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem puName puSignature) _ _ _ _ _ _
  have ne : ¬ (puName = leafName ∧ puSignature = leafSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne' : ¬ (puName = sgName ∧ puSignature = sgSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne'' : ¬ (puName = bcsgName ∧ puSignature = bcsgSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  rw [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_left ⟨rfl, rfl⟩]
  cases sem with
  | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
    exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

omit [SentinelFree] in
/-- A recorded call of `ig` is one step of its external, to a memory with the contents of
the call's exit memory. -/
private theorem external_ig_call (oracle : MachineState → UInt64) {R : RecordedFunction}
    (hfn : R.fn = Source.sparse.fn.isautom_sg_core)
    (hcert : ∀ ge args m v m', R.cert ge args m v m' →
      Sparse.IsautomSgCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m')
    {args m v m'} (cert : R.cert oldEnv args m v m') (k : cont) :
    ∃ m'', step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal R.fn) args k m)) E0 (.Returnstate v k m'') ∧ Same m' m'' := by
  classical
  obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
  rw [hfn]
  refine ⟨m'', ?_, same⟩
  simp only [changedState, changedFun, ig_ne_leaf, ig_ne_sg, ig_ne_bcsg, ig_ne_pu, ite_false, igDecl, externalDecl]
  apply step_external_function
  change (if igName = leafName ∧ igSignature = leafSignature then LeafExternal oracle
    else if igName = sgName ∧ igSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if igName = bcsgName ∧ igSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if igName = puName ∧ igSignature = puSignature then Footprint.Sem PutCore.spec
    else if igName = igName ∧ igSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if igName = caSgName ∧ igSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem igName igSignature) _ _ _ _ _ _
  have ne0 : ¬ (igName = leafName ∧ igSignature = leafSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne1 : ¬ (igName = sgName ∧ igSignature = sgSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne2 : ¬ (igName = bcsgName ∧ igSignature = bcsgSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne3 : ¬ (igName = puName ∧ igSignature = puSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  rw [ite_eq_right ne0, ite_eq_right ne1, ite_eq_right ne2, ite_eq_right ne3, ite_eq_left ⟨rfl, rfl⟩]
  cases sem with
  | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
    exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

omit [SentinelFree] in
/-- A recorded call of `ca` is one step of its external, to a memory with the contents of
the call's exit memory. -/
private theorem external_ca_call (oracle : MachineState → UInt64) {R : RecordedFunction}
    (hfn : R.fn = Source.dense.fn.cheapautom)
    (hcert : ∀ ge args m v m', R.cert ge args m v m' →
      CheapautomLeaf.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m')
    {args m v m'} (cert : R.cert oldEnv args m v m') (k : cont) :
    ∃ m'', step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal R.fn) args k m)) E0 (.Returnstate v k m'') ∧ Same m' m'' := by
  classical
  obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
  rw [hfn]
  refine ⟨m'', ?_, same⟩
  simp only [changedState, changedFun, ca_ne_leaf, ca_ne_sg, ca_ne_bcsg, ca_ne_pu, ca_ne_ig, ite_false, caDecl, externalDecl]
  apply step_external_function
  change (if caSgName = leafName ∧ caSignature = leafSignature then LeafExternal oracle
    else if caSgName = sgName ∧ caSignature = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if caSgName = bcsgName ∧ caSignature = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if caSgName = puName ∧ caSignature = puSignature then Footprint.Sem PutCore.spec
    else if caSgName = igName ∧ caSignature = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if caSgName = caSgName ∧ caSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem caSgName caSignature) _ _ _ _ _ _
  have ne0 : ¬ (caSgName = leafName ∧ caSignature = leafSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne1 : ¬ (caSgName = sgName ∧ caSignature = sgSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne2 : ¬ (caSgName = bcsgName ∧ caSignature = bcsgSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne3 : ¬ (caSgName = puName ∧ caSignature = puSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  have ne4 : ¬ (caSgName = igName ∧ caSignature = igSignature) := fun h => by
    have := h.1; revert this; decide +kernel
  rw [ite_eq_right ne0, ite_eq_right ne1, ite_eq_right ne2, ite_eq_right ne3, ite_eq_right ne4, ite_eq_left ⟨rfl, rfl⟩]
  cases sem with
  | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
    exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

-- `refine_cells` belongs to `naugraph.c`, which the sparse harness does not link.
-- A recorded call of it is unreachable: every pending call of a sparse run is to
-- a function of the sparse program.
private def identifiesCells : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.refine_cells.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.refine_cells.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.refine_cells.fn_temps.map Prod.fst)
  | _ => false

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem cells_absent : originalProgram.prog_defs.filter (identifiesCells ∘ Prod.snd) = [] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem cells_not_def {id} (mem : (id, Gfun (.Internal Source.dense.fn.refine_cells)) ∈ originalProgram.prog_defs) :
    False := by
  have h : (id, Gfun (.Internal Source.dense.fn.refine_cells)) ∈
      originalProgram.prog_defs.filter (identifiesCells ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesCells]⟩
  rw [cells_absent] at h
  exact List.not_mem_nil h

-- `refine_trivial` belongs to `naugraph.c` too.
private def identifiesTriv : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.refine_trivial.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.refine_trivial.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.refine_trivial.fn_temps.map Prod.fst)
  | _ => false

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem triv_absent : originalProgram.prog_defs.filter (identifiesTriv ∘ Prod.snd) = [] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem triv_not_def {id} (mem : (id, Gfun (.Internal Source.dense.fn.refine_trivial)) ∈ originalProgram.prog_defs) :
    False := by
  have h : (id, Gfun (.Internal Source.dense.fn.refine_trivial)) ∈
      originalProgram.prog_defs.filter (identifiesTriv ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesTriv]⟩
  rw [triv_absent] at h
  exact List.not_mem_nil h

-- So does `bestcell_core`.
private def identifiesBc : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.bestcell_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.bestcell_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.bestcell_core.fn_temps.map Prod.fst)
  | _ => false

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bc_absent : originalProgram.prog_defs.filter (identifiesBc ∘ Prod.snd) = [] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bc_not_def {id} (mem : (id, Gfun (.Internal Source.dense.fn.bestcell_core)) ∈ originalProgram.prog_defs) :
    False := by
  have h : (id, Gfun (.Internal Source.dense.fn.bestcell_core)) ∈
      originalProgram.prog_defs.filter (identifiesBc ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesBc]⟩
  rw [bc_absent] at h
  exact List.not_mem_nil h

-- So does `isautom_core`.
private def identifiesIa : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.isautom_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.isautom_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.isautom_core.fn_temps.map Prod.fst)
  | _ => false

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ia_absent : originalProgram.prog_defs.filter (identifiesIa ∘ Prod.snd) = [] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ia_not_def {id} (mem : (id, Gfun (.Internal Source.dense.fn.isautom_core)) ∈ originalProgram.prog_defs) :
    False := by
  have h : (id, Gfun (.Internal Source.dense.fn.isautom_core)) ∈
      originalProgram.prog_defs.filter (identifiesIa ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesIa]⟩
  rw [ia_absent] at h
  exact List.not_mem_nil h

-- So does `refine_core`.
private def identifiesRc : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.refine_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.refine_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.refine_core.fn_temps.map Prod.fst)
  | _ => false

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rc_absent : originalProgram.prog_defs.filter (identifiesRc ∘ Prod.snd) = [] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rc_not_def {id} (mem : (id, Gfun (.Internal Source.dense.fn.refine_core)) ∈ originalProgram.prog_defs) :
    False := by
  have h : (id, Gfun (.Internal Source.dense.fn.refine_core)) ∈
      originalProgram.prog_defs.filter (identifiesRc ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesRc]⟩
  rw [rc_absent] at h
  exact List.not_mem_nil h

-- So does `permset_core`.
private def identifiesPs : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.permset_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.permset_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.permset_core.fn_temps.map Prod.fst)
  | _ => false

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_absent : originalProgram.prog_defs.filter (identifiesPs ∘ Prod.snd) = [] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_not_def {id} (mem : (id, Gfun (.Internal Source.dense.fn.permset_core)) ∈ originalProgram.prog_defs) :
    False := by
  have h : (id, Gfun (.Internal Source.dense.fn.permset_core)) ∈
      originalProgram.prog_defs.filter (identifiesPs ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesPs]⟩
  rw [ps_absent] at h
  exact List.not_mem_nil h

-- So does the dense `nv_put_core`: the sparse program's `nv_put_core` is a different function.
private def identifiesDpu : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.nv_put_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.nv_put_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.nv_put_core.fn_temps.map Prod.fst)
  | _ => false

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem dpu_absent : originalProgram.prog_defs.filter (identifiesDpu ∘ Prod.snd) = [] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem dpu_not_def {id} (mem : (id, Gfun (.Internal Source.dense.fn.nv_put_core)) ∈ originalProgram.prog_defs) :
    False := by
  have h : (id, Gfun (.Internal Source.dense.fn.nv_put_core)) ∈
      originalProgram.prog_defs.filter (identifiesDpu ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesDpu]⟩
  rw [dpu_absent] at h
  exact List.not_mem_nil h

/-- Every pending call is to a function of the sparse program. -/
private def Found (s : state) : Prop :=
  ∀ fd args k m, s = .Callstate fd args k m → ∃ id, (id, Gfun fd) ∈ originalProgram.prog_defs

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem found_step {s t s'} (h : step2 Statement.xi oldEnv s t s') : Found s' := by
  intro fd args k m e
  cases h <;> cases e
  exact Genv.find_funct_inversion _ _ _ _ _ ‹_›

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem found_initial {s} (init : initial_state Source.sparse.locals s) : Found s := by
  cases init with
  | intro b f m hm hs hf ht =>
    intro fd args k m' e
    cases e
    exact Genv.find_funct_ptr_inversion _ _ _ _ _ hf

private theorem externalStar (oracle : MachineState → UInt64) (reg : SgRegistered) {s t s'}
    (run : Steps Statement.xi oldEnv s t s') (found : Found s) :
    ∀ {s₂}, SameState (changedState s) s₂ → ∃ s₂', star (step2 (hybridCalls oracle)) newEnv s₂ t s₂' ∧
      SameState (changedState s') s₂' := by
  induction run with
  | refl => exact fun r => ⟨_, .star_refl _, r⟩
  | step ok h _ ih =>
    intro s₂ r
    obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) (transfer_step oracle reg ok h)
    obtain ⟨s₄, run, r₄⟩ := ih (found_step h) r₃
    exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
  | leaf cert _ _ ih =>
    intro s₂ r
    obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) (external_leaf_call oracle cert _)
    obtain ⟨s₄, run, r₄⟩ := ih (fun _ _ _ _ e => by cases e) r₃
    exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
  | recorded mem cert _ _ ih =>
    intro s₂ r
    rcases reg.cases _ mem with hfn | hfn | hfn | hfn | hfn | hfn | hfn | ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩ |
      ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩
    · obtain ⟨id, def_⟩ := found _ _ _ _ rfl
      rw [hfn] at def_
      exact (cells_not_def def_).elim
    · obtain ⟨id, def_⟩ := found _ _ _ _ rfl
      rw [hfn] at def_
      exact (triv_not_def def_).elim
    · obtain ⟨id, def_⟩ := found _ _ _ _ rfl
      rw [hfn] at def_
      exact (bc_not_def def_).elim
    · obtain ⟨id, def_⟩ := found _ _ _ _ rfl
      rw [hfn] at def_
      exact (ia_not_def def_).elim
    · obtain ⟨id, def_⟩ := found _ _ _ _ rfl
      rw [hfn] at def_
      exact (rc_not_def def_).elim
    · obtain ⟨id, def_⟩ := found _ _ _ _ rfl
      rw [hfn] at def_
      exact (ps_not_def def_).elim
    · obtain ⟨id, def_⟩ := found _ _ _ _ rfl
      rw [hfn] at def_
      exact (dpu_not_def def_).elim
    · obtain ⟨m'', call, same⟩ := external_sg_call oracle hfn hcert cert _
      obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) call
      obtain ⟨s₄, run, r₄⟩ := ih (fun _ _ _ _ e => by cases e) (SameState.trans (.ret _ _ same) r₃)
      exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
    · obtain ⟨m'', call, same⟩ := external_bcsg_call oracle hfn hcert cert _
      obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) call
      obtain ⟨s₄, run, r₄⟩ := ih (fun _ _ _ _ e => by cases e) (SameState.trans (.ret _ _ same) r₃)
      exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
    · obtain ⟨m'', call, same⟩ := external_pu_call oracle hfn hcert cert _
      obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) call
      obtain ⟨s₄, run, r₄⟩ := ih (fun _ _ _ _ e => by cases e) (SameState.trans (.ret _ _ same) r₃)
      exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
    · obtain ⟨m'', call, same⟩ := external_ig_call oracle hfn hcert cert _
      obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) call
      obtain ⟨s₄, run, r₄⟩ := ih (fun _ _ _ _ e => by cases e) (SameState.trans (.ret _ _ same) r₃)
      exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
    · obtain ⟨m'', call, same⟩ := external_ca_call oracle hfn hcert cert _
      obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) call
      obtain ⟨s₄, run, r₄⟩ := ih (fun _ _ _ _ e => by cases e) (SameState.trans (.ret _ _ same) r₃)
      exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩


open NautyVerified.Statement Hex.GraphIso Common.Behaviors

/-- Clight with the original caller bodies and the Kraken leaf external. -/
abbrev externalClight (oracle : MachineState → UInt64) : semantics :=
  semantics2 (hybridCalls oracle) externalSource

omit [SentinelFree] in
private theorem hybridExt_norm (oracle : MachineState → UInt64) {name sg ge args m t v m'}
    (h : external_functions_sem (hybridCalls oracle) name sg ge args m t v m') :
    external_functions_sem (hybridCalls oracle) name sg ge args m (norm t) v m' := by
  change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
    else if name = sgName ∧ sg = sgSignature then Footprint.Sem Sparse.RefineSg.spec
    else if name = bcsgName ∧ sg = bcsgSignature then Footprint.Sem Sparse.BestcellSgCore.spec
    else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
    else if name = igName ∧ sg = igSignature then Footprint.Sem Sparse.IsautomSgCore.spec
    else if name = caSgName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
    else extSem name sg) _ _ _ _ _ _ at h ⊢
  by_cases leaf : name = leafName ∧ sg = leafSignature
  · simp only [ite_eq_left leaf] at h ⊢
    cases h
    constructor <;> assumption
  · by_cases sgc : name = sgName ∧ sg = sgSignature
    · simp only [ite_eq_right leaf, ite_eq_left sgc] at h ⊢
      cases h
      constructor <;> assumption
    · by_cases bcsgc : name = bcsgName ∧ sg = bcsgSignature
      · simp only [ite_eq_right leaf, ite_eq_right sgc, ite_eq_left bcsgc] at h ⊢
        cases h
        constructor <;> assumption
      · by_cases puc : name = puName ∧ sg = puSignature
        · simp only [ite_eq_right leaf, ite_eq_right sgc, ite_eq_right bcsgc, ite_eq_left puc] at h ⊢
          cases h
          constructor <;> assumption
        · by_cases igc : name = igName ∧ sg = igSignature
          · simp only [ite_eq_right leaf, ite_eq_right sgc, ite_eq_right bcsgc, ite_eq_right puc,
              ite_eq_left igc] at h ⊢
            cases h
            constructor <;> assumption
          · by_cases cac : name = caSgName ∧ sg = caSignature
            · simp only [ite_eq_right leaf, ite_eq_right sgc, ite_eq_right bcsgc, ite_eq_right puc,
                ite_eq_right igc, ite_eq_left cac] at h ⊢
              cases h
              constructor <;> assumption
            · simp only [ite_eq_right leaf, ite_eq_right sgc, ite_eq_right bcsgc, ite_eq_right puc,
                ite_eq_right igc, ite_eq_right cac] at h ⊢
              exact extSem_norm h

omit [SentinelFree] in
private theorem hybridCall_norm {oracle : MachineState → UInt64} {ef : Common.AST.external_function} {ge : Common.Globalenvs.Senv.t}
    {vargs : List val} {m : Common.Memory.mem} {t : trace} {v : val} {m' : Common.Memory.mem}
    (h : external_call (hybridCalls oracle) ef ge vargs m t v m') : external_call (hybridCalls oracle) ef ge vargs m (norm t) v m' := by
  have builtin : ∀ name sg, builtin_or_external_sem (hybridCalls oracle) name sg ge vargs m t v m' →
      builtin_or_external_sem (hybridCalls oracle) name sg ge vargs m (norm t) v m' := by
    intro name sg h
    unfold builtin_or_external_sem at h ⊢
    cases hl : Common.Builtins.lookup_builtin_function name sg with
    | some bf =>
      simp only [hl] at h ⊢
      cases h; exact .known_builtin_sem_intro _ _ _ (by assumption)
    | none =>
      simp only [hl] at h ⊢
      exact hybridExt_norm oracle h
  cases ef with
  | EF_external name sg => exact hybridExt_norm oracle h
  | EF_builtin name sg => exact builtin name sg h
  | EF_runtime name sg => exact builtin name sg h
  | EF_inline_asm text sg _ => exact h.elim
  | _ =>
    suffices e : norm t = t by rw [e]; exact h
    first
      | (cases h with
          | volatile_load_sem_intro _ _ _ _ _ hl => cases hl <;> rfl)
      | (cases h with
          | volatile_store_sem_intro _ _ _ _ _ _ hs => cases hs <;> rfl)
      | (cases h <;> rfl)

omit [SentinelFree] in
/-- A step with trace `t` is also a step with trace `norm t`. -/
private theorem hybridStep_norm {oracle : MachineState → UInt64} {ge : genv} {s s' : state} {t : trace} (h : step2 (hybridCalls oracle) ge s t s') :
    step2 (hybridCalls oracle) ge s (norm t) s' := by
  have h0 := h
  cases h with
  | step_builtin f result ef argTypes args k e le m vargs t vres m' hargs hcall =>
    exact .step_builtin f result ef argTypes args k e le m vargs _ vres m' hargs
      (hybridCall_norm hcall)
  | step_external_function ef argTypes resultType cc vargs k m vres t m' hcall =>
    exact .step_external_function ef argTypes resultType cc vargs k m vres _ m'
      (hybridCall_norm hcall)
  | _ => exact h0

omit [SentinelFree] in
omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_initial {s}
    (init : initial_state Source.sparse.locals s) : initial_state externalSource (changedState s) := by
  cases init with
  | intro b f m hm hs hf ht =>
    refine .intro b (changedFun f) m ?_ ?_ ?_ ((same_type f).trans ht)
    · exact Genv.init_mem_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched _ hm
    · change Genv.find_symbol newEnv.genv_genv Source.sparse.locals.prog_main = some b
      rw [show Genv.find_symbol newEnv.genv_genv Source.sparse.locals.prog_main =
        Genv.find_symbol oldEnv.genv_genv Source.sparse.locals.prog_main from
        sameSymbols.1 Source.sparse.locals.prog_main]
      exact hs
    · obtain ⟨_, f', found, rfl, _⟩ :=
        Genv.find_funct_ptr_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched _ _ hf
      exact found

/-- The reference executions of the externalized Clight: for each input text and
    chunking, the verified run of `main` with each recorded call made external. -/
theorem sparsenauty_external_refRuns (oracle : MachineState → UInt64) (reg : SgRegistered)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins) :
    RefRuns (externalClight oracle) Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf ins
      (Lib.Integers.Int.repr .Z0) (render (expectedSparse G)) := by
  intro s cs hs hc
  obtain ⟨m, init⟩ := init_mem_some_sparse
  obtain ⟨t, v, last, steps, rfl, ⟨σ, hσ⟩, hok, hw⟩ :=
    Proofs.SparseHarness.sparse_main_ok G ins s cs hins hn hmax hk hs hc [] m ⟨rfl, init⟩ .Kstop trivial
  obtain ⟨sF, run, final⟩ := externalStar oracle reg steps (found_initial (initial_main_sparse init))
    (SameState.refl _)
  cases final with
  | ret _ _ same₀ =>
  rename_i last'
  have endState : (externalClight oracle).final_state (.Returnstate (.Vint (Word.ir 0)) .Kstop last')
      (Word.ir 0) := .intro _ last'
  exact ⟨_, _, t, transfer_initial (initial_main_sparse init), run, endState, by rw [hσ]; rfl, hok, hw⟩

/-- Every input-consistent behavior of the externalized sparse Clight
    terminates with the sparse search result and calls the shim only as it accepts. -/
theorem sparsenauty_external_clight_correct (oracle : MachineState → UInt64) (reg : SgRegistered)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins)
    {beh : program_behavior} (runs : program_behaves (externalClight oracle) beh) (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) ∧
      SysOK Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf t :=
  behavior_of_reference_run (L := externalClight oracle)
    (semantics2_determinate (hybridCalls oracle) externalSource) (fun h => hybridStep_norm h)
    (sparsenauty_external_refRuns oracle reg G hn hmax hk hins) runs input

end NautyVerified.Hybrid.Sparse
