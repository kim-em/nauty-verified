import SameClight
import NautyVerified.Statement.Harness
import NautyVerified.Logic.Footprint
import NautyVerified.Logic.Recorded
import NautyVerified.Proofs.RefineTrivial.Spec

/-!
# External calls that respect memories with the same contents

`respects_of`: if every `EF_external` of a provider gives the same trace and
result, and memories with the same contents, from two memories with the same
contents, then so does every external function (CompCert's builtins,
volatile accesses, `malloc`, `free`, `memcpy`, annotations). `xi_respects`
instantiates it for the stock I/O models. With `SameState.step`, a Clight run
then transfers between such memories.

`recorded_dense`: the only recorded functions a dense run can call are
`refine_cells`, whose certificate is `RefineCells.Cert`, `refine_trivial`,
whose certificate is `RefineTrivial.Cert`, `bestcell_core`, whose certificate
is `BestcellCore.Cert`, `isautom_core`, whose certificate is `IsautomCore.Cert`,
`refine_core`, whose certificate is `RefineCore.Cert`, `permset_core`, whose certificate is
`PermsetCore.Cert`, the dense `nv_put_core`, whose certificate is `PutCore.Cert`, and
`cheapautom`, whose certificate is `CheapautomLeaf.Cert`. The registry's other entries,
`refine_sg_pure`, `bestcell_sg_core`, the sparse `nv_put_core` and `isautom_sg_core`, are
not defined in the dense program, and `Found` keeps every pending call to a defined function.
`triv_recorded`, `bestcell_recorded`, `isautom_recorded`, `refine_core_recorded`, `ps_recorded`,
`pu_recorded`, `ca_recorded`: `refine_trivial`, `bestcell_core`, `isautom_core`, `refine_core`,
`permset_core`, the dense `nv_put_core` and `cheapautom` are recorded.
-/

namespace NautyVerified.Hybrid

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open NautyVerified.Hybrid.SameContents

theorem extSem_same {name sg ge args m m' t v m₁} (h : Same m m')
    (e : Statement.extSem name sg ge args m t v m₁) :
    ∃ m₁', Statement.extSem name sg ge args m' t v m₁' ∧ Same m₁ m₁' := by
  unfold Statement.extSem at e ⊢
  by_cases h1 : name = Statement.nameSysread ∧ sg = Statement.sigSysread
  · rw [ite_eq_left h1] at e ⊢
    change Statement.SysreadStep _ _ _ _ _ _ at e
    cases e
    exact ⟨m', .intro _ _ _ _ _ _ _ _ ‹_› ‹_›, h⟩
  · rw [ite_eq_right h1] at e ⊢
    by_cases h2 : name = Statement.nameSyswrite ∧ sg = Statement.sigSyswrite
    · rw [ite_eq_left h2] at e ⊢
      change Statement.SyswriteStep _ _ _ _ _ _ at e
      cases e
      exact ⟨m', .intro _ _ _ _ _ _ _ ‹_›, h⟩
    · rw [ite_eq_right h2] at e
      exact e.elim

/-- If every `EF_external` of `xi` respects `Same`, so does every external function. -/
theorem respects_of (xi : ExternalCalls)
    (ext : ∀ {name sg ge args m m' t v m₁}, Same m m' →
      external_functions_sem xi name sg ge args m t v m₁ →
      ∃ m₁', external_functions_sem xi name sg ge args m' t v m₁' ∧ Same m₁ m₁')
    (asm : xi.inlineAssembly = Statement.xi.inlineAssembly) :
    ∀ ef, Respects xi ef := by
  intro ef ge vargs m m' t vres m₁ h e
  have builtin : ∀ name sg, builtin_or_external_sem xi name sg ge vargs m t vres m₁ →
      ∃ m₁', builtin_or_external_sem xi name sg ge vargs m' t vres m₁' ∧ Same m₁ m₁' := by
    intro name sg e
    unfold builtin_or_external_sem at e ⊢
    cases hl : Common.Builtins.lookup_builtin_function name sg with
    | some bf =>
      simp only [hl] at e ⊢
      cases e
      exact ⟨m', .known_builtin_sem_intro _ _ _ ‹_›, h⟩
    | none =>
      simp only [hl] at e ⊢
      exact ext h e
  cases ef with
  | EF_external name sg => exact ext h e
  | EF_builtin name sg => exact builtin name sg e
  | EF_runtime name sg => exact builtin name sg e
  | EF_vload chunk =>
    cases e
    rename_i load
    cases load
    · exact ⟨m', .volatile_load_sem_intro _ _ _ _ _ (.volatile_load_vol _ _ _ _ _ _ _ ‹_› ‹_› ‹_›), h⟩
    · rename_i hv hl
      exact ⟨m', .volatile_load_sem_intro _ _ _ _ _ (.volatile_load_nonvol _ _ _ _ _ hv (h.load _ _ _ ▸ hl)), h⟩
  | EF_vstore chunk =>
    cases e
    rename_i store
    cases store
    · exact ⟨m', .volatile_store_sem_intro _ _ _ _ _ _ (.volatile_store_vol _ _ _ _ _ _ _ ‹_› ‹_› ‹_›), h⟩
    · rename_i hv hs
      obtain ⟨k, hk, hsame⟩ := h.store hs
      exact ⟨k, .volatile_store_sem_intro _ _ _ _ _ _ (.volatile_store_nonvol _ _ _ _ _ _ hv hk), hsame⟩
  | EF_malloc =>
    cases e with
    | extcall_malloc_sem_intro sz _ m₂ b m₃ ha hs =>
      obtain ⟨hb, hsame⟩ := h.alloc (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.opp (size_chunk Mptr)) (CompCert4Lean.Lib.Integers.Ptrofs.unsigned sz)
      rw [ha] at hb hsame
      simp only at hb hsame
      obtain ⟨k, hk, hsame'⟩ := hsame.store hs
      exact ⟨k, .extcall_malloc_sem_intro sz m' _ b k (Prod.ext rfl hb.symm) hk, hsame'⟩
  | EF_free =>
    cases e
    · rename_i hl hf
      obtain ⟨k, hk, hsame⟩ := h.free hf
      exact ⟨k, .extcall_free_sem_ptr _ _ _ m' k (h.load _ _ _ ▸ hl) hk, hsame⟩
    · exact ⟨m', .extcall_free_sem_null m', h⟩
  | EF_memcpy sz al =>
    cases e
    rename_i hl hs
    obtain ⟨k, hk, hsame⟩ := h.storebytes hs
    exact ⟨k, .extcall_memcpy_sem_intro _ _ _ _ m' _ k ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      (h.loadbytes _ _ _ ▸ hl) hk, hsame⟩
  | EF_annot _ text targs =>
    cases e
    exact ⟨m', .extcall_annot_sem_intro _ m' _ ‹_›, h⟩
  | EF_annot_val _ text targ =>
    cases e
    exact ⟨m', .extcall_annot_val_sem_intro _ m' _ ‹_›, h⟩
  | EF_inline_asm text sg _ =>
    unfold external_call inline_assembly_sem at e
    rw [asm] at e
    exact e.elim
  | EF_debug _ _ _ =>
    cases e
    exact ⟨m', .extcall_debug_sem_intro _ m', h⟩

theorem SameContents.SameState.trans {s₁ s₂ s₃} (h₁ : SameState s₁ s₂) (h₂ : SameState s₂ s₃) :
    SameState s₁ s₃ := by
  cases h₁ <;> cases h₂ <;> constructor <;> exact Same.trans ‹_› ‹_›

theorem SameContents.SameState.refl : ∀ s, SameState s s
  | .State .. => .state _ _ _ _ _ (Same.refl _)
  | .Callstate .. => .call _ _ _ (Same.refl _)
  | .Returnstate .. => .ret _ _ (Same.refl _)

/-- The footprint call is deterministic. -/
theorem sem_det {S : Footprint.Spec} {ge ge' args m t t' v v' m' m''}
    (h : Footprint.Sem S ge args m t v m') (h' : Footprint.Sem S ge' args m t' v' m'') :
    t = t' ∧ v = v' ∧ m' = m'' := by
  cases h with
  | exec _ _ _ _ _ _ _ _ _ _ f lo _ rd rn w =>
  cases h' with
  | exec _ _ _ _ _ _ _ _ _ _ f' lo' _ rd' rn' w' =>
  obtain rfl := Option.some.inj (f.symm.trans f')
  obtain rfl := Option.some.inj (lo.symm.trans lo')
  obtain rfl := Option.some.inj (rd.symm.trans rd')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (rn.symm.trans rn'))
  obtain rfl := Option.some.inj (w.symm.trans w')
  exact ⟨rfl, rfl, rfl⟩

/-- The stock I/O models respect `Same`. -/
theorem xi_respects : ∀ ef, Respects Statement.xi ef :=
  respects_of _ (fun h e => extSem_same h e) rfl

section Found

open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs

/-- Every pending call of `s` is to a function defined in `p`. -/
def Found (p : Clight.program) (s : state) : Prop :=
  ∀ fd args k m, s = .Callstate fd args k m →
    ∃ id, (id, Gfun fd) ∈ (Ctypes.program_of_program p).prog_defs

theorem Found.step {xi p s t s'} (h : step2 xi (globalenv p) s t s') : Found p s' := by
  intro fd args k m e
  cases h <;> cases e
  exact Genv.find_funct_inversion _ _ _ _ _ ‹_›

theorem Found.initial {p s} (init : initial_state p s) : Found p s := by
  cases init with
  | intro b f m hm hs hf ht =>
    intro fd args k m' e
    cases e
    exact Genv.find_funct_ptr_inversion _ _ _ _ _ hf

theorem Found.ret {p v k m} : Found p (.Returnstate v k m) := fun _ _ _ _ e => by cases e

-- `refine_sg_pure` belongs to `nausparse.c`, which the dense harness does not link.
private def identifiesSg : globdef Clight.fundef Ctypes.type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.refine_sg_pure.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.refine_sg_pure.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.refine_sg_pure.fn_temps.map Prod.fst)
  | _ => false

set_option maxRecDepth 100000 in
private theorem sg_absent :
    (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesSg ∘ Prod.snd) = [] := rfl

/-- The dense program does not define `refine_sg_pure`. -/
theorem sg_not_dense {id}
    (mem : (id, Gfun (.Internal Source.sparse.fn.refine_sg_pure)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs) : False := by
  have h : (id, Gfun (.Internal Source.sparse.fn.refine_sg_pure)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesSg ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesSg]⟩
  rw [sg_absent] at h
  exact List.not_mem_nil h

-- So does `bestcell_sg_core`.
private def identifiesBcsg : globdef Clight.fundef Ctypes.type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.bestcell_sg_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.bestcell_sg_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.bestcell_sg_core.fn_temps.map Prod.fst)
  | _ => false

set_option maxRecDepth 100000 in
private theorem bcsg_absent :
    (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesBcsg ∘ Prod.snd) = [] := rfl

/-- The dense program does not define `bestcell_sg_core`. -/
theorem bcsg_not_dense {id}
    (mem : (id, Gfun (.Internal Source.sparse.fn.bestcell_sg_core)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs) : False := by
  have h : (id, Gfun (.Internal Source.sparse.fn.bestcell_sg_core)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesBcsg ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesBcsg]⟩
  rw [bcsg_absent] at h
  exact List.not_mem_nil h

-- So does the sparse `nv_put_core`; its temporaries' identifiers differ from the dense one's.
private def identifiesSpu : globdef Clight.fundef Ctypes.type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.nv_put_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.nv_put_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.nv_put_core.fn_temps.map Prod.fst)
  | _ => false

set_option maxRecDepth 100000 in
private theorem spu_absent :
    (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesSpu ∘ Prod.snd) = [] := rfl

/-- The dense program does not define the sparse `nv_put_core`. -/
theorem spu_not_dense {id}
    (mem : (id, Gfun (.Internal Source.sparse.fn.nv_put_core)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs) : False := by
  have h : (id, Gfun (.Internal Source.sparse.fn.nv_put_core)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesSpu ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesSpu]⟩
  rw [spu_absent] at h
  exact List.not_mem_nil h

-- So does `isautom_sg_core`, which only nausparse.c defines.
private def identifiesIg : globdef Clight.fundef Ctypes.type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.sparse.fn.isautom_sg_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.sparse.fn.isautom_sg_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.sparse.fn.isautom_sg_core.fn_temps.map Prod.fst)
  | _ => false

set_option maxRecDepth 100000 in
private theorem ig_absent :
    (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesIg ∘ Prod.snd) = [] := rfl

/-- The dense program does not define `isautom_sg_core`. -/
theorem ig_not_dense {id}
    (mem : (id, Gfun (.Internal Source.sparse.fn.isautom_sg_core)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs) : False := by
  have h : (id, Gfun (.Internal Source.sparse.fn.isautom_sg_core)) ∈
      (Ctypes.program_of_program Source.dense.locals).prog_defs.filter (identifiesIg ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by simp [identifiesIg]⟩
  rw [ig_absent] at h
  exact List.not_mem_nil h

/-- A recorded call in a dense run is of `refine_cells`, with `RefineCells.Cert` as
    its certificate, of `refine_trivial`, with `RefineTrivial.Cert`, or of
    `bestcell_core`, with `BestcellCore.Cert`, of `isautom_core`, with
    `IsautomCore.Cert`, of `refine_core`, with `RefineCore.Cert`, of `permset_core`, with
    `PermsetCore.Cert`, of the dense `nv_put_core`, with `PutCore.Cert`, or of `cheapautom`, with
    `CheapautomLeaf.Cert`: the other recorded functions, `refine_sg_pure`, `bestcell_sg_core`, the
    sparse `nv_put_core` and `isautom_sg_core`, are not defined in the dense program. -/
theorem recorded_dense {R : Logic.RecordedFunction} (mem : R ∈ Logic.recordedFunctions)
    {args k m} (found : Found Source.dense.locals (.Callstate (.Internal R.fn) args k m)) :
    (R.fn = Source.dense.fn.refine_cells ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        RefineCells.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.refine_trivial ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        RefineTrivial.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.bestcell_core ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        BestcellCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.isautom_core ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        IsautomCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.refine_core ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        RefineCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.permset_core ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        PermsetCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.nv_put_core ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        PutCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') ∨
    (R.fn = Source.dense.fn.cheapautom ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        CheapautomLeaf.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m') := by
  delta Logic.recordedFunctions at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, fun _ _ _ _ _ h => h⟩
  · obtain ⟨id, d⟩ := found _ _ _ _ rfl
    exact (sg_not_dense d).elim
  · exact .inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩)
  · exact .inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩))
  · obtain ⟨id, d⟩ := found _ _ _ _ rfl
    exact (bcsg_not_dense d).elim
  · exact .inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, fun _ _ _ _ _ h => h⟩))))))
  · obtain ⟨id, d⟩ := found _ _ _ _ rfl
    exact (spu_not_dense d).elim
  · obtain ⟨id, d⟩ := found _ _ _ _ rfl
    exact (ig_not_dense d).elim
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, fun _ _ _ _ _ h => h⟩))))))

/-- `cheapautom` is a recorded function. -/
theorem ca_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.cheapautom := by
  delta Logic.recordedFunctions
  simp

/-- The dense `nv_put_core` is a recorded function. -/
theorem pu_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.nv_put_core := by
  delta Logic.recordedFunctions
  simp

/-- `permset_core` is a recorded function. -/
theorem ps_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.permset_core := by
  delta Logic.recordedFunctions
  simp

/-- `refine_core` is a recorded function. -/
theorem refine_core_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.refine_core := by
  delta Logic.recordedFunctions
  simp

/-- `isautom_core` is a recorded function. -/
theorem isautom_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.isautom_core := by
  delta Logic.recordedFunctions
  simp

/-- `bestcell_core` is a recorded function. -/
theorem bestcell_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.bestcell_core := by
  delta Logic.recordedFunctions
  simp

/-- `refine_trivial` is a recorded function. -/
theorem triv_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.refine_trivial := by
  delta Logic.recordedFunctions
  simp

/-- `refine_cells` is a recorded function. -/
theorem cells_recorded : ∃ R ∈ Logic.recordedFunctions, R.fn = Source.dense.fn.refine_cells := by
  delta Logic.recordedFunctions
  simp

end Found

end NautyVerified.Hybrid
