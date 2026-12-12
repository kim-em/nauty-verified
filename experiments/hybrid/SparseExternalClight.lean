import ExternalTarget
import SparseExternalProgram
import NautyVerified.Statement.SparseFinal

/-! Sparse copy of `ExternalClight.lean`: the reference sparse run, with every
recorded `nextelement` call replaced by the Kraken-defined external. -/

namespace NautyVerified.Hybrid.Sparse

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000

open CompCert4Lean Cfrontend Clight Ctypes Common.AST Common.Events Common.Globalenvs
open Common.Smallstep Common.ExternalCalls Common.Values NautyVerified.Logic
open NautyVerified.Proofs.Nextelement

private abbrev originalProgram := program_of_program Source.sparse.locals
private abbrev changedProgram := program_of_program externalSource

private def leafDecl : Clight.fundef :=
  let f := Source.dense.fn.nextelement
  .External leafFunction (type_of_params f.fn_params) f.fn_return f.fn_callconv

private noncomputable def changedFun : Clight.fundef → Clight.fundef
  | .External ef ts ty cc => .External ef ts ty cc
  | .Internal fn => by
    classical
    exact if fn = Source.dense.fn.nextelement then leafDecl else .Internal fn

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

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem externalized_eq :
    transform_program changedFun originalProgram = changedProgram := by
  classical
  change CompCert4Lean.Common.AST.program.mk _ originalProgram.prog_public originalProgram.prog_main =
    CompCert4Lean.Common.AST.program.mk _ originalProgram.prog_public originalProgram.prog_main
  congr 1
  change List.map (transform_program_globdef changedFun) originalProgram.prog_defs =
    List.map (fun (id, gd) => (id, if id = Source.sparse.id.nextelement then Gfun leafDecl else gd))
      originalProgram.prog_defs
  apply List.map_congr_left
  intro g mem
  by_cases key : g.1 = Source.sparse.id.nextelement
  · have selected := selected_def mem key
    subst g
    simp [transform_program_globdef, changedFun, leafDecl]
  · obtain ⟨id, gd⟩ := g
    cases gd with
    | Gvar v => simp [transform_program_globdef, key]
    | Gfun f =>
      cases f with
      | External => simp [transform_program_globdef, changedFun, key]
      | Internal fn =>
        have other : fn ≠ Source.dense.fn.nextelement :=
          fun same => key (selected_fun mem same)
        simp [transform_program_globdef, changedFun, other, key]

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
        have nr : leafName ≠ Statement.nameRead := by decide +kernel
        have nw : leafName ≠ Statement.nameWrite := by decide +kernel
        simp [Statement.extSem, Statement.noSem, nr, nw] at c)
    · by_cases cells : name = cellsName ∧ sg = cellsSignature
      · obtain ⟨rfl, rfl⟩ := cells
        exact False.elim (by
          have nr : cellsName ≠ Statement.nameRead := by decide +kernel
          have nw : cellsName ≠ Statement.nameWrite := by decide +kernel
          simp [Statement.extSem, Statement.noSem, nr, nw] at c)
      · change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
          else if name = cellsName ∧ sg = cellsSignature then Footprint.Sem RefineCells.spec
          else Statement.extSem name sg) _ _ _ _ _ _
        simpa only [ite_eq_right leaf, ite_eq_right cells] using c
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
      simp [changedFun, leafDecl, type_of_fundef, type_of_function]
    · simp [changedFun, key]

-- Only a pending call changes its function declaration. Ordinary executions
-- retain the caller body and continuation, including at the leaf return.
private noncomputable def changedState : state → state
  | .Callstate f args k m => .Callstate (changedFun f) args k m
  | s => s

private theorem transfer_step (oracle : MachineState → UInt64) {s t s'}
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
    simpa [changedState, changedFun, ok.1, step2] using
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
    else if leafName = cellsName ∧ leafSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else Statement.extSem leafName leafSignature) _ _ _ _ _ _
  simpa using leaf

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

private theorem externalStar (oracle : MachineState → UInt64) {s t s'}
    (run : Steps Statement.xi oldEnv s t s') (found : Found s) :
    star (step2 (hybridCalls oracle)) newEnv (changedState s) t (changedState s') := by
  induction run with
  | refl => exact .star_refl _
  | step ok h _ ih => exact .star_step _ _ _ _ _ _ (transfer_step oracle ok h) (ih (found_step h)) rfl
  | leaf cert _ _ ih =>
    exact .star_step _ _ _ _ _ _ (external_leaf_call oracle cert _) (ih fun _ _ _ _ e => by cases e) rfl
  | recorded mem =>
    simp only [Logic.recordedFunctions, List.mem_singleton] at mem
    subst mem
    obtain ⟨id, def_⟩ := found _ _ _ _ rfl
    exact (cells_not_def def_).elim


open NautyVerified.Statement Hex.GraphIso Common.Behaviors

/-- Clight with the original caller bodies and the Kraken leaf external. -/
abbrev externalClight (oracle : MachineState → UInt64) : semantics :=
  semantics2 (hybridCalls oracle) externalSource

omit [SentinelFree] in
private theorem hybridExt_norm (oracle : MachineState → UInt64) {name sg ge args m t v m'}
    (h : external_functions_sem (hybridCalls oracle) name sg ge args m t v m') :
    external_functions_sem (hybridCalls oracle) name sg ge args m (norm t) v m' := by
  change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
    else if name = cellsName ∧ sg = cellsSignature then Footprint.Sem RefineCells.spec
    else extSem name sg) _ _ _ _ _ _ at h ⊢
  by_cases leaf : name = leafName ∧ sg = leafSignature
  · simp only [ite_eq_left leaf] at h ⊢
    cases h
    constructor <;> assumption
  · by_cases cells : name = cellsName ∧ sg = cellsSignature
    · simp only [ite_eq_right leaf, ite_eq_left cells] at h ⊢
      cases h
      constructor <;> assumption
    · simp only [ite_eq_right leaf, ite_eq_right cells] at h ⊢
      exact extSem_norm h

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

private theorem hybrid_first_match (oracle : MachineState → UInt64)
    {s s₁ s₂ : (externalClight oracle).state} {t₁ u₁ : trace} {t₂ u₂ : trace}
    (h₁ : (externalClight oracle).step (externalClight oracle).globalenv s t₁ s₁) (h₂ : (externalClight oracle).step (externalClight oracle).globalenv s u₁ s₂)
    (hr : reads (Eapp t₁ t₂) <+: reads (Eapp u₁ u₂)) (hnone : none ∉ reads (Eapp u₁ u₂))
    (hv₁ : VloadsZero t₁) (hv₂ : VloadsZero u₁) : norm t₁ = norm u₁ ∧ s₁ = s₂ := by
  let det := semantics2_determinate (hybridCalls oracle) externalSource
  have hm := (det.sd_determ s t₁ s₁ u₁ s₂ h₁ h₂).1
  rw [reads_append, reads_append] at hr
  rw [reads_append] at hnone
  have hn : norm t₁ = norm u₁ := by
    cases hm with
    | match_traces_E0 => rfl
    | match_traces_syscall id args r1 r2 _ _ _ =>
      by_cases hk : id = nameRead ∧ args = []
      · obtain ⟨rfl, rfl⟩ := hk
        simp only [reads, ite_true, List.singleton_append] at hr hnone
        have hh := (List.cons_prefix_cons.1 hr).1
        cases r2 with
        | EVlong x2 =>
          cases r1 with
          | EVlong x1 =>
            simp only [Option.some.injEq] at hh
            rw [intOfZ_signed_inj hh]
          | _ => simp at hh
        | _ => simp at hnone
      · simp [norm, normEv, hk] <;> rfl
    | match_traces_vload chunk id ofs r1 r2 _ _ _ =>
      have e1 := hv₁ chunk id ofs r1 (List.Mem.head _)
      have e2 := hv₂ chunk id ofs r2 (List.Mem.head _)
      subst e1 e2; rfl
    | match_traces_vstore => rfl
    | match_traces_annot => rfl
  exact ⟨hn, (det.sd_determ s _ s₁ _ s₂
    (hybridStep_norm h₁) (hn ▸ hybridStep_norm h₂)).2 rfl⟩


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

/-- Every input-consistent behavior of the externalized sparse Clight
    terminates with the sparse search result. -/
theorem sparsenauty_external_clight_correct (oracle : MachineState → UInt64)
    {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : SparseEncodes G ins)
    {beh : program_behavior} (runs : program_behaves (externalClight oracle) beh) (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = expectedSparse G := by
  have hn' : n + 2 < Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    simp only [Spec.SearchInf.nautyInfinity]; omega
  have hmain := Proofs.SparseHarness.sparse_main_satisfies G _ ins hins hn hmax hk
    (sparse_gensWords_emitted G)
    (Proofs.Sparsenauty.sparsenauty_ok G hn hmax
      (Proofs.Search.emWordsG (Proofs.Sparsenauty.graphOf G))
      (Proofs.Search.emLawOffG (Proofs.Search.sparseSteps _))
      (Proofs.Search.emLawFirstG (Proofs.Search.sparseSteps _)) _
      (Proofs.Sparsenauty.sparse_emWords_root G hn hn'))
  obtain ⟨m, init⟩ := init_mem_some_sparse
  obtain ⟨t, v, last, steps, rfl, reads, output, loads⟩ := hmain [] m ⟨rfl, init⟩ .Kstop trivial
  have endState : (externalClight oracle).final_state (.Returnstate (.Vint (Word.ir 0)) .Kstop last)
      (Word.ir 0) := .intro _ last
  obtain ⟨trace, eq, same⟩ := behavior_of_reference_run (L := externalClight oracle)
    (semantics2_determinate (hybridCalls oracle) externalSource) (hybrid_first_match oracle)
    (transfer_initial (initial_main_sparse init))
    (externalStar oracle steps (found_initial (initial_main_sparse init))) endState reads loads runs input
  exact ⟨trace, eq, same.trans output⟩

end NautyVerified.Hybrid.Sparse
