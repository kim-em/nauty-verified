import SameClight
import NautyVerified.Statement.Harness
import NautyVerified.Logic.Footprint
import NautyVerified.Logic.Recorded

/-!
# External calls that respect memories with the same contents

`respects_of`: if every `EF_external` of a provider gives the same trace and
result, and memories with the same contents, from two memories with the same
contents, then so does every external function (CompCert's builtins,
volatile accesses, `malloc`, `free`, `memcpy`, annotations). `xi_respects`
instantiates it for the stock I/O models. With `SameState.step`, a Clight run
then transfers between such memories.

`recorded_cells`: the only recorded function is `refine_cells`, whose
certificate is `RefineCells.Cert`.
-/

namespace NautyVerified.Hybrid

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open NautyVerified.Hybrid.SameContents

theorem extSem_same {name sg ge args m m' t v m₁} (h : Same m m')
    (e : Statement.extSem name sg ge args m t v m₁) :
    ∃ m₁', Statement.extSem name sg ge args m' t v m₁' ∧ Same m₁ m₁' := by
  unfold Statement.extSem at e ⊢
  by_cases h1 : name = Statement.nameRead ∧ sg = Statement.sigRead
  · rw [if_pos h1] at e ⊢
    change Statement.ReadStep _ _ _ _ _ _ at e
    cases e
    exact ⟨m', .intro _ _ _ _ ‹_›, h⟩
  · rw [if_neg h1] at e ⊢
    by_cases h2 : name = Statement.nameWrite ∧ sg = Statement.sigWrite
    · rw [if_pos h2] at e ⊢
      change Statement.WriteStep _ _ _ _ _ _ at e
      cases e
      exact ⟨m', .intro _ _ _ _, h⟩
    · rw [if_neg h2] at e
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

/-- The recorded function and its certificate. -/
theorem recorded_cells {R : Logic.RecordedFunction} (mem : R ∈ Logic.recordedFunctions) :
    R.fn = Source.dense.fn.refine_cells ∧
      ∀ ge args m v m', R.cert ge args m v m' →
        RefineCells.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' := by
  simp only [Logic.recordedFunctions, List.mem_singleton] at mem
  subst mem
  exact ⟨rfl, fun _ _ _ _ _ h => h⟩

end NautyVerified.Hybrid
