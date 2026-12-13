import NautyVerified.Source.Dense
import NautyVerified.Statement.Dense
import NautyVerified.Statement.Compiler
import NautyVerified.Proofs.IO.Block
import CompCert4Lean.Cfrontend.ClightDeterm
import NautyVerified.Word.Machine

/-!
# From one execution to every behaviour of the binary

The specifications of `main` describe, for each input text and each way
`read(2)` can deliver it in chunks, one execution of the pinned Clight
program: the reference execution, whose trace passes the strict input check
`inRunS` (every `nv_sysread` returns the next chunk's length, and every byte
load is of a byte the trace has already determined) and makes only calls the
shim accepts (`SysOK`). This file turns that into a statement about every
behaviour of the compiled binary.

- `norm` keeps the result of every `nv_sysread` event (the input) and sets the
  result of every other syscall to `EVint 0`. Under `xi`, `step_norm`: a step
  with trace `t` is also a step with trace `norm t` (only external calls
  produce syscall events, and `nv_syswrite` accepts any result); so two steps
  from the same state whose traces agree after `norm` reach the same state
  (`step_det`).
- `match_norm`: two steps from the same state, one whose trace passes
  `inStep` from `σ` and one whose trace passes `inStepS` from `σ` (and calls
  `nv_sysread` as the shim accepts), have the same normalised trace: a
  `nv_sysread` returns the next chunk's length, a byte load of a known byte
  returns that byte and any other volatile load returns 0. `inStep` sees an
  event only through `normEv` (`inStep_normEv`), so both checks then reach the
  same state.
- `follow`: an execution whose trace passes `inRun` from the state the
  reference execution's passes `inRunS` from stays on the reference execution,
  so every behaviour consistent with the input terminates as the reference
  execution does (`behaves_unique`), and makes the shim calls it makes.
- `binary_of_backward`: for any Clight program, through a backward
  simulation of a binary by it, every behaviour of the binary consistent with
  the input is that one; `binary_of_execution` is the dense program's case,
  through Phase 3's `dense_backward`. `reference_behaves` is the converse
  (non-vacuity): through the forward simulation, the reference execution is
  itself a behaviour of the binary, consistent with the input.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.Common.Smallstep CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Values
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers
open NautyVerified.Proofs.IO (inStepS inRunS SysOK)
open Hex.GraphIso

/-- Keep the result of `nv_sysread` (the input); forget the result of every other syscall. -/
def normEv : event → event
  | .Event_syscall name args res =>
      if name = nameSysread then .Event_syscall name args res
      else .Event_syscall name args (.EVint Lib.Integers.Int.zero)
  | e => e

def norm (t : trace) : trace := t.map normEv

theorem norm_nil : norm E0 = E0 := rfl

theorem nameSyswrite_ne : nameSyswrite ≠ nameSysread := by decide +kernel

/-- `xi`'s external functions accept the normalised trace. -/
theorem extSem_norm {name : RString} {sg : Common.AST.signature}
    {ge : Common.Globalenvs.Senv.t} {vargs : List val} {m : Common.Memory.mem} {t : trace}
    {v : val} {m' : Common.Memory.mem} (h : extSem name sg ge vargs m t v m') :
    extSem name sg ge vargs m (norm t) v m' := by
  unfold extSem at h ⊢
  by_cases h1 : name = nameSysread ∧ sg = sigSysread
  · rw [ite_eq_left h1] at h ⊢
    cases h with
    | intro _ b ofs id cap ev v hp hr =>
      have : norm [.Event_syscall nameSysread [.EVptr_global id ofs, .EVlong cap] ev] =
          [.Event_syscall nameSysread [.EVptr_global id ofs, .EVlong cap] ev] := by
        simp [norm, normEv] <;> rfl
      rw [this]; exact .intro _ _ _ _ _ _ _ _ hp hr
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : name = nameSyswrite ∧ sg = sigSyswrite
    · rw [ite_eq_left h2] at h ⊢
      cases h with
      | intro _ b ofs id len r hp =>
        have : norm [.Event_syscall nameSyswrite [.EVptr_global id ofs, .EVlong len] (.EVint r)] =
            [.Event_syscall nameSyswrite [.EVptr_global id ofs, .EVlong len]
              (.EVint Lib.Integers.Int.zero)] := by
          simp [norm, normEv, nameSyswrite_ne] <;> rfl
        rw [this]; exact .intro _ _ _ _ _ _ _ hp
    · rw [ite_eq_right h2] at h ⊢
      exact h.elim

/-- A step's external call accepts the normalised trace. -/
theorem external_call_norm {ef : Common.AST.external_function} {ge : Common.Globalenvs.Senv.t}
    {vargs : List val} {m : Common.Memory.mem} {t : trace} {v : val} {m' : Common.Memory.mem}
    (h : external_call xi ef ge vargs m t v m') : external_call xi ef ge vargs m (norm t) v m' := by
  have builtin : ∀ name sg, builtin_or_external_sem xi name sg ge vargs m t v m' →
      builtin_or_external_sem xi name sg ge vargs m (norm t) v m' := by
    intro name sg h
    unfold builtin_or_external_sem at h ⊢
    cases hl : Common.Builtins.lookup_builtin_function name sg with
    | some bf =>
      simp only [hl] at h ⊢
      cases h; exact .known_builtin_sem_intro _ _ _ (by assumption)
    | none =>
      simp only [hl] at h ⊢
      exact extSem_norm h
  cases ef with
  | EF_external name sg => exact extSem_norm h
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
theorem step_norm {ge : genv} {s s' : state} {t : trace} (h : step2 xi ge s t s') :
    step2 xi ge s (norm t) s' := by
  have h0 := h
  cases h with
  | step_builtin f result ef argTypes args k e le m vargs t vres m' hargs hcall =>
    exact .step_builtin f result ef argTypes args k e le m vargs _ vres m' hargs
      (external_call_norm hcall)
  | step_external_function ef argTypes resultType cc vargs k m vres t m' hcall =>
    exact .step_external_function ef argTypes resultType cc vargs k m vres _ m'
      (external_call_norm hcall)
  | _ => exact h0

/-! ## Traces -/

theorem norm_append (t₁ t₂ : trace) : norm (Eapp t₁ t₂) = Eapp (norm t₁) (norm t₂) := List.map_append

theorem eapp_assoc (a b c : trace) : Eapp (Eapp a b) c = Eapp a (Eapp b c) := List.append_assoc a b c

theorem length_norm (t : trace) : (norm t).length = t.length := List.length_map _

theorem length_eapp (a b : trace) : (Eapp a b).length = a.length + b.length :=
  List.length_append

theorem outStep_normEv (s : OutState) (e : event) : outStep s (normEv e) = outStep s e := by
  cases e with
  | Event_syscall name args res =>
    by_cases h : name = nameSysread
    · simp [normEv, h]
    · simp only [normEv, h, ite_false]
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
        simp [outStep]
  | _ => rfl

theorem foldl_outStep_norm : ∀ (s : OutState) (t : List event),
    (List.map normEv t).foldl outStep s = t.foldl outStep s
  | _, [] => rfl
  | s, e :: t => by
    simp only [List.map_cons, List.foldl_cons, outStep_normEv]; exact foldl_outStep_norm _ t

theorem writes_normT (t : trace) : writes (norm t) = writes t := by
  unfold writes norm
  exact congrArg OutState.out (foldl_outStep_norm _ t)

/-! ## The input checks -/

theorem inRun_nil (σ : InState) : inRun σ E0 = some σ := rfl

theorem inRun_cons (σ : InState) (e : event) (t : List event) :
    inRun σ (e :: t) = (inStep σ e).bind fun σ' => inRun σ' t := rfl

theorem inRunS_cons (σ : InState) (e : event) (t : List event) :
    inRunS σ (e :: t) = (inStepS σ e).bind fun σ' => inRunS σ' t := rfl

theorem inRun_single (σ : InState) (e : event) : inRun σ [e] = inStep σ e := by
  rw [inRun_cons]; cases inStep σ e <;> rfl

theorem inRunS_single (σ : InState) (e : event) : inRunS σ [e] = inStepS σ e := by
  rw [inRunS_cons]; cases inStepS σ e <;> rfl

theorem inRun_append (σ : InState) (a b : trace) :
    inRun σ (Eapp a b) = (inRun σ a).bind fun σ' => inRun σ' b := by
  unfold inRun Eapp; exact List.foldlM_append ..

theorem inRunS_append (σ : InState) (a b : trace) :
    inRunS σ (Eapp a b) = (inRunS σ a).bind fun σ' => inRunS σ' b := by
  unfold inRunS Eapp; exact List.foldlM_append ..

theorem isSome_bind {α β : Type} {o : Option α} {f : α → Option β} (h : (o.bind f).isSome) :
    ∃ a, o = some a ∧ (f a).isSome := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- `inStep` sees an event only through `normEv`. -/
theorem inStep_normEv (σ : InState) (e : event) : inStep σ (normEv e) = inStep σ e := by
  cases e with
  | Event_syscall name args res =>
    by_cases h : name = nameSysread
    · simp [normEv, h]
    · simp only [normEv, h, ite_false]
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
        simp [inStep, h]
  | _ => rfl

theorem inRun_norm (σ : InState) (t : trace) : inRun σ (norm t) = inRun σ t := by
  unfold inRun norm
  show List.foldlM inStep σ (List.map normEv (t : List event)) = List.foldlM inStep σ t
  induction (t : List event) generalizing σ with
  | nil => rfl
  | cons e t ih =>
    simp only [List.map_cons, List.foldlM_cons, inStep_normEv]
    cases inStep σ e with
    | none => rfl
    | some σ' => exact ih σ'

theorem inStepS_inStep {σ σ' : InState} {e : event} (h : inStepS σ e = some σ') :
    inStep σ e = some σ' := by
  unfold inStepS at h
  split at h
  · split at h
    · exact h
    · cases h
  · exact h

/-- The strict check implies the check of `Consistent`. -/
theorem inRunS_inRun : ∀ {σ σ' : InState} {t : trace}, inRunS σ t = some σ' → inRun σ t = some σ'
  | _, _, [], h => h
  | σ, σ', e :: t, h => by
    rw [inRunS_cons] at h
    rw [inRun_cons]
    cases he : inStepS σ e with
    | none => rw [he] at h; cases h
    | some σ₁ =>
      rw [he] at h
      rw [inStepS_inStep he]
      exact inRunS_inRun h

theorem longOf_inj {x y : Lib.Integers.int64} (h : longOf x = longOf y) : x = y := by
  unfold longOf at h
  rw [NautyVerified.Word.intOfZ_Int64_signed, NautyVerified.Word.intOfZ_Int64_signed] at h
  exact NautyVerified.Word.bv64_inj.1 (BitVec.toInt_inj.1 h)

/-- Two `nv_sysread`s with the same arguments that pass `inStep` from the same
state return the same result. -/
theorem sysread_res {σ σ₁ σ₂ : InState} {id : Common.AST.ident} {ofs : ptrofs} {cap : int64}
    {r₁ r₂ : eventval}
    (h₁ : inStep σ (.Event_syscall nameSysread [.EVptr_global id ofs, .EVlong cap] r₁) = some σ₁)
    (h₂ : inStep σ (.Event_syscall nameSysread [.EVptr_global id ofs, .EVlong cap] r₂) = some σ₂) :
    r₁ = r₂ := by
  simp only [inStep, ite_true] at h₁ h₂
  cases r₁ <;> simp only [reduceCtorEq] at h₁
  cases r₂ <;> simp only [reduceCtorEq] at h₂
  rename_i x₁ x₂
  congr 1
  apply longOf_inj
  by_cases a₁ : longOf x₁ = 0 <;> by_cases a₂ : longOf x₂ = 0 <;>
    simp only [a₁, a₂, ite_true, ite_false] at h₁ h₂
  · rw [a₁, a₂]
  · split at h₂
    · rename_i c rest hr
      split at h₂
      · rename_i hc
        split at h₁
        · rename_i hh
          rcases hh with hh | hh
          · rw [hr] at hh; cases hh
          · omega
        · cases h₁
      · cases h₂
    · cases h₂
  · split at h₁
    · rename_i c rest hr
      split at h₁
      · rename_i hc
        split at h₂
        · rename_i hh
          rcases hh with hh | hh
          · rw [hr] at hh; cases hh
          · omega
        · cases h₂
      · cases h₁
    · cases h₁
  · split at h₁
    · rename_i c rest hr
      split at h₁
      · rename_i hc
        split at h₂
        · rename_i c' rest' hr'
          rw [hr] at hr'
          cases hr'
          split at h₂
          · rename_i hc'
            omega
          · cases h₂
        · cases h₂
      · cases h₁
    · cases h₁

/-- A volatile load that passes `inStep` and one that passes `inStepS`, from the
same state, of the same location, return the same value. -/
theorem vload_res {σ σ₁ σ₂ : InState} {c : Common.AST.memory_chunk} {id : Common.AST.ident}
    {ofs : ptrofs} {r₁ r₂ : eventval}
    (h₁ : inStep σ (.Event_vload c id ofs r₁) = some σ₁)
    (h₂ : inStepS σ (.Event_vload c id ofs r₂) = some σ₂) : r₁ = r₂ := by
  cases c
  case Mint8unsigned =>
    simp only [inStepS] at h₂
    cases hc : σ.cells id (offsetOf ofs) with
    | none => rw [hc] at h₂; cases h₂
    | some b =>
      rw [hc] at h₂
      simp only [inStep, hc] at h₁ h₂
      cases r₁ <;> simp only [reduceCtorEq] at h₁
      cases r₂ <;> simp only [reduceCtorEq] at h₂
      split at h₁
      · split at h₂
        · rename_i e₁ e₂; rw [e₁, e₂]
        · cases h₂
      · cases h₁
  all_goals
    simp only [inStepS, inStep] at h₁ h₂
    cases r₁ <;> simp only [reduceCtorEq] at h₁
    cases r₂ <;> simp only [reduceCtorEq] at h₂
    split at h₁
    · split at h₂
      · rename_i e₁ e₂; rw [e₁, e₂]
      · cases h₂
    · cases h₁

theorem _root_.NautyVerified.Proofs.IO.SysOK.left {ib ob : Common.AST.ident} {t₁ t₂ : trace} (h : SysOK ib ob (Eapp t₁ t₂)) :
    SysOK ib ob t₁ :=
  fun e he => h e (List.mem_append_left (as := (t₁ : List event)) t₂ he)

theorem _root_.NautyVerified.Proofs.IO.SysOK.right {ib ob : Common.AST.ident} {t₁ t₂ : trace} (h : SysOK ib ob (Eapp t₁ t₂)) :
    SysOK ib ob t₂ :=
  fun e he => h e (List.mem_append_right (bs := (t₂ : List event)) t₁ he)

/-- `SysOK` sees only the names and arguments of syscalls, which `norm` keeps. -/
theorem _root_.NautyVerified.Proofs.IO.SysOK.of_norm {ib ob : Common.AST.ident} {t : trace} (h : SysOK ib ob (norm t)) :
    SysOK ib ob t := by
  intro e he name args res hev
  subst hev
  have hm : normEv (.Event_syscall name args res) ∈ (show List event from norm t) :=
    List.mem_map_of_mem he
  by_cases hk : name = nameSysread
  · exact h _ hm name args res (by simp [normEv, hk])
  · exact h _ hm name args (.EVint Lib.Integers.Int.zero) (by simp [normEv, hk])

theorem _root_.NautyVerified.Proofs.IO.SysOK.norm {ib ob : Common.AST.ident} {t : trace} (h : SysOK ib ob t) :
    SysOK ib ob (norm t) := by
  intro e he name args res hev
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  cases e' with
  | Event_syscall name' args' res' =>
    simp only [normEv] at hev
    split at hev <;> (cases hev; exact h _ he' _ _ _ rfl)
  | _ => cases hev

/-- Two step traces that match (as `determinate` gives them), the first passing
`inStep` from `σ` and the second passing `inStepS` from `σ` and calling
`nv_sysread` as the shim accepts, are equal after `norm`. -/
theorem match_norm {ge : Common.Globalenvs.Senv.t} {ib ob : Common.AST.ident} {t₁ u₁ : trace}
    {σ σ₁ σ₂ : InState} (hm : match_traces ge t₁ u₁) (h₁ : inRun σ t₁ = some σ₁)
    (h₂ : inRunS σ u₁ = some σ₂) (hok : SysOK ib ob u₁) : norm t₁ = norm u₁ := by
  cases hm with
  | match_traces_E0 => rfl
  | match_traces_syscall id args r1 r2 _ _ _ =>
    by_cases hk : id = nameSysread
    · subst hk
      have ha := (hok _ (List.Mem.head _) _ _ _ rfl).1 rfl
      subst ha
      rw [inRun_single] at h₁
      rw [inRunS_single] at h₂
      rw [sysread_res h₁ (inStepS_inStep h₂)]
    · simp [norm, normEv, hk] <;> rfl
  | match_traces_vload c id ofs r1 r2 _ _ _ =>
    rw [inRun_single] at h₁
    rw [inRunS_single] at h₂
    rw [vload_res h₁ h₂]
  | match_traces_vstore => rfl
  | match_traces_annot => rfl

/-! ## Any Clight program under `xi`

From here to `binary_of_backward` the program `P` is arbitrary: only its
semantics under `xi` matters. -/

/-- A Clight program's semantics under `xi`. -/
abbrev LP (P : Cfrontend.Clight.program) : semantics := semantics2 xi P

abbrev LPStar (P : Cfrontend.Clight.program) := star (LP P).step (LP P).globalenv

theorem L_determinate (P : Cfrontend.Clight.program) : determinate (LP P) := semantics2_determinate xi P

/-- A semantics whose steps also take the normalised trace. -/
def NormSteps (L : semantics) : Prop :=
  ∀ {s s' : L.state} {t : trace}, L.step L.globalenv s t s' → L.step L.globalenv s (norm t) s'

theorem normSteps (P : Cfrontend.Clight.program) : NormSteps (LP P) := fun h => step_norm h

/-- The reference executions: for each input text `s` of `ins` and each way
`cs` that `read(2)` can deliver it, an execution from an initial state to a
final state with result `r₀` whose trace passes the strict input check from
`⟨Cells.none, cs⟩`, makes only shim calls the shim accepts, and writes `out`. -/
def RefRuns (L : semantics) (ib ob : Common.AST.ident) (ins : List Int) (r₀ : Lib.Integers.int)
    (out : List Nat) : Prop :=
  ∀ s cs, InputText ins s → Chunks s cs → ∃ s₀ sF t₀, L.initial_state s₀ ∧
    star L.step L.globalenv s₀ t₀ sF ∧ L.final_state sF r₀ ∧
    (inRunS ⟨Cells.none, cs⟩ t₀).isSome ∧ SysOK ib ob t₀ ∧ writes t₀ = out

section
variable {L : semantics} (det : determinate L) (hnorm : NormSteps L) {ib ob : Common.AST.ident}
include det hnorm

/-- An execution whose trace passes `inRun` from `σ`, from a state from which a
reference execution's trace passes `inRunS` from `σ` and calls the shim as it
accepts, stays on the reference execution. -/
theorem follow_steps {s s' : L.state} {t : trace} (h : star L.step L.globalenv s t s') :
    ∀ {t₀ : trace} {sF : L.state} {r : Lib.Integers.int} {σ : InState},
      star L.step L.globalenv s t₀ sF → L.final_state sF r →
      (inRun σ t).isSome → (inRunS σ t₀).isSome → SysOK ib ob t₀ →
      ∃ t₀a t₀b, t₀ = Eapp t₀a t₀b ∧ norm t = norm t₀a ∧ star L.step L.globalenv s' t₀b sF := by
  induction h with
  | star_refl s => intro t₀ sF r σ href _ _ _ _; exact ⟨E0, t₀, rfl, rfl, href⟩
  | star_step s1 t1 s2 t2 s3 t hstep hstar htrace ih =>
    intro t₀ sF r σ href hfin hr hr₀ hok
    cases href with
    | star_refl =>
      exact absurd hstep (det.sd_final_nostep _ r hfin t1 s2)
    | star_step _ u1 r2 u2 _ _ hstep' hstar' htrace' =>
      subst htrace htrace'
      rw [inRun_append] at hr
      rw [inRunS_append] at hr₀
      obtain ⟨σ₁, hσ₁, hr⟩ := isSome_bind hr
      obtain ⟨σ₂, hσ₂, hr₀⟩ := isSome_bind hr₀
      have hm := (det.sd_determ _ _ _ _ _ hstep hstep').1
      have hn : norm t1 = norm u1 := match_norm hm hσ₁ hσ₂ hok.left
      have e2 : s2 = r2 := (det.sd_determ _ _ _ _ _ (hnorm hstep) (hn ▸ hnorm hstep')).2 rfl
      subst e2
      have e3 : σ₁ = σ₂ := by
        have := inRunS_inRun hσ₂
        rw [← inRun_norm, ← hn, inRun_norm, hσ₁] at this
        exact Option.some.inj this
      subst e3
      obtain ⟨u2a, u2b, rfl, hn2, hst⟩ := ih hstar' hfin hr hr₀ hok.right
      refine ⟨Eapp u1 u2a, u2b, (eapp_assoc _ _ _).symm, ?_, hst⟩
      rw [norm_append, norm_append, hn, hn2]

end

theorem follow {P : Cfrontend.Clight.program} {ib ob : Common.AST.ident} {s s' : (LP P).state}
    {t : trace} (h : LPStar P s t s') :
    ∀ {t₀ : trace} {sF : (LP P).state} {r : Lib.Integers.int} {σ : InState},
      LPStar P s t₀ sF → (LP P).final_state sF r →
      (inRun σ t).isSome → (inRunS σ t₀).isSome → SysOK ib ob t₀ →
      ∃ t₀a t₀b, t₀ = Eapp t₀a t₀b ∧ norm t = norm t₀a ∧ LPStar P s' t₀b sF :=
  follow_steps (L_determinate P) (normSteps P) h

/-- A state on the way to a final state does not diverge silently. -/
theorem no_silent_steps {L : semantics} (det : determinate L) {s sF : L.state} {t : trace} {r : Lib.Integers.int} (h : star L.step L.globalenv s t sF)
    (hfin : L.final_state sF r) (hs : forever_silent L.step L.globalenv s) : False := by
  induction h with
  | star_refl s =>
    refine forever_silent_casesOn (motive := fun x => x = s → False) ?_ hs rfl
    intro x s2 hstep _ hx
    subst hx
    exact det.sd_final_nostep _ r hfin _ _ hstep
  | star_step s1 u1 r2 u2 s3 _ hstep hstar _ ih =>
    refine forever_silent_casesOn (motive := fun x => x = s1 → False) ?_ hs rfl
    intro x s2 hstep2 hrest hx
    subst hx
    have hm := (det.sd_determ _ _ _ _ _ hstep2 hstep).1
    have hu : u1 = E0 := by cases hm; rfl
    subst hu
    have := (det.sd_determ _ _ _ _ _ hstep2 hstep).2 rfl
    subst this
    exact ih hfin hrest

theorem range_map_eappinf (T : traceinf) :
    ∀ (t : trace) (k : Nat), (List.range (t.length + k)).map (Eappinf t T) =
      Eapp t ((List.range k).map T)
  | [], k => by simp [Eappinf, Eapp]
  | e :: t, k => by
    rw [show (e :: t : trace).length + k = (t.length + k) + 1 by simp; omega, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    show _ :: _ = e :: Eapp t _
    congr 1
    rw [← range_map_eappinf T t k]
    rfl

/-- A reactive execution has finite prefixes of every length, reading the
behaviour's first events. -/
theorem reactive_prefix {L : semantics}  : ∀ (k : Nat) {s : L.state} {T : traceinf},
    forever_reactive L.step L.globalenv s T →
    ∃ t s', star L.step L.globalenv s t s' ∧ k ≤ t.length ∧ (List.range t.length).map T = t
  | 0, s, T, _ => ⟨E0, s, star.star_refl _, Nat.le_refl _, rfl⟩
  | k + 1, s, T, h => by
    refine forever_reactive_casesOn (motive := fun s T =>
      ∃ t s', star L.step L.globalenv s t s' ∧ k + 1 ≤ t.length ∧ (List.range t.length).map T = t) ?_ h
    intro s1 s2 t1 T' hst hne hrest
    obtain ⟨t2, s3, hst2, hk, hpre⟩ := reactive_prefix (L := L) k hrest
    refine ⟨Eapp t1 t2, s3, star_trans' hst hst2, ?_, ?_⟩
    · have : t1.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
      rw [length_eapp]; omega
    · rw [length_eapp, range_map_eappinf, hpre]
where
  star_trans' {a b c : L.state} {t u : trace} (h₁ : star L.step L.globalenv a t b) (h₂ : star L.step L.globalenv b u c) :
      star L.step L.globalenv a (Eapp t u) c := by
    induction h₁ with
    | star_refl => exact h₂
    | star_step s1 t1 s2 t2 s3 t hstep _ htr ih =>
      exact star.star_step s1 t1 s2 (Eapp t2 u) c _ hstep (ih h₂) (by rw [htr, eapp_assoc])

theorem Consistent.input {ins : List Int} {beh : program_behavior} (h : Consistent ins beh) :
    ∃ s cs, InputText ins s ∧ Chunks s cs := by
  cases beh with
  | Terminates t r => obtain ⟨s, cs, hs, hc, -⟩ := h; exact ⟨s, cs, hs, hc⟩
  | Diverges t => obtain ⟨s, cs, hs, hc, -⟩ := h; exact ⟨s, cs, hs, hc⟩
  | Goes_wrong t => obtain ⟨s, cs, hs, hc, -⟩ := h; exact ⟨s, cs, hs, hc⟩
  | Reacts T => obtain ⟨s, cs, hs, hc, -⟩ := h; exact ⟨s, cs, hs, hc⟩

/-- For a determinate semantics whose steps take normalised traces, every
input-consistent behaviour terminates with the return code and writes of the
reference executions, and makes only shim calls the shim accepts. -/
theorem behavior_of_reference_run {L : semantics} (det : determinate L) (hnorm : NormSteps L)
    {ib ob : Common.AST.ident} {r₀ : Lib.Integers.int} {ins : List Int} {out : List Nat}
    (hrun : RefRuns L ib ob ins r₀ out)
    {beh : program_behavior} (hbeh : program_behaves L beh) (hcons : Consistent ins beh) :
    ∃ t, beh = .Terminates t r₀ ∧ writes t = out ∧ SysOK ib ob t := by
  cases hbeh with
  | program_goes_initially_wrong hno =>
    obtain ⟨s, cs, hs, hc⟩ := hcons.input
    obtain ⟨s₀, -, -, hinit, -⟩ := hrun s cs hs hc
    exact absurd hinit (hno s₀)
  | program_runs s₁ _ hinit' hbehaves =>
    cases hbehaves with
    | state_terminates t s' r hst hfinal =>
      obtain ⟨s, cs, hs, hc, hr⟩ := hcons
      obtain ⟨s₀, sF, t₀, hinit, hstar, hfin, hr₀, hok, hw⟩ := hrun s cs hs hc
      obtain rfl : s₁ = s₀ := det.sd_initial_determ _ _ hinit' hinit
      obtain ⟨a, b, ht0, hn, hrest⟩ := follow_steps det hnorm hst hstar hfin hr hr₀ hok
      cases hrest with
      | star_refl =>
        have hr' : r = r₀ := det.sd_final_determ _ _ _ hfinal hfin
        subst hr'
        have : t₀ = a := by rw [ht0]; exact List.append_nil a
        subst this
        refine ⟨t, rfl, ?_, ?_⟩
        · rw [← hw, ← writes_normT t, hn, writes_normT]
        · exact SysOK.of_norm (hn ▸ hok.norm)
      | star_step _ _ _ _ _ _ hstep _ _ =>
        exact absurd hstep (det.sd_final_nostep _ r hfinal _ _)
    | state_diverges t s' hst hforever =>
      obtain ⟨s, cs, hs, hc, hr⟩ := hcons
      obtain ⟨s₀, sF, t₀, hinit, hstar, hfin, hr₀, hok, -⟩ := hrun s cs hs hc
      obtain rfl : s₁ = s₀ := det.sd_initial_determ _ _ hinit' hinit
      obtain ⟨a, b, _, _, hrest⟩ := follow_steps det hnorm hst hstar hfin hr hr₀ hok
      exact (no_silent_steps det hrest hfin hforever).elim
    | state_reacts T hforever =>
      obtain ⟨s, cs, hs, hc, hall⟩ := hcons
      obtain ⟨s₀, sF, t₀, hinit, hstar, hfin, hr₀, hok, -⟩ := hrun s cs hs hc
      obtain rfl : s₁ = s₀ := det.sd_initial_determ _ _ hinit' hinit
      obtain ⟨t, s', hst, hk, hpre⟩ := reactive_prefix (L := L) (t₀.length + 1) hforever
      have hr := hall t.length
      rw [hpre] at hr
      obtain ⟨a, b, ht0, hn, _⟩ := follow_steps det hnorm hst hstar hfin hr hr₀ hok
      have h1 : t.length = a.length := by
        rw [← length_norm t, hn, length_norm]
      have h2 : t₀.length = a.length + b.length := by rw [ht0]; exact length_eapp a b
      omega
    | state_goes_wrong t s' hst hnostep hnofinal =>
      obtain ⟨s, cs, hs, hc, hr⟩ := hcons
      obtain ⟨s₀, sF, t₀, hinit, hstar, hfin, hr₀, hok, -⟩ := hrun s cs hs hc
      obtain rfl : s₁ = s₀ := det.sd_initial_determ _ _ hinit' hinit
      obtain ⟨a, b, _, _, hrest⟩ := follow_steps det hnorm hst hstar hfin hr hr₀ hok
      cases hrest with
      | star_refl => exact (hnofinal r₀ hfin).elim
      | star_step _ _ _ _ _ _ hstep _ _ => exact (hnostep _ _ hstep).elim

section
variable {P : Cfrontend.Clight.program}

theorem behaves_unique {ib ob : Common.AST.ident} {r₀ : Lib.Integers.int} {ins : List Int}
    {out : List Nat} (hrun : RefRuns (LP P) ib ob ins r₀ out)
    {beh : program_behavior} (hbeh : program_behaves (LP P) beh) (hcons : Consistent ins beh) :
    ∃ t, beh = .Terminates t r₀ ∧ writes t = out ∧ SysOK ib ob t :=
  behavior_of_reference_run (L_determinate P) (normSteps P) hrun hbeh hcons

theorem inRun_prefix {σ : InState} {t u : trace} (h : (inRun σ (Eapp t u)).isSome) :
    (inRun σ t).isSome := by
  rw [inRun_append] at h
  obtain ⟨_, h1, -⟩ := isSome_bind h
  rw [h1]; rfl

/-- A behaviour consistent with the input that starts with `t` makes `Goes_wrong t`
consistent too. -/
theorem consistent_prefix {ins : List Int} {t : trace} {beh : program_behavior}
    (h : Consistent ins (behavior_app t beh)) : Consistent ins (.Goes_wrong t) := by
  cases beh with
  | Terminates t1 r =>
    obtain ⟨s, cs, hs, hc, hr⟩ := h; exact ⟨s, cs, hs, hc, inRun_prefix hr⟩
  | Diverges t1 =>
    obtain ⟨s, cs, hs, hc, hr⟩ := h; exact ⟨s, cs, hs, hc, inRun_prefix hr⟩
  | Goes_wrong t1 =>
    obtain ⟨s, cs, hs, hc, hr⟩ := h; exact ⟨s, cs, hs, hc, inRun_prefix hr⟩
  | Reacts T =>
    obtain ⟨s, cs, hs, hc, hall⟩ := h
    have hk := hall t.length
    have e : (List.range t.length).map (Eappinf t T) = t := by
      have := range_map_eappinf T t 0
      simp only [Nat.add_zero, List.range_zero, List.map_nil] at this
      exact this.trans (List.append_nil (as := (t : List event)))
    rw [e] at hk
    exact ⟨s, cs, hs, hc, hk⟩

/-- For each input text and chunking, one execution of a Clight program that
reads it and writes `out` determines every behaviour, consistent with the
input, of a binary whose behaviours it backward-simulates; each makes only shim
calls the shim accepts. -/
theorem binary_of_backward {tp : X86.Asm.program} {ib ob : Common.AST.ident} {ins : List Int}
    {out : List Nat}
    (hsim : backward_simulation (LP P) (X86.Asm.semantics Build.config xi tp))
    (hex : RefRuns (LP P) ib ob ins (Lib.Integers.Int.repr .Z0) out) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = out ∧ SysOK ib ob t := by
  intro beh hbeh hcons
  obtain ⟨beh₁, hbeh₁, himp⟩ := backward_simulation_behavior_improves _ _ hsim beh hbeh
  rcases himp with rfl | ⟨t, rfl, beh', rfl⟩
  · exact behaves_unique hex hbeh₁ hcons
  · obtain ⟨_, h, _⟩ := behaves_unique hex hbeh₁ (consistent_prefix hcons)
    cases h

/-- Non-vacuity: through a forward simulation, each reference execution is a
behaviour of the binary, and it is consistent with the input (for the very
chunking it was run on). -/
theorem reference_behaves {tp : X86.Asm.program} {ib ob : Common.AST.ident} {ins : List Int}
    {out : List Nat}
    (hsim : forward_simulation (LP P) (X86.Asm.semantics Build.config xi tp))
    (hex : RefRuns (LP P) ib ob ins (Lib.Integers.Int.repr .Z0) out) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config xi tp) (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧ Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      SysOK ib ob t ∧ writes t = out := by
  intro s cs hs hc
  obtain ⟨s₀, sF, t₀, hinit, hstar, hfin, hr₀, hok, hw⟩ := hex s cs hs hc
  have hbeh : program_behaves (LP P) (.Terminates t₀ (Lib.Integers.Int.repr .Z0)) :=
    .program_runs s₀ _ hinit (.state_terminates t₀ sF _ hstar hfin)
  obtain ⟨beh₂, hbeh₂, himp⟩ := forward_simulation_behavior_improves _ _ hsim _ hbeh
  rcases himp with rfl | ⟨t, h, _⟩
  · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hr₀
    have hr : (inRun ⟨Cells.none, cs⟩ t₀).isSome := by rw [inRunS_inRun hσ]; rfl
    exact ⟨t₀, hbeh₂, hr, ⟨s, cs, hs, hc, hr⟩, hok, hw⟩
  · cases h

end

/-! ## The dense program -/

/-- The pinned Clight of the linked dense program, under `xi`. -/
abbrev L : semantics := LP Source.dense.locals

abbrev LStar := LPStar Source.dense.locals

/-- The binary forward-simulates the pinned Clight (Phase 3's forward half). -/
theorem dense_forward (tp : X86.Asm.program) (hc : Compiled tp) :
    forward_simulation L (X86.Asm.semantics Build.config xi tp) := by
  have hcomp : Driver.Compiler.transf_c_program Build.config (Prototype.selectionFor Build.config)
      Build.inlining (Allocator.regalloc Build.config .empty) Prototype.enumeration
      (Source.freshContext Source.dense.fresh) Source.dense.program = .OK tp := by
    have hc : Build.compile Source.dense.fresh Source.dense.program = .ok tp := hc
    unfold Build.compile at hc
    split at hc
    · cases hc; assumption
    · cases hc
  have hlocals := Source.dense.locals_eq Build.config.options Build.config.x86_64ABI
    Build.config.relocation
  have heq := Driver.Compiler.transf_c_program_eq_clight2 Build.config
    (Prototype.selectionFor Build.config) Build.inlining (Allocator.regalloc Build.config .empty)
    Prototype.enumeration (Source.freshContext Source.dense.fresh) Source.dense.program _ _
    Source.dense.clight_eq hlocals
  exact Driver.Compiler.transf_clight2_program_forward Build.config _ _ _ _ xi _ tp
    (heq.symm.trans hcomp)

/-- For each input text and chunking, one execution of the pinned Clight
program that reads it and writes `expected G` determines every behaviour of the
binary consistent with the input. -/
theorem binary_of_execution {n k : Nat} (G : Colored n k) {ib ob : Common.AST.ident}
    {ins : List Int} {tp : X86.Asm.program} (hc : Compiled tp)
    (hex : RefRuns L ib ob ins (Lib.Integers.Int.repr .Z0) (render (expected G))) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) ∧
        SysOK ib ob t :=
  binary_of_backward (dense_backward tp hc xi) hex

end NautyVerified.Statement
