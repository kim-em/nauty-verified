import NautyVerified.Logic.SameContents
import CompCert4Lean.Cfrontend.Clight

/-!
# Clight evaluation on memories with the same contents

Expression evaluation, loads through l-values, assignments, variable allocation
and frees give the same results on two memories related by `Same`, and keep the
memories related. So does every Clight step (`SameState.step`) and run
(`SameState.star`), given that each external call does (`Respects`).

`Frame.star` is the companion fact for a run without local variables, builtins
or external calls: it keeps permissions and `nextblock`, and changes only
locations that were writable at its start.
-/

namespace NautyVerified.Hybrid.SameContents

open CompCert4Lean CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Memory CompCert4Lean.Common.Values
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)

set_option linter.unusedSectionVars false

variable [binary64_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

theorem Same.cast_eq {m m'} (h : Same m m') v t1 t2 : sem_cast v t1 t2 m = sem_cast v t1 t2 m' := by
  unfold sem_cast; simp only [h.weak_valid_pointer]

theorem Same.bool_eq {m m'} (h : Same m m') v t : bool_val v t m = bool_val v t m' := by
  unfold bool_val; simp only [h.weak_valid_pointer]

theorem Same.unary_eq {m m'} (h : Same m m') op v t :
    sem_unary_operation op v t m = sem_unary_operation op v t m' := by
  cases op <;> simp only [sem_unary_operation, sem_notbool, h.bool_eq]

theorem Same.binary_eq {m m'} (h : Same m m') ce op v1 t1 v2 t2 :
    sem_binary_operation ce op v1 t1 v2 t2 m = sem_binary_operation ce op v1 t1 v2 t2 m' := by
  cases op <;> simp only [sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and,
    sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, cmp_ptr, sem_binarith, h.cast_eq, h.valid_pointer]

theorem Same.load_bitfield {m m'} (h : Same m m') {ty sz sg pos width addr v}
    (l : load_bitfield ty sz sg pos width m addr v) : load_bitfield ty sz sg pos width m' addr v := by
  cases l with
  | load_bitfield_intro _ _ _ _ _ _ _ _ c hpos hw hc hsg hload =>
    exact .load_bitfield_intro _ _ _ _ _ _ _ _ c hpos hw hc hsg (by rw [← h.loadv]; exact hload)

theorem Same.deref_loc {m m'} (h : Same m m') {ty b o bf v} (d : deref_loc ty m b o bf v) :
    deref_loc ty m' b o bf v := by
  cases d with
  | deref_loc_value chunk v hmode hload => exact .deref_loc_value chunk v hmode (by rw [← h.loadv]; exact hload)
  | deref_loc_reference hmode => exact .deref_loc_reference hmode
  | deref_loc_copy hmode => exact .deref_loc_copy hmode
  | deref_loc_bitfield sz sg pos width v l => exact .deref_loc_bitfield sz sg pos width v (h.load_bitfield l)

theorem Same.eval {ge e le m m'} (h : Same m m') :
    (∀ a v, eval_expr ge e le m a v → eval_expr ge e le m' a v) ∧
    (∀ a b o bf, eval_lvalue ge e le m a b o bf → eval_lvalue ge e le m' a b o bf) := by
  refine eval_expr_lvalue_ind ge e le m (fun a v => eval_expr ge e le m' a v)
    (fun a b o bf => eval_lvalue ge e le m' a b o bf) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i ty => .const_int i ty
  · exact fun f ty => .const_float f ty
  · exact fun f ty => .const_single f ty
  · exact fun i ty => .const_long i ty
  · exact fun id ty v hf => .eval_Etempvar id ty v hf
  · exact fun a ty loc ofs _ ih => .eval_Eaddrof a ty loc ofs ih
  · exact fun op a ty v1 v _ ih hop => .unary op a ty v1 v ih (by rw [← h.unary_eq]; exact hop)
  · exact fun op a1 a2 ty v1 v2 v _ ih1 _ ih2 hop =>
      .binary op a1 a2 ty v1 v2 v ih1 ih2 (by rw [← h.binary_eq]; exact hop)
  · exact fun a ty v1 v _ ih hc => .cast a ty v1 v ih (by rw [← h.cast_eq]; exact hc)
  · exact fun ty1 ty => .sizeof_type ty1 ty
  · exact fun ty1 ty => .alignof_type ty1 ty
  · exact fun a loc ofs bf v _ ih d => .eval_Elvalue a loc ofs bf v ih (h.deref_loc d)
  · exact fun id loc ty hf => .eval_Evar_local id loc ty hf
  · exact fun id loc ty hl hg => .eval_Evar_global id loc ty hl hg
  · exact fun a ty loc ofs _ ih => .eval_Ederef a ty loc ofs ih
  · exact fun a id ty loc ofs s co att delta bf _ ih ht hc ho =>
      .eval_Efield_struct a id ty loc ofs s co att delta bf ih ht hc ho
  · exact fun a id ty loc ofs u co att delta bf _ ih ht hc ho =>
      .eval_Efield_union a id ty loc ofs u co att delta bf ih ht hc ho

theorem Same.eval_exprlist {ge e le m m'} (h : Same m m') {al tys vs}
    (l : eval_exprlist ge e le m al tys vs) : eval_exprlist ge e le m' al tys vs := by
  induction l with
  | nil => exact .nil
  | cons a rest ty types v1 v2 values ha hc _ ih =>
    exact .cons a rest ty types v1 v2 values ((h.eval).1 _ _ ha) (by rw [← h.cast_eq]; exact hc) ih

theorem Same.assign_loc {m m' m₁} (h : Same m m') {ce ty b o bf v} (a : assign_loc ce ty m b o bf v m₁) :
    ∃ m₁', assign_loc ce ty m' b o bf v m₁' ∧ Same m₁ m₁' := by
  cases a with
  | assign_loc_value v chunk _ hmode hstore =>
    obtain ⟨k, hk, hs⟩ := h.storev hstore
    exact ⟨k, .assign_loc_value v chunk k hmode hk, hs⟩
  | assign_loc_copy b' o' bytes _ hmode h1 h2 h3 hload hstore =>
    obtain ⟨k, hk, hs⟩ := h.storebytes hstore
    exact ⟨k, .assign_loc_copy b' o' bytes k hmode h1 h2 h3 (by rw [← h.loadbytes]; exact hload) hk, hs⟩
  | assign_loc_bitfield sz sg pos width v _ v' hst =>
    cases hst with
    | store_bitfield_intro _ _ _ _ _ _ _ _ c n _ hpos hw hc hsg hload hstore =>
      obtain ⟨k, hk, hs⟩ := h.storev hstore
      exact ⟨k, .assign_loc_bitfield sz sg pos width _ k _
        (.store_bitfield_intro _ _ _ _ _ _ _ _ c n k hpos hw hc hsg (by rw [← h.loadv]; exact hload) hk), hs⟩

theorem Same.alloc_variables {ge} : ∀ {e m vars e₁ m₁ m'}, Same m m' →
    alloc_variables ge e m vars e₁ m₁ → ∃ m₁', alloc_variables ge e m' vars e₁ m₁' ∧ Same m₁ m₁'
  | _, _, _, _, _, _, h, .nil _ _ => ⟨_, .nil _ _, h⟩
  | _, m, _, _, _, m', h, .cons _ _ id ty vars m1 b1 m2 e2 halloc hrest => by
    have ⟨eb, hs⟩ := h.alloc .Z0 (Cfrontend.Ctypes.sizeof ge.genv_cenv ty)
    rw [halloc] at eb hs
    obtain ⟨k, hk, hk'⟩ := Same.alloc_variables hs hrest
    exact ⟨k, .cons _ _ id ty vars _ b1 k e2 (Prod.ext rfl eb.symm) hk, hk'⟩

/-- An external function whose behaviour transfers between memories with the same contents. -/
def Respects (xi : Common.ExternalCalls.ExternalCalls) (ef : Common.AST.external_function) : Prop :=
  ∀ ge vargs m m' t vres m₁, Same m m' → Common.Events.external_call xi ef ge vargs m t vres m₁ →
    ∃ m₁', Common.Events.external_call xi ef ge vargs m' t vres m₁' ∧ Same m₁ m₁'

/-- Clight states that differ only by memories with the same contents. -/
inductive SameState : state → state → Prop where
  | state f s k e le {m m'} : Same m m' → SameState (.State f s k e le m) (.State f s k e le m')
  | call fd args k {m m'} : Same m m' → SameState (.Callstate fd args k m) (.Callstate fd args k m')
  | ret v k {m m'} : Same m m' → SameState (.Returnstate v k m) (.Returnstate v k m')

theorem Same.function_entry2 {ge f vargs m m' e le m₁} (h : Same m m')
    (en : function_entry2 ge f vargs m e le m₁) :
    ∃ m₁', function_entry2 ge f vargs m' e le m₁' ∧ Same m₁ m₁' := by
  cases en with
  | intro hvars hparams hdisjoint halloc hbind =>
    obtain ⟨k, hk, hs⟩ := h.alloc_variables halloc
    exact ⟨k, .intro hvars hparams hdisjoint hk hbind, hs⟩

/-- One Clight step transfers between states with the same contents. -/
theorem SameState.step {xi ge} (hext : ∀ ef, Respects xi ef) {s s' t s₁} (r : SameState s s')
    (st : step xi ge (function_entry2 ge) s t s₁) :
    ∃ s₁', step xi ge (function_entry2 ge) s' t s₁' ∧ SameState s₁ s₁' := by
  cases st with
  | step_assign f a1 a2 k e le m loc ofs bf v2 v m₁ hl hr hc ha =>
    cases r with | state _ _ _ _ _ h =>
    obtain ⟨k', hk, hs⟩ := h.assign_loc ha
    exact ⟨_, .step_assign f a1 a2 k e le _ loc ofs bf v2 v k' ((h.eval).2 _ _ _ _ hl)
      ((h.eval).1 _ _ hr) (by rw [← h.cast_eq]; exact hc) hk, .state _ _ _ _ _ hs⟩
  | step_set f id a k e le m v hv =>
    cases r with | state _ _ _ _ _ h =>
    exact ⟨_, .step_set f id a k e le _ v ((h.eval).1 _ _ hv), .state _ _ _ _ _ h⟩
  | step_call f result a args k e le m argTypes resultType cc vf vargs fd hcl hfn hargs hfind htype =>
    cases r with | state _ _ _ _ _ h =>
    exact ⟨_, .step_call f result a args k e le _ argTypes resultType cc vf vargs fd hcl
      ((h.eval).1 _ _ hfn) (h.eval_exprlist hargs) hfind htype, .call _ _ _ h⟩
  | step_builtin f result ef argTypes args k e le m vargs t vres m₁ hargs hcall =>
    cases r with | state _ _ _ _ _ h =>
    obtain ⟨k', hk, hs⟩ := hext ef _ _ _ _ _ _ _ h hcall
    exact ⟨_, .step_builtin f result ef argTypes args k e le _ vargs t vres k' (h.eval_exprlist hargs) hk,
      .state _ _ _ _ _ hs⟩
  | step_ifthenelse f a s1 s2 k e le m v1 b hv hb =>
    cases r with | state _ _ _ _ _ h =>
    exact ⟨_, .step_ifthenelse f a s1 s2 k e le _ v1 b ((h.eval).1 _ _ hv) (by rw [← h.bool_eq]; exact hb),
      .state _ _ _ _ _ h⟩
  | step_return_0 f k e le m m₁ hfree =>
    cases r with | state _ _ _ _ _ h =>
    obtain ⟨k', hk, hs⟩ := h.free_list hfree
    exact ⟨_, .step_return_0 f k e le _ k' hk, .ret _ _ hs⟩
  | step_return_1 f a k e le m v v' m₁ hv hc hfree =>
    cases r with | state _ _ _ _ _ h =>
    obtain ⟨k', hk, hs⟩ := h.free_list hfree
    exact ⟨_, .step_return_1 f a k e le _ v v' k' ((h.eval).1 _ _ hv) (by rw [← h.cast_eq]; exact hc) hk,
      .ret _ _ hs⟩
  | step_skip_call f k e le m m₁ hc hfree =>
    cases r with | state _ _ _ _ _ h =>
    obtain ⟨k', hk, hs⟩ := h.free_list hfree
    exact ⟨_, .step_skip_call f k e le _ k' hc hk, .ret _ _ hs⟩
  | step_switch f a cases k e le m v n hv harg =>
    cases r with | state _ _ _ _ _ h =>
    exact ⟨_, .step_switch f a cases k e le _ v n ((h.eval).1 _ _ hv) harg, .state _ _ _ _ _ h⟩
  | step_internal_function f vargs k m e le m₁ hentry =>
    cases r with | call _ _ _ h =>
    obtain ⟨k', hk, hs⟩ := h.function_entry2 hentry
    exact ⟨_, .step_internal_function f vargs k _ e le k' hk, .state _ _ _ _ _ hs⟩
  | step_external_function ef argTypes resultType cc vargs k m vres t m₁ hcall =>
    cases r with | call _ _ _ h =>
    obtain ⟨k', hk, hs⟩ := hext ef _ _ _ _ _ _ _ h hcall
    exact ⟨_, .step_external_function ef argTypes resultType cc vargs k _ vres t k' hk, .ret _ _ hs⟩
  | step_returnstate v result f e le k m =>
    cases r with | ret _ _ h =>
    exact ⟨_, .step_returnstate v result f e le k _, .state _ _ _ _ _ h⟩
  | step_seq | step_skip_seq | step_continue_seq | step_break_seq | step_loop
  | step_skip_or_continue_loop1 | step_break_loop1 | step_skip_loop2 | step_break_loop2
  | step_skip_break_switch | step_continue_switch | step_label | step_goto =>
    cases r with | state _ _ _ _ _ h => exact ⟨_, by constructor <;> assumption, .state _ _ _ _ _ h⟩

/-- A Clight run transfers between states with the same contents. -/
theorem SameState.star {xi ge} (hext : ∀ ef, Respects xi ef) {s t s₁}
    (run : Common.Smallstep.star (fun ge => Cfrontend.Clight.step xi ge (function_entry2 ge)) ge s t s₁) :
    ∀ {s'}, SameState s s' → ∃ s₁', Common.Smallstep.star (fun ge => Cfrontend.Clight.step xi ge (function_entry2 ge)) ge s' t s₁' ∧
      SameState s₁ s₁' := by
  induction run with
  | star_refl s => intro s' r; exact ⟨s', .star_refl _, r⟩
  | star_step s1 t1 s2 t2 s3 t st _ ht ih =>
    intro s' r
    obtain ⟨s2', st', r2⟩ := r.step hext st
    obtain ⟨s3', run', r3⟩ := ih r2
    exact ⟨s3', .star_step _ _ _ _ _ _ st' run' ht, r3⟩

/-! ## Runs that only write writable locations -/

/-- `m₁` has the permissions and `nextblock` of `m`, and the contents of `m` wherever `m`
is not writable. -/
structure Frame (m m₁ : mem) : Prop where
  access : m₁.mem_access = m.mem_access
  next : m₁.nextblock = m.nextblock
  contents : ∀ b o, ¬ Mem.perm m b o .Cur .Writable →
    Lib.Maps.ZMap.get o (Lib.Maps.PMap.get b m₁.mem_contents) = Lib.Maps.ZMap.get o (Lib.Maps.PMap.get b m.mem_contents)

theorem Frame.refl (m : mem) : Frame m m := ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem Frame.perm {m m₁} (h : Frame m m₁) {b o k p} : Mem.perm m₁ b o k p ↔ Mem.perm m b o k p := by
  unfold Mem.perm; rw [h.access]

theorem Frame.trans {m m₁ m₂} (h : Frame m m₁) (h' : Frame m₁ m₂) : Frame m m₂ :=
  ⟨h'.access.trans h.access, h'.next.trans h.next, fun b o w =>
    (h'.contents b o (fun w' => w (h.perm.mp w'))).trans (h.contents b o w)⟩

theorem Frame.storebytes {m m₁ b o bytes} (e : Mem.storebytes m b o bytes = some m₁) : Frame m m₁ := by
  refine ⟨Mem.storebytes_access _ _ _ _ _ e, Mem.nextblock_storebytes _ _ _ _ _ e, fun b' o' w => ?_⟩
  rw [Mem.storebytes_mem_contents _ _ _ _ _ e]
  by_cases eb : b' = b
  · subst eb
    rw [Lib.Maps.PMap.gss]
    exact Mem.setN_other _ _ _ _ fun r hr eq => w (eq ▸ Mem.storebytes_range_perm _ _ _ _ _ e r hr)
  · rw [Lib.Maps.PMap.gso _ _ eb]

theorem Frame.store {m m₁ chunk b o v} (e : Mem.store chunk m b o v = some m₁) : Frame m m₁ :=
  Frame.storebytes (Mem.store_storebytes _ _ _ _ _ _ e)

theorem Frame.storev {m m₁ chunk a v} (e : Mem.storev chunk m a v = some m₁) : Frame m m₁ := by
  cases a <;> simp only [Mem.storev] at e <;> first | cases e | exact Frame.store e

theorem Frame.assign_loc {m m₁ ce ty b o bf v} (a : assign_loc ce ty m b o bf v m₁) : Frame m m₁ := by
  cases a with
  | assign_loc_value _ _ _ _ hstore => exact Frame.storev hstore
  | assign_loc_copy _ _ _ _ _ _ _ _ _ hstore => exact Frame.storebytes hstore
  | assign_loc_bitfield _ _ _ _ _ _ _ hst =>
    cases hst with
    | store_bitfield_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstore => exact Frame.storev hstore

/-- A state whose next step neither allocates, frees nor calls an external function:
local variables are absent, so entry and return leave memory alone. -/
def Quiet : state → Prop
  | .State _ s _ e _ _ => e = empty_env ∧ ∀ r ef tys args, s ≠ .Sbuiltin r ef tys args
  | .Callstate (.Internal f) _ _ _ => f.fn_vars = []
  | .Callstate (.External ..) _ _ _ => False
  | .Returnstate .. => True

/-- The memory of a state. -/
def memOf : state → mem
  | .State _ _ _ _ _ m => m
  | .Callstate _ _ _ m => m
  | .Returnstate _ _ m => m

theorem Frame.step {xi ge s t s₁} (q : Quiet s) (st : Cfrontend.Clight.step xi ge (function_entry2 ge) s t s₁) :
    Frame (memOf s) (memOf s₁) := by
  cases st with
  | step_assign _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha => exact Frame.assign_loc ha
  | step_builtin => exact absurd rfl (q.2 _ _ _ _)
  | step_return_0 _ _ _ _ _ _ hfree | step_return_1 _ _ _ _ _ _ _ _ _ _ _ hfree
  | step_skip_call _ _ _ _ _ _ _ hfree =>
    rw [q.1] at hfree
    change Mem.free_list _ [] = _ at hfree
    simp only [Mem.free_list, Option.some.injEq] at hfree
    subst hfree; exact Frame.refl _
  | step_internal_function f _ _ _ _ _ _ hentry =>
    cases hentry with
    | intro _ _ _ halloc _ =>
      change f.fn_vars = [] at q
      rw [q] at halloc
      cases halloc
      exact Frame.refl _
  | step_external_function => exact q.elim
  | _ => exact Frame.refl _

/-- A run of quiet states only writes locations that were writable at its start. -/
theorem Frame.star {xi ge s t s₁}
    (run : Common.Smallstep.star (fun ge s t s₁ => Cfrontend.Clight.step xi ge (function_entry2 ge) s t s₁ ∧
      Quiet s) ge s t s₁) : Frame (memOf s) (memOf s₁) := by
  induction run with
  | star_refl => exact Frame.refl _
  | star_step _ _ _ _ _ _ st _ _ ih => exact (Frame.step st.2 st.1).trans ih

end NautyVerified.Hybrid.SameContents
