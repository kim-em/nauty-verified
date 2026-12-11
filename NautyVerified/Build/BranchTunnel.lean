import CompCert4Lean.Backend.Tunneling

/-!
Kernel-checked replay of the production branch-tunneling pass.
The replay stores each node's current representative directly, so evaluating a
branch target does not require traversing CompCert's well-founded union-find.
-/

namespace NautyVerified.Build.BranchTunnel

open CompCert4Lean Backend Common.AST Foundation.Numbers.Rocq.Coq
open Lib.Maps Lib.Coqlib Tunneling

local instance : DecidableEq positive := fun a b =>
  match peq a b with
  | .left h => .isTrue h
  | .right h => .isFalse h

-- Nodes without an entry represent themselves.
private abbrev Reps := PTree.t positive

private def representative (m : Reps) (a : positive) : positive :=
  (PTree.get a m).getD a

private def redirect (m : Reps) (a b : positive) : Reps :=
  let a' := representative m a
  let b' := representative m b
  if a' = b' then m
  else
    let m' := PTree.map1 (fun r => if r = a' then b' else r) m
    match PTree.get a' m with
    | none => PTree.set a' b' m'
    | some _ => m'

private theorem representative_redirect (m : Reps) (a b x : positive) :
    representative (redirect m a b) x =
      if representative m x = representative m a then representative m b
      else representative m x := by
  by_cases hab : representative m a = representative m b
  · rw [redirect, ite_eq_left hab]
    by_cases hx : representative m x = representative m a
    · rw [ite_eq_left hx, hx, hab]
    · rw [ite_eq_right hx]
  · simp only [redirect, ite_eq_right hab]
    unfold representative
    have getMap := PTree.gmap1
      (fun r : positive => if r = (PTree.get a m).getD a then (PTree.get b m).getD b else r) x m
    cases ha : PTree.get ((PTree.get a m).getD a) m with
    | none =>
        dsimp only
        rw [PTree.getSet_equation, getMap]
        by_cases hx : x = (PTree.get a m).getD a
        · simp [hx, ha]
        · simp only [dite_eq_right hx]
          cases PTree.get x m <;> simp [hx]
    | some y =>
        dsimp only
        rw [getMap]
        cases h : PTree.get x m with
        | none =>
            have hx : x ≠ (PTree.get a m).getD a := by
              intro heq
              rw [heq, ha] at h
              contradiction
            simp [hx]
        | some r => simp

private def Represents (m : Reps) (u : U.t) : Prop :=
  ∀ a, representative m a = U.repr u a

private theorem represents_empty : Represents .Empty U.empty := by
  intro a
  exact (U.repr_empty_proof a).symm

private theorem represents_redirect {m : Reps} {u : U.t} (h : Represents m u)
    (a b : positive) : Represents (redirect m a b) (U.union u a b) := by
  intro x
  rw [representative_redirect, h x, h a, h b]
  by_cases hx : U.repr u x = U.repr u a
  · rw [ite_eq_left hx]
    exact (U.repr_union_2_proof u a b x hx).symm
  · rw [ite_eq_right hx]
    exact (U.repr_union_1_proof u a b x hx).symm

private theorem fold_related {A B C : Type} {R : B → C → Prop}
    {f : B → positive → A → B} {g : C → positive → A → C}
    (step : ∀ {b c}, R b c → ∀ pc v, R (f b pc v) (g c pc v))
    (code : PTree.t A) {b : B} {c : C} (h : R b c) :
    R (PTree.fold f code b) (PTree.fold g code c) := by
  rw [PTree.fold_spec_proof f b code, PTree.fold_spec_proof g c code]
  induction PTree.elements code generalizing b c with
  | nil => exact h
  | cons entry tail ih => exact ih (step h entry.1 entry.2)

private def recordBranch (m : Reps) (pc : positive) : LTL.bblock → Reps
  | .Lbranch s :: _ => redirect m pc s
  | _ => m

private def recordBranches (f : LTL.function) : Reps :=
  PTree.fold recordBranch f.fn_code .Empty

private theorem recordBranches_correct (f : LTL.function) :
    Represents (recordBranches f) (record_branches f) := by
  apply fold_related (R := Represents) _ f.fn_code represents_empty
  intro m u h pc block
  cases block with
  | nil => exact h
  | cons i tail =>
      cases i <;> first | exact h | exact represents_redirect h _ _

private abbrev CondState := (LTL.code × Reps) × Bool

private def recordCond (st : CondState) (pc : positive) : LTL.bblock → CondState
  | .Lcond _ _ s₁ s₂ :: _ =>
      if representative st.1.2 s₁ = representative st.1.2 s₂ then
        ((PTree.remove pc st.1.1, redirect st.1.2 pc s₁), true)
      else st
  | _ => st

private def CondRelated (st : CondState) (orig : (LTL.code × U.t) × Bool) : Prop :=
  st.1.1 = orig.1.1 ∧ Represents st.1.2 orig.1.2 ∧ st.2 = orig.2

private theorem recordCond_correct {st orig} (h : CondRelated st orig)
    (pc : positive) (block : LTL.bblock) :
    CondRelated (recordCond st pc block) (record_cond orig pc block) := by
  rcases st with ⟨⟨code, m⟩, flag⟩
  rcases orig with ⟨⟨origCode, u⟩, origFlag⟩
  rcases h with ⟨rfl, h, rfl⟩
  cases block with
  | nil => exact ⟨rfl, h, rfl⟩
  | cons i tail =>
      cases i <;> try exact ⟨rfl, h, rfl⟩
      rename_i cond args s₁ s₂
      change Represents m u at h
      change positive at s₁ s₂
      simp only [recordCond, record_cond]
      rw [h s₁, h s₂]
      cases peq (U.repr u s₁) (U.repr u s₂) with
      | left heq =>
          rw [ite_eq_left heq]
          exact ⟨rfl, represents_redirect h pc s₁, rfl⟩
      | right hne =>
          rw [ite_eq_right hne]
          exact ⟨rfl, h, rfl⟩

private def recordCondsStep (c : LTL.code) (m : Reps) : CondState :=
  PTree.fold recordCond c ((c, m), false)

private theorem recordCondsStep_correct (c : LTL.code) {m u} (h : Represents m u) :
    CondRelated (recordCondsStep c m) (record_conds_1 (c, u)) :=
  fold_related recordCond_correct c ⟨rfl, h, rfl⟩

private theorem record_conds_step (cu : LTL.code × U.t) :
    record_conds cu =
      if (record_conds_1 cu).2 then record_conds (record_conds_1 cu).1 else cu.2 := by
  refine (record_conds_rec
    (P := fun cu out => PLift (out =
      if (record_conds_1 cu).2 then record_conds (record_conds_1 cu).1 else cu.2))
    ?_ ?_ cu).down
  · intro cu cu' changed hresult hflag _
    exact ⟨by simp [hresult, hflag]⟩
  · intro cu cu' changed hresult hflag
    exact ⟨by simp [hresult, hflag]⟩

private def recordConds : Nat → LTL.code → Reps → Option Reps
  | 0, _, _ => none
  | n + 1, c, m =>
      let ((c', m'), changed) := recordCondsStep c m
      if changed then recordConds n c' m' else some m

private theorem recordConds_correct (fuel : Nat) (c : LTL.code) {m u out}
    (h : Represents m u) (checked : recordConds fuel c m = some out) :
    Represents out (record_conds (c, u)) := by
  induction fuel generalizing c m u with
  | zero => contradiction
  | succ fuel ih =>
      have related := recordCondsStep_correct c h
      generalize hf : recordCondsStep c m = fast at related
      generalize ho : record_conds_1 (c, u) = orig at related
      rcases fast with ⟨⟨nextCode, nextReps⟩, changed⟩
      rcases orig with ⟨⟨oldCode, oldU⟩, oldChanged⟩
      obtain ⟨sameCode, related, sameFlag⟩ := related
      change nextCode = oldCode at sameCode
      change changed = oldChanged at sameFlag
      subst oldCode
      subst oldChanged
      rw [record_conds_step, ho]
      cases changed with
      | false =>
          simp [recordConds, hf] at checked
          subst out
          exact h
      | true =>
          simp only [recordConds, hf, ite_true] at checked
          exact ih nextCode related checked

private def tunnelInstruction (m : Reps) : LTL.instruction → LTL.instruction
  | .Lbranch s => .Lbranch (representative m s)
  | .Lcond cond args s₁ s₂ =>
      let s₁' := representative m s₁
      let s₂' := representative m s₂
      if s₁' = s₂' then .Lbranch s₁' else .Lcond cond args s₁' s₂'
  | .Ljumptable arg targets => .Ljumptable arg (targets.map (representative m))
  | i => i

private theorem tunnelInstruction_correct {m u} (h : Represents m u) :
    tunnelInstruction m = tunnel_instr u := by
  funext i
  cases i <;> try rfl
  · exact congrArg LTL.Lbranch (h _)
  · rename_i cond args s₁ s₂
    change positive at s₁ s₂
    simp only [tunnelInstruction, tunnel_instr]
    rw [h s₁, h s₂]
    cases peq (U.repr u s₁) (U.repr u s₂) with
    | left heq => simp [heq]
    | right hne => simp [hne]
  · rename_i arg targets
    change LTL.Ljumptable arg (targets.map (representative m)) =
      LTL.Ljumptable arg (targets.map (U.repr u))
    rw [show representative m = U.repr u from funext h]

private def tunnelWith (f : LTL.function) (m : Reps) : LTL.function :=
  { f with
    fn_code := PTree.map1 (List.map (tunnelInstruction m)) f.fn_code
    fn_entrypoint := representative m f.fn_entrypoint }

private theorem tunnelWith_correct {f : LTL.function} {m}
    (h : Represents m (record_gotos f)) :
    tunnelWith f m = tunnel_function f := by
  unfold tunnelWith tunnel_function tunnel_block
  rw [tunnelInstruction_correct h, h f.fn_entrypoint]
  rfl

-- Each changing sweep removes at least one block. Allow one more sweep to detect stability.
private def tunnelFuel (f : LTL.function) : Nat :=
  (PTree.elements f.fn_code).length + 1

private def tunnelFunction (f : LTL.function) : Option LTL.function :=
  (recordConds (tunnelFuel f) f.fn_code (recordBranches f)).map (tunnelWith f)

private theorem tunnelFunction_correct {f out : LTL.function}
    (checked : tunnelFunction f = some out) : tunnel_function f = out := by
  unfold tunnelFunction at checked
  cases h : recordConds (tunnelFuel f) f.fn_code (recordBranches f) with
  | none => simp [h] at checked
  | some m =>
      simp [h] at checked
      have represents := recordConds_correct _ _ (recordBranches_correct f) h
      exact (tunnelWith_correct represents).symm.trans checked

private abbrev Global := ident × globdef LTL.fundef Unit

private def tunnelGlobal : Global → Option Global
  | (id, .Gfun (.Internal f)) => (tunnelFunction f).map fun g => (id, .Gfun (.Internal g))
  | entry => some entry

private theorem tunnelGlobal_correct {src dst : Global}
    (checked : tunnelGlobal src = some dst) :
    transform_program_globdef tunnel_fundef src = dst := by
  rcases src with ⟨id, src⟩
  cases src with
  | Gvar v => simpa [tunnelGlobal, transform_program_globdef] using checked
  | Gfun d =>
      cases d with
      | External ef =>
          simpa [tunnelGlobal, transform_program_globdef, tunnel_fundef, transf_fundef] using checked
      | Internal f =>
          cases h : tunnelFunction f with
          | none => simp [tunnelGlobal, h] at checked
          | some out =>
              simp [tunnelGlobal, h] at checked
              rw [← checked]
              simp [transform_program_globdef, tunnel_fundef, transf_fundef, tunnelFunction_correct h]

/-- Replay branch tunneling over the globals with a kernel-reducible representative map. -/
def globals := List.mapM tunnelGlobal

private theorem tunnelGlobals_correct {src dst : List Global}
    (checked : globals src = some dst) :
    src.map (transform_program_globdef tunnel_fundef) = dst := by
  induction src generalizing dst with
  | nil =>
      simp [globals] at checked
      exact checked.symm
  | cons hd tl ih =>
      unfold globals at checked
      rw [List.mapM_cons] at checked
      change (do
        let gd ← tunnelGlobal hd
        let td ← globals tl
        pure (gd :: td)) = some dst at checked
      cases hh : tunnelGlobal hd with
      | none => simp [hh] at checked
      | some gd =>
          cases ht : globals tl with
          | none => simp [hh, ht] at checked
          | some td =>
              simp [hh, ht, bind, pure] at checked
              rw [← checked, List.map_cons, tunnelGlobal_correct hh, ih ht]

/-- A checked replay computes exactly the globals of the production pass. -/
theorem program_of_globals (src dst : LTL.program)
    (checked : globals src.prog_defs = some dst.prog_defs)
    (publicEq : src.prog_public = dst.prog_public) (mainEq : src.prog_main = dst.prog_main) :
    tunnel_program src = dst := by
  unfold tunnel_program transform_program
  rw [tunnelGlobals_correct checked, publicEq, mainEq]
  cases dst
  rfl

end NautyVerified.Build.BranchTunnel
