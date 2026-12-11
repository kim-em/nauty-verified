import PcScalarMemory

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Memory Common.Globalenvs Lib.Integers Foundation.Numbers.Rocq.Coq
open Common.Events Common.Smallstep

local instance : DecidableEq X86.Asm.label := inferInstanceAs (DecidableEq positive)

inductive SourceOp where
  | loadF (d : X86.Asm.freg) (a : X86.Asm.addrmode)
  | storeF (a : X86.Asm.addrmode) (r : X86.Asm.freg)
  | loadI (d : X86.Asm.ireg) (a : X86.Asm.addrmode)
  | constF (d : X86.Asm.freg) (v : Lib.Floats.float)
  | conv (d : X86.Asm.freg) (r : X86.Asm.ireg)
  | mul (d s : X86.Asm.freg) | div (d s : X86.Asm.freg)
  | cmp (a b : X86.Asm.freg)
  | jb (label : X86.Asm.label)
  deriving DecidableEq

def SourceOp.asm : SourceOp → X86.Asm.instruction
  | .loadF r a => .Pmovsd_fm r a | .storeF a r => .Pmovsd_mf a r
  | .loadI r a => .Pmovq_rm r a | .constF r v => .Pmovsd_fi r v
  | .conv d r => .Pcvtsi2sd_fr d r | .mul d s => .Pmuld_ff d s | .div d s => .Pdivd_ff d s
  | .cmp a b => .Pcomisd_ff a b | .jb l => .Pjcc .Cond_b l

private def project : X86.Asm.instruction → Option SourceOp
  | .Pmovsd_fm r a => some (.loadF r a) | .Pmovsd_mf a r => some (.storeF a r)
  | .Pmovq_rm r a => some (.loadI r a) | .Pmovsd_fi r v => some (.constF r v)
  | .Pcvtsi2sd_fr d r => some (.conv d r) | .Pmuld_ff d s => some (.mul d s)
  | .Pdivd_ff d s => some (.div d s) | .Pcomisd_ff a b => some (.cmp a b)
  | .Pjcc .Cond_b l => some (.jb l) | _ => none

private theorem project_ok {i op} (h : project i = some op) : i = SourceOp.asm op := by
  unfold project at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> cases h <;> rfl

def deref (r : X86.Asm.ireg) : X86.Asm.addrmode := .Addrmode (some r) none (.inl .Z0)
def statsIdent := posOfNatDirect 247
def statsOperand : X86.Asm.addrmode := .Addrmode none none (.inr (statsIdent, Ptrofs.zero))
def thresholdF : Lib.Floats.float := ⟨4756540486875873280#64⟩

def firstOps : List (Nat × SourceOp) := [
  (387,.loadF .XMM1 (deref .R10)), (388,.conv .XMM4 .R14), (389,.mul .XMM1 .XMM4),
  (390,.loadI .R8 statsOperand), (391,.storeF (deref .R8) .XMM1), (392,.constF .XMM6 thresholdF),
  (393,.cmp .XMM1 .XMM6), (394,.jb (posOfNatDirect 28))]

def scaleOps : List (Nat × SourceOp) := [
  (395,.loadI .R11 statsOperand), (396,.loadI .R8 statsOperand), (397,.loadF .XMM0 (deref .R8)),
  (398,.constF .XMM5 thresholdF), (399,.div .XMM0 .XMM5), (400,.storeF (deref .R11) .XMM0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem declared : (firstOps ++ scaleOps).all (fun (n,op) => decide ((lookup n).bind project = some op)) = true :=
  by decide +kernel

theorem in_body {n op} (mem : (n,op) ∈ firstOps ++ scaleOps) : lookup n = some (SourceOp.asm op) := by
  have h := List.all_eq_true.mp declared _ mem
  change decide ((lookup n).bind project = some op) = true at h
  have h' := of_decide_eq_true h
  cases e : lookup n with
  | none => simp [e] at h'
  | some i =>
    simp [e] at h'
    exact congrArg some (project_ok h')

/-- Short deterministic executions of the real CompCert interpreter, checking
    the abstract PC of every fetched instruction against the proved code list. -/
noncomputable def asmRun : List (Nat × SourceOp) → X86.Asm.regset → mem → Option (X86.Asm.regset × mem)
  | [], rs, m => some (rs,m)
  | (i,op)::rest, rs, m => by
    classical
    exact if rs .PC = .Vptr caller (siteOffset i) then
      match X86.Asm.exec_instr targetEnv body op.asm rs m with
      | .Stuck => none | .Next rs' m' => asmRun rest rs' m'
    else none

set_option maxRecDepth 100000 in
theorem asmRun_sound (xi : Common.ExternalCalls.ExternalCalls) (code : List (Nat × SourceOp))
    (covered : ∀ x ∈ code, x ∈ firstOps ++ scaleOps) (rs rs' : X86.Asm.regset) (m m' : mem)
    (ok : asmRun code rs m = some (rs',m')) :
    star (X86.Asm.step Build.config xi) targetEnv (.State rs m) E0 (.State rs' m') := by
  induction code generalizing rs m with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact .star_refl _
  | cons head tail ih =>
    obtain ⟨i,op⟩ := head
    unfold asmRun at ok
    split at ok <;> try contradiction
    rename_i pc
    cases e : X86.Asm.exec_instr targetEnv body op.asm rs m with
    | Stuck => simp [e] at ok
    | Next r' μ =>
      simp only [e] at ok
      refine .star_step _ E0 _ E0 _ E0 ?_ (ih (fun x hx => covered x (List.mem_cons_of_mem _ hx)) r' μ ok) rfl
      exact .exec_step_internal _ _ _ _ _ _ _ _ pc found (in_body (covered _ List.mem_cons_self)) e

end NautyVerified.Hybrid.PcScalar.Dispatch
