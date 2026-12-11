import PcScalarBlock

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Globalenvs Foundation.Numbers.Rocq.Coq Common.Events

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def caller := (Genv.find_symbol targetEnv (posOfNatDirect 352)).getD (posOfNatDirect 1)
private def callerFunction : Option X86.Asm.function := do
  let .Internal f ← Genv.find_funct_ptr targetEnv caller | none
  return f
set_option maxRecDepth 100000 in
private def body := callerFunction.get (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem symbol : Genv.find_symbol targetEnv (posOfNatDirect 352) = some caller := by decide +kernel

private theorem found : Genv.find_funct_ptr targetEnv caller = some (.Internal body) := by
  have h : callerFunction = some body := (Option.some_get _).symm
  unfold callerFunction at h
  cases v : Genv.find_funct_ptr targetEnv caller with
  | none => simp [v] at h
  | some fd =>
    cases fd with
    | External =>
      rw [v] at h
      change none = some body at h
      contradiction
    | Internal f =>
      rw [v] at h
      change some f = some body at h
      exact congrArg (Option.map Common.AST.fundef.Internal) h

def offset (scale : Bool) : Nat := if scale then 399 else 389
def location (scale : Bool) : Int64 := if scale then 0x40219c else 0x402163
def destination (scale : Bool) : X86.Asm.freg := if scale then .XMM0 else .XMM1
def source (scale : Bool) : X86.Asm.freg := if scale then .XMM5 else .XMM4
def physDst (scale : Bool) : RegMm := if scale then .mm0 else .mm1
def physSrc (scale : Bool) : RegMm := if scale then .mm5 else .mm4
def operation (scale : Bool) : Binary := if scale then .div else .mul
private def targetOp (x : Bool) : X86.Asm.instruction :=
  if x then .Pdivd_ff (destination x) (source x) else .Pmuld_ff (destination x) (source x)

set_option maxRecDepth 100000 in
private theorem fetched (x : Bool) : X86.Asm.find_instr
    (Lib.Integers.Ptrofs.unsigned (siteOffset (offset x))) body.fn_code = some (targetOp x) := by
  let fetch (i : Nat) := X86.Asm.find_instr (Lib.Integers.Ptrofs.unsigned (siteOffset i)) body.fn_code
  cases x
  · change fetch 389 = some (.Pmuld_ff .XMM1 .XMM4)
    have h : (match fetch 389 with | some (.Pmuld_ff .XMM1 .XMM4) => true | _ => false) = true := by decide +kernel
    split at h <;> simp_all
  · change fetch 399 = some (.Pdivd_ff .XMM0 .XMM5)
    have h : (match fetch 399 with | some (.Pdivd_ff .XMM0 .XMM5) => true | _ => false) = true := by decide +kernel
    split at h <;> simp_all

private def row (x : Bool) : Row := if x then ⟨0x40219c, [0xf2,0x0f,0x5e,0xc5]⟩ else
  ⟨0x402163, [0xf2,0x0f,0x59,0xcc]⟩

private theorem selected (x : Bool) :
    linkedRows.find? (fun r => r.pc == location x) = some (row x) := by cases x <;> rfl

/-- At each linked binary arithmetic PC, both machines take a step and agree
    on every bit of the destination binary64. CompCert memory is unchanged. -/
theorem linked_arithmetic (scale : Bool) (control : UInt32) (mode : supportedControl control = true)
    (base : Executable) (xi : Common.ExternalCalls.ExternalCalls)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) (s : MachineData)
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect 352) (siteOffset (offset scale)))
    (a : rs (.FR (destination scale)) = .Vfloat ⟨lane s.zmms (physDst scale)⟩)
    (b : rs (.FR (source scale)) = .Vfloat ⟨lane s.zmms (physSrc scale)⟩)
    (ha : nanBits (lane s.zmms (physDst scale)) = false)
    (hb : nanBits (lane s.zmms (physSrc scale)) = false)
    (hr : nanBits (packed (operation scale) (lane s.zmms (physDst scale)) (lane s.zmms (physSrc scale))) = false) :
    step linkedRows control base ⟨s, location scale⟩ (fun t =>
      t.pc = location scale + 4 ∧ ∃ rs',
      X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State rs' m) ∧
      rs' (.FR (destination scale)) = .Vfloat ⟨lane t.data.zmms (physDst scale)⟩) := by
  let value := packed (operation scale) (lane s.zmms (physDst scale)) (lane s.zmms (physSrc scale))
  let after := X86.Asm.nextinstr (X86.Asm.Pregmap.set (.FR (destination scale)) (.Vfloat ⟨value⟩) rs)
  have eq := binary64_agrees (operation scale) _ _ ha hb hr
  have expected : (if scale then Val.divf (rs (.FR (destination scale))) (rs (.FR (source scale)))
      else Val.mulf (rs (.FR (destination scale))) (rs (.FR (source scale)))) = .Vfloat ⟨value⟩ := by
    rw [a,b]
    cases scale <;> exact congrArg val.Vfloat (Lib.Floats.float.ext eq)
  have hp : rs .PC = .Vptr caller (siteOffset (offset scale)) := by
    simpa only [Genv.symbol_address, symbol] using pc
  have target : X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State after m) := by
    refine .exec_step_internal caller (siteOffset (offset scale)) body (targetOp scale)
      rs m after m hp found (fetched scale) ?_
    cases scale <;> simp only [targetOp, ite_true, Bool.false_eq_true, ite_false, X86.Asm.exec_instr,
      X86.Asm.Pregmap.get, after] at expected ⊢ <;> rw [expected]
  have native := scalar_registers s (operation scale) (physDst scale) (physSrc scale) ha hb hr
  unfold step
  rw [selected]
  refine ⟨⟨scalarUpdate s (operation scale) (physDst scale) (physSrc scale), location scale + 4⟩,
    ?_, rfl, after, target, ?_⟩
  · cases scale
    · exact (row false).run_mul s control _ _ mode rfl ha hb hr
    · exact (row true).run_div s control _ _ mode rfl ha hb hr
  · simp only [after, X86.Asm.nextinstr, X86.Asm.Pregmap.set, reduceCtorEq, ite_false]
    apply congrArg val.Vfloat
    apply Lib.Floats.float.ext
    exact eq.symm.trans native.1.symm

private def lookup (i : Nat) :=
  X86.Asm.find_instr (Lib.Integers.Ptrofs.unsigned (siteOffset i)) body.fn_code

private theorem cmpFetch : lookup 393 = some (.Pcomisd_ff .XMM1 .XMM6) := by
  have h : (match lookup 393 with | some (.Pcomisd_ff .XMM1 .XMM6) => true | _ => false) = true := by
    decide +kernel
  split at h <;> simp_all

private theorem jbFetch : lookup 394 = some (.Pjcc .Cond_b (posOfNatDirect 28)) := by
  have h : (match lookup 394 with
      | some (.Pjcc .Cond_b (.xO (.xO (.xI (.xI .xH))))) => true
      | _ => false) = true := by decide +kernel
  split at h <;> simp_all
  congr 1
  apply posToNat_injective
  decide +kernel


private theorem jbLabel : X86.Asm.label_pos (posOfNatDirect 28) .Z0 body.fn_code =
    some (zOfInt 407) := by decide +kernel

/-- The linked compare and conditional jump take two real CompCert steps and
    two native steps. The taken branch lands at abstract offset 407 and the
    other branch lands at offset 395. -/
theorem linked_compare_jump (c : UInt32) (mode : supportedControl c = true)
    (base : Executable) (xi : Common.ExternalCalls.ExternalCalls)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) (s : MachineData)
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect 352) (siteOffset 393))
    (a : rs (.FR .XMM1) = .Vfloat ⟨lane s.zmms .mm1⟩)
    (b : rs (.FR .XMM6) = .Vfloat ⟨lane s.zmms .mm6⟩) :
    let taken := (flags (lane s.zmms .mm1) (lane s.zmms .mm6)).cf
    step linkedRows c base ⟨s, 0x40217b⟩ (fun mid =>
      ∃ rs1, X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State rs1 m) ∧
      step linkedRows c base mid (fun last => ∃ rs2,
        X86.Asm.step Build.config xi targetEnv (.State rs1 m) E0 (.State rs2 m) ∧
        rs2 .PC = Genv.symbol_address targetEnv (posOfNatDirect 352) (siteOffset (if taken then 407 else 395)) ∧
        last.pc = (if taken then exitSmall else 0x402181))) := by
  let x := lane s.zmms .mm1
  let y := lane s.zmms .mm6
  let comparison := flags x y
  let rs1 := X86.Asm.nextinstr (X86.Asm.compare_floats (.Vfloat ⟨x⟩) (.Vfloat ⟨y⟩) rs)
  let after := {s with status := comparison}
  let cmpRow : Row := ⟨0x40217b,[0x66,0x0f,0x2f,0xce]⟩
  let jbRow : Row := ⟨0x40217f,[0x72,0x3e]⟩
  have hp : rs .PC = .Vptr caller (siteOffset 393) := by simpa only [Genv.symbol_address, symbol] using pc
  have hp1 : rs1 .PC = .Vptr caller (siteOffset 394) := by
    change Val.offset_ptr (rs .PC) Lib.Integers.Ptrofs.one = _
    rw [hp]
    rfl
  have cmp : X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State rs1 m) := by
    refine .exec_step_internal _ _ _ _ _ _ _ _ hp found cmpFetch ?_
    simp only [X86.Asm.exec_instr, X86.Asm.Pregmap.get, a, b]
    rfl
  have hcmp : linkedRows.find? (fun r => r.pc == (0x40217b : Int64)) = some cmpRow := by rfl
  have hjb : linkedRows.find? (fun r => r.pc == (0x40217f : Int64)) = some jbRow := by rfl
  dsimp only
  unfold step
  rw [hcmp]
  refine ⟨⟨after, 0x40217f⟩, ?_, rs1, cmp, ?_⟩
  · simp [Row.run, mode, guard, cmpRow, decode, execute, after, comparison, x, y]
  · dsimp only
    rw [hjb]
    let taken := comparison.cf
    let rs2 := if taken then X86.Asm.Pregmap.set .PC (.Vptr caller (siteOffset 407)) rs1 else X86.Asm.nextinstr rs1
    refine ⟨⟨after, if taken then exitSmall else 0x402181⟩, ?_, rs2, ?_, ?_, rfl⟩
    · simp [Row.run, mode, guard, jbRow, decode, execute, after, taken, exitSmall]
    · refine .exec_step_internal _ _ _ _ _ _ _ _ hp1 found jbFetch ?_
      have cf : X86.Asm.eval_testcond .Cond_b rs1 = some taken := compare_below x y rs
      simp only [X86.Asm.exec_instr, cf]
      cases ht : taken
      · simp [rs2, ht]
      · simp [rs2, ht, X86.Asm.goto_label, jbLabel, X86.Asm.Pregmap.get, hp1, siteOffset]
    · change rs2 .PC = Genv.symbol_address targetEnv (posOfNatDirect 352)
          (siteOffset (if taken then 407 else 395))
      cases ht : taken
      · simp only [rs2, ht, Bool.false_eq_true, ite_false, Genv.symbol_address, symbol]
        change Val.offset_ptr (rs1 .PC) Lib.Integers.Ptrofs.one = _
        rw [hp1]
        rfl
      · simp [rs2, ht, Genv.symbol_address, symbol, X86.Asm.Pregmap.set]

private theorem convertFetch : lookup 388 = some (.Pcvtsi2sd_fr .XMM4 .R14) := by
  have h : (match lookup 388 with | some (.Pcvtsi2sd_fr .XMM4 .R14) => true | _ => false) = true := by
    decide +kernel
  split at h <;> simp_all

theorem linked_conversion (c : UInt32) (mode : supportedControl c = true)
    (base : Executable) (xi : Common.ExternalCalls.ExternalCalls)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) (s : MachineData) (v : Lib.Integers.int)
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect 352) (siteOffset 388))
    (reg : rs (.IR .R14) = .Vint v)
    (bits : (s.regs.get64 .r14).setWidth 32 = Word.bv32 v) :
    step linkedRows c base ⟨s, 0x40215e⟩ (fun t => t.pc = 0x402163 ∧ ∃ rs',
      X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State rs' m) ∧
      rs' (.FR .XMM4) = .Vfloat ⟨lane t.data.zmms .mm4⟩) := by
  let f := Lib.Floats.Float.of_int v
  let after := X86.Asm.nextinstr (X86.Asm.Pregmap.set (.FR .XMM4) (.Vfloat f) rs)
  let old := s.zmms.get512 .mm4
  let t := {s with zmms := s.zmms.set512 .mm4 (old.replaceLow f.bits)}
  let r : Row := ⟨0x40215e,[0xf2,0x41,0x0f,0x2a,0xe6]⟩
  have fetch : linkedRows.find? (fun r => r.pc == (0x40215e : Int64)) = some r := by rfl
  have hp : rs .PC = .Vptr caller (siteOffset 388) := by simpa only [Genv.symbol_address, symbol] using pc
  have value : Lib.Integers.Int.repr (zOfInt ((s.regs.get64 .r14).setWidth 32).toInt) = v := by
    apply Word.bv32_inj.mp
    simpa only [Word.bv32_repr, intOfZ_zOfInt, BitVec.ofInt_toInt] using bits
  unfold step
  rw [fetch]
  refine ⟨⟨t,0x402163⟩, ?_, rfl, after, ?_, ?_⟩
  · simp [Row.run, r, mode, guard, decode, execute, t, old, f]
    simpa using congrArg (fun i => s.zmms.set512 .mm4
      (old.replaceLow (Lib.Floats.Float.of_int i).bits)) value
  · refine .exec_step_internal _ _ _ _ _ _ _ _ hp found convertFetch ?_
    simp only [X86.Asm.exec_instr, X86.Asm.Pregmap.get, reg, Val.floatofint, Val.maketotal]
    rfl
  · change val.Vfloat f = .Vfloat ⟨(old.replaceLow f.bits).setWidth 64⟩
    apply congrArg val.Vfloat
    apply Lib.Floats.float.ext
    have low (w : BitVec 512) (n : BitVec 64) : n = (w.replaceLow n).setWidth 64 := by
      simp only [BitVec.replaceLow, BitVec.drop, BitVec.setWidth_eq]
      bv_decide
    exact low old f.bits

end NautyVerified.Hybrid.PcScalar.Dispatch
