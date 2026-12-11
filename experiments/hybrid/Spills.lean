import WordSlots

namespace NautyVerified.Hybrid

open CompCert4Lean Common.Values Common.Memory Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

def stackLoad (dst : X86.Asm.ireg) (disp : _root_.Int64) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low (physicalRegister dst) .W64))
    (.mem ⟨some (.reg .rsp), none, .int64 disp⟩)))

def stackOperand (disp : _root_.Int64) : X86.Asm.addrmode :=
  .Addrmode (some .RSP) none (.inl (zOfInt disp.toInt))

private theorem stack_offset (rs : X86.Asm.regset) (ge : X86.Asm.genv) {b o}
    (sp : rs (.IR .RSP) = .Vptr b o) (disp : _root_.Int64) :
    X86.Asm.eval_addrmode ge (stackOperand disp) rs =
      .Vptr b (Ptrofs.add o (Ptrofs.of_int64 (Int64.repr (zOfInt disp.toInt)))) := by
  change Val.addl (rs (.IR .RSP)) (.Vlong (Lib.Integers.Int64.add Int64.zero (Int64.repr _))) = _
  rw [sp, Int64.add_zero_l_proof]
  rfl

/-- Loading a saved pointer or 64-bit register from the caller frame consumes
    its representation in flat memory. No independent native load is assumed. -/
theorem stack_load_step {p : Program} [Kraken.WellFormedLayout p] {k : Nat} (dst : X86.Asm.ireg)
    (disp : _root_.Int64) (decoded : p[k]? = some (stackLoad dst disp))
    (xi : Common.ExternalCalls.ExternalCalls) (ge : X86.Asm.genv) (f : X86.Asm.function)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) {fb fo} (s : MachineData)
    (pc : rs .PC = .Vptr fb fo) (fn : Common.Globalenvs.Genv.find_funct_ptr ge fb = some (.Internal f))
    (ins : X86.Asm.find_instr (Ptrofs.unsigned fo) f.fn_code = some (.Pmovq_rm dst (stackOperand disp)))
    (place : block → BitVec 64) (reg : IntegerRegisters place rs s.regs)
    {b o value} (sp : rs (.IR .RSP) = .Vptr b o)
    (image : WordSlots m b (place b) place s.dmem)
    (read : Common.Memory.Mem.loadv .Mint64 m (X86.Asm.eval_addrmode ge (stackOperand disp) rs) = some value) :
    ∃ rs', X86.Asm.step Build.config xi ge (.State rs m) Common.Events.E0 (.State rs' m) ∧
      Eventually (step1 p.toExecutable) (fun t => t.pc = p.toExecutable.addrOf (k+1) ∧
        t.data.dmem = s.dmem ∧ IntegerRegisters place rs' t.data.regs) ⟨s, p.toExecutable.addrOf k⟩ := by
  let next := X86.Asm.nextinstr_nf (X86.Asm.Pregmap.set (.IR dst) value rs)
  refine ⟨next, .exec_step_internal _ _ _ _ _ _ _ _ pc fn ins ?_, ?_⟩
  · change X86.Asm.exec_load ge .Mint64 m (stackOperand disp) rs (.IR dst) = _
    simp only [X86.Asm.exec_load, read]
    rfl
  rw [stack_offset rs ge sp] at read
  obtain ⟨bits, load, encoded⟩ := image _ value read
  have rsp := reg .RSP
  rw [sp] at rsp
  change s.regs.rsp.toBitVec = place b + bvp o at rsp
  rw [bvp_add, bvp_of_int64, bv64_repr, intOfZ_zOfInt, ← BitVec.add_assoc, ← rsp] at load
  apply step_at decoded
  simp only [stackLoad, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, AddrExpr.interp, Kraken.Effects.All, BitVec.toAddressSize,
    BitVec.take, BitVec.signed, Reg64s.get64, address_size, Width.bits, Width.bytes,
    BitVec.setWidth_eq, BitVec.ofInt_toInt, ConstExpr.interp!, BitVec.ofInt_add,
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.extractLsb'_eq_self,
    MachineData.load, Kraken.Effects.All_require_read_access, load, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  apply Eventually.done
  refine ⟨rfl, rfl, ?_⟩
  intro r
  change wordIn place (next (.IR r)) ((s.regs.set64 (physicalRegister dst) _).get64 (physicalRegister r))
  rw [read_written]
  simp only [next, X86.Asm.nextinstr_nf, X86.Asm.nextinstr, X86.Asm.undef_regs, X86.Asm.Pregmap.set,
    reduceCtorEq, ite_false, X86.Asm.preg.IR.injEq]
  by_cases eq : r = dst <;> simp [eq, encoded, reg r]

def moveAtIndex (caller index : Nat) : Option X86.Asm.instruction := do
    let b ← Common.Globalenvs.Genv.find_symbol targetEnv (posOfNatDirect caller)
    let .Internal f ← Common.Globalenvs.Genv.find_funct_ptr targetEnv b | none
    X86.Asm.find_instr (Ptrofs.unsigned (siteOffset index)) f.fn_code

def hasStackLoad (caller index : Nat) (dst : X86.Asm.ireg) (disp : _root_.Int64) : Prop :=
  moveAtIndex caller index = some (.Pmovq_rm dst (stackOperand disp))

set_option maxRecDepth 100000 in
theorem checked_stack_load {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {caller index : Nat} (dst : X86.Asm.ireg)
    (disp : _root_.Int64) (decoded : p[k]? = some (stackLoad dst disp))
    (checked : hasStackLoad caller index dst disp)
    (xi : Common.ExternalCalls.ExternalCalls)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) (s : MachineData)
    (pc : rs .PC = Common.Globalenvs.Genv.symbol_address targetEnv (posOfNatDirect caller) (siteOffset index))
    (place : block → BitVec 64) (reg : IntegerRegisters place rs s.regs)
    {b o value} (sp : rs (.IR .RSP) = .Vptr b o)
    (image : WordSlots m b (place b) place s.dmem)
    (read : Common.Memory.Mem.loadv .Mint64 m (X86.Asm.eval_addrmode targetEnv (stackOperand disp) rs) = some value) :
    ∃ rs', X86.Asm.step Build.config xi targetEnv (.State rs m) Common.Events.E0 (.State rs' m) ∧
      Eventually (step1 p.toExecutable) (fun t => t.pc = p.toExecutable.addrOf (k+1) ∧
        t.data.dmem = s.dmem ∧ IntegerRegisters place rs' t.data.regs) ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold hasStackLoad moveAtIndex at checked
  cases hb : Common.Globalenvs.Genv.find_symbol targetEnv (posOfNatDirect caller) with
  | none => simp [hb] at checked
  | some fb =>
    cases hf : Common.Globalenvs.Genv.find_funct_ptr targetEnv fb with
    | none => simp [hb, hf, Option.bind] at checked
    | some fd =>
      cases fd with
      | External ef => simp [hb, hf, Option.bind] at checked
      | Internal fn =>
        apply stack_load_step dst disp decoded xi targetEnv fn rs m s
          (by simpa [Common.Globalenvs.Genv.symbol_address, hb] using pc)
          hf (by simpa [hb, hf, Option.bind] using checked) place reg sp image read

end NautyVerified.Hybrid
