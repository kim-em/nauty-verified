import ExternalTarget

namespace NautyVerified.Hybrid

open CompCert4Lean Common.Values Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- CompCert's word and pointer values as represented in the native integer
    register file. An undefined CompCert value imposes no constraint. -/
def wordIn (place : block → BitVec 64) : val → BitVec 64 → Prop
  | .Vundef, _ => True
  | .Vint v, bits => bits.setWidth 32 = bv32 v
  | .Vlong v, bits => bits = bv64 v
  | .Vptr b o, bits => bits = place b + bvp o
  | _, _ => False

def physicalRegister : X86.Asm.ireg → Reg64
  | .RAX => .rax | .RBX => .rbx | .RCX => .rcx | .RDX => .rdx
  | .RDI => .rdi | .RSI => .rsi | .RBP => .rbp | .RSP => .rsp
  | .R8 => .r8 | .R9 => .r9 | .R10 => .r10 | .R11 => .r11
  | .R12 => .r12 | .R13 => .r13 | .R14 => .r14 | .R15 => .r15

def IntegerRegisters (place : block → BitVec 64) (rs : X86.Asm.regset) (regs : Reg64s) :=
  ∀ r, wordIn place (rs (.IR r)) (regs.get64 (physicalRegister r))

theorem read_written (regs : Reg64s) (v : BitVec 64) (dst r : X86.Asm.ireg) :
    (regs.set64 (physicalRegister dst) v).get64 (physicalRegister r) =
      if r = dst then v else regs.get64 (physicalRegister r) := by
  cases dst <;> cases r <;> rfl

def regMove (dst src : X86.Asm.ireg) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low (physicalRegister dst) .W64))
                                  (.reg (.low (physicalRegister src) .W64))))

/-- One register move at any linked PC with a matching CompCert instruction.
    All sixteen integer registers remain related across both steps. -/
theorem registers_after_move {p : Program} [Kraken.WellFormedLayout p] (k : Nat)
    (dst src : X86.Asm.ireg) (decoded : p[k]? = some (regMove dst src))
    (xi : Common.ExternalCalls.ExternalCalls) (ge : X86.Asm.genv) (f : X86.Asm.function)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) {b ofs} (s : MachineData)
    (pc : rs .PC = .Vptr b ofs) (fn : Common.Globalenvs.Genv.find_funct_ptr ge b = some (.Internal f))
    (ins : X86.Asm.find_instr (Lib.Integers.Ptrofs.unsigned ofs) f.fn_code = some (.Pmov_rr dst src))
    (place : block → BitVec 64) (reg : IntegerRegisters place rs s.regs) :
    ∃ rs', X86.Asm.step Build.config xi ge (.State rs m) Common.Events.E0 (.State rs' m) ∧
      Eventually (step1 p.toExecutable) (fun t =>
        t.pc = p.toExecutable.addrOf (k+1) ∧ t.data.dmem = s.dmem ∧
        t.data.status = s.status ∧ IntegerRegisters place rs' t.data.regs)
        ⟨s, p.toExecutable.addrOf k⟩ := by
  let next := X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR dst) (rs (.IR src)) rs)
  refine ⟨next, .exec_step_internal _ _ _ _ _ _ _ _ pc fn ins rfl, ?_⟩
  apply step_at decoded
  apply Eventually.done
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r
  change wordIn place (next (.IR r))
    ((s.regs.set64 (physicalRegister dst) _).get64 (physicalRegister r))
  rw [read_written]
  simp only [next, X86.Asm.nextinstr, X86.Asm.Pregmap.set, reduceCtorEq, ite_false,
    X86.Asm.preg.IR.injEq]
  by_cases eq : r = dst
  · subst r
    simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, Width.bits] using reg src
  · simpa [eq] using reg r

def targetRegMove (caller index : Nat) (dst src : X86.Asm.ireg) : Bool := Id.run do
  let some b := Common.Globalenvs.Genv.find_symbol targetEnv (posOfNatDirect caller) | return false
  let some (.Internal f) := Common.Globalenvs.Genv.find_funct_ptr targetEnv b | return false
  let some (.Pmov_rr d v) := X86.Asm.find_instr
      (Lib.Integers.Ptrofs.unsigned (siteOffset index)) f.fn_code | return false
  return decide (d = dst ∧ v = src)

set_option maxRecDepth 100000 in
theorem checked_register_move {p : Program} [Kraken.WellFormedLayout p] {k caller index : Nat}
    {dst src : X86.Asm.ireg} (code : p[k]? = some (regMove dst src))
    (checked : targetRegMove caller index dst src = true)
    (xi : Common.ExternalCalls.ExternalCalls) (rs : X86.Asm.regset) (m : Common.Memory.mem)
    (s : MachineData) (place : block → BitVec 64) (reg : IntegerRegisters place rs s.regs)
    (pc : rs .PC = Common.Globalenvs.Genv.symbol_address targetEnv (posOfNatDirect caller)
      (siteOffset index)) :
    ∃ rs', X86.Asm.step Build.config xi targetEnv (.State rs m) Common.Events.E0 (.State rs' m) ∧
      Eventually (step1 p.toExecutable) (fun t =>
        t.pc = p.toExecutable.addrOf (k+1) ∧ t.data.dmem = s.dmem ∧ t.data.status = s.status ∧
          IntegerRegisters place rs' t.data.regs) ⟨s, p.toExecutable.addrOf k⟩ := by
  unfold targetRegMove at checked
  simp only [Id.run, pure] at checked
  split at checked <;> try contradiction
  rename_i b sym
  split at checked <;> try contradiction
  rename_i f fn
  split at checked <;> try contradiction
  rename_i d v found
  obtain ⟨rfl, rfl⟩ := (by simpa using checked : d = dst ∧ v = src)
  apply registers_after_move k d v code xi targetEnv f rs m s (by simpa [Common.Globalenvs.Genv.symbol_address, sym] using pc) fn found place reg

end NautyVerified.Hybrid
