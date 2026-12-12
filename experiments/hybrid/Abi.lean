import FrameProgram
import RegisterMoves

/-!
# The System V ABI model between CompCert Asm and Kraken

The first section is **trusted**. Its definitions state how a native x86-64
machine state realizes a CompCert Asm state at the boundary of an external
function: on entry, immediately after `call`, and on exit, immediately after
`ret`. They are independent of the replaced routine. They are the only new
modelling assumptions of track 2 beyond Kraken's instruction semantics. Every
routine that replaces a C function is related to CompCert's external step through
these definitions by a proved bridge theorem. The second section contains the
bridge for `nextelement`.
-/

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-! ## Trusted ABI definitions -/

/-- Where the linked program places CompCert's blocks in the flat address space.
    A data block `b` starts at `data b`. The code position `ofs` (an instruction
    index) of function block `b` lies at byte address `code b ofs`. Every bridge
    theorem holds for every placement. -/
structure Placement where
  data : block → BitVec 64
  code : block → ptrofs → BitVec 64

/-- A CompCert code pointer realized as a native byte address. -/
def codeIn (p : Placement) : val → BitVec 64 → Prop
  | .Vptr b o, bits => bits = p.code b o
  | _, _ => False

/-- Native memory realizes CompCert memory: every readable 64-bit CompCert word
    is stored at its placed address. -/
def MemoryIn (p : Placement) (m : mem) (flat : DataMem) : Prop :=
  ∀ b, BlockImage m b (p.data b) flat

/-- The native state at the first instruction of an external function, after
    the caller's `call`, realizing the CompCert Asm state `State rs m`. This
    state is the one in which CompCert's `exec_step_external` fires. Integer
    registers other than RSP hold their CompCert values. CompCert's RSP is the
    native RSP before `call` pushed the return address. The pushed address is
    the native image of CompCert's RA. Memory is realized, and the direction
    flag is clear. -/
structure AtCall (p : Placement) (rs : X86.Asm.regset) (m : mem) (s : MachineState) : Prop where
  regs : ∀ r, r ≠ .RSP → wordIn p.data (rs (.IR r)) (s.data.regs.get64 (physicalRegister r))
  sp : wordIn p.data (rs (.IR .RSP)) (s.data.regs.rsp.toBitVec + 8#64)
  ret : ∃ ra : _root_.Int64, codeIn p (rs .RA) ra.toBitVec ∧
    _root_.Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)
  memory : MemoryIn p m s.data.dmem
  df : s.data.df = false

/-- The native state after the callee's `ret`, realizing the CompCert Asm state
    `State rs m` after the external step. The PC is the image of CompCert's PC.
    All sixteen integer registers, including RSP, hold their CompCert values;
    `Vundef` imposes no constraint. Memory is realized, and the direction flag
    is clear. -/
structure AtReturn (p : Placement) (rs : X86.Asm.regset) (m : mem) (t : MachineState) : Prop where
  pc : codeIn p (rs .PC) t.pc.toBitVec
  regs : IntegerRegisters p.data rs t.data.regs
  memory : MemoryIn p m t.data.dmem
  df : t.data.df = false

/-! ## The bridge for `nextelement` (proved) -/

/-- The block of the external `nextelement` in the compiled program. -/
def leafBlock := (Genv.find_symbol targetEnv Source.dense.id.nextelement).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem leafAddress : Genv.symbol_address targetEnv Source.dense.id.nextelement Ptrofs.zero =
    .Vptr leafBlock Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem leafDefinition : Genv.find_funct_ptr targetEnv leafBlock = some (.External leafFunction) := by
  rfl

/-- CompCert's post-call register file: only the six SysV callee-saved
    registers and RSP survive. -/
theorem undef_caller_save_ireg (rs : X86.Asm.regset) (r : X86.Asm.ireg) :
    X86.Asm.undef_caller_save_regs Build.config rs (.IR r) =
      if r = .RBX ∨ r = .RBP ∨ r = .R12 ∨ r = .R13 ∨ r = .R14 ∨ r = .R15 ∨ r = .RSP
      then rs (.IR r) else .Vundef := by
  cases r <;> rfl

/-- CompCert's register file after the external step, on integer registers. -/
theorem post_ireg (rs : X86.Asm.regset) (v : val) (r : X86.Asm.ireg) :
    X86.Asm.Pregmap.set .PC (X86.Asm.Pregmap.get .RA rs)
      (X86.Asm.set_pair (X86.Asm.loc_external_result (Common.AST.ef_sig leafFunction)) v
        (X86.Asm.undef_caller_save_regs Build.config rs)) (.IR r) =
      if r = .RAX then v
      else if r = .RBX ∨ r = .RBP ∨ r = .R12 ∨ r = .R13 ∨ r = .R14 ∨ r = .R15 ∨ r = .RSP
      then rs (.IR r) else .Vundef := by
  cases r <;> rfl

private theorem leaf_arguments {rs : X86.Asm.regset} {m args}
    (h : X86.Asm.extcall_arguments Build.config rs m leafSignature args) :
    args = [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)] := by
  have locs : CompCert4Lean.X86.Conventions1.loc_arguments Build.config leafSignature =
      [.One (.R .DI), .One (.R .SI), .One (.R .DX)] := rfl
  unfold X86.Asm.extcall_arguments at h
  rw [locs] at h
  cases h with | cons _ _ ha h =>
  cases h with | cons _ _ hb h =>
  cases h with | cons _ _ hc h =>
  cases h
  cases ha with | extcall_arg_one _ _ ha =>
  cases hb with | extcall_arg_one _ _ hb =>
  cases hc with | extcall_arg_one _ _ hc =>
  cases ha; cases hb; cases hc
  rfl

set_option maxRecDepth 100000 in
/-- **Bridge.** Every CompCert Asm step from the entry of the external
    `nextelement` is realized by the bytes linked at that symbol. Take any
    placement and any native state at the leaf's linked address that realizes
    the CompCert state in the sense of `AtCall`. Then every Kraken execution of
    the linked instructions returns to the caller in a state that realizes
    CompCert's successor state in the sense of `AtReturn`, with the data memory
    unchanged. The step is silent and leaves CompCert memory unchanged. -/
theorem leaf_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.nextelement Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = leafExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ m' = m ∧
      Eventually (step1 leafExe) (fun t => AtReturn p rs' m' t ∧ t.data.dmem = s.data.dmem) s := by
  rw [leafAddress] at pc
  cases step with
  | exec_step_internal _ _ _ _ _ _ _ _ hpc hf =>
    have e := hpc.symm.trans pc; injection e with hb; subst hb; rw [leafDefinition] at hf; cases hf
  | exec_step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ hpc hf =>
    have e := hpc.symm.trans pc; injection e with hb; subst hb; rw [leafDefinition] at hf; cases hf
  | exec_step_external b ef args res _ _ _ _ _ hpc hf hargs hcall hrs =>
    have e := hpc.symm.trans pc; injection e with hb; subst hb; rw [leafDefinition] at hf; cases hf
    obtain rfl := leaf_arguments hargs
    change (if leafName = leafName ∧ leafSignature = leafSignature then FrameExternal
      else Statement.extSem leafName leafSignature) _ _ _ _ _ _ at hcall
    rw [ite_eq_left (show leafName = leafName ∧ leafSignature = leafSignature from ⟨rfl, rfl⟩), frameExternal_eq (fun _ => 0)] at hcall
    obtain ⟨ra, retCode, slot⟩ := call.ret
    generalize hdi : rs (.IR .RDI) = vdi at hcall
    generalize hsi : rs (.IR .RSI) = vsi at hcall
    generalize hdx : rs (.IR .RDX) = vdx at hcall
    cases hcall with
    | exec _ blk ofs count pos _ ws last row run domain =>
      have rdi := call.regs .RDI (by decide)
      have rsi := call.regs .RSI (by decide)
      have rdx := call.regs .RDX (by decide)
      rw [hdi] at rdi; rw [hsi] at rsi; rw [hdx] at rdx
      obtain ⟨-, -, run⟩ := external_frame_correct
        (LeafExternal.exec (Genv.to_senv targetEnv) blk ofs count pos m ws last row run domain)
        s.data ra (p.data blk) (call.memory blk) rdi rsi rdx slot
      refine ⟨rfl, rfl, ?_⟩
      obtain ⟨data, addr⟩ := s
      simp only at entry
      subst entry
      refine eventually_weaken _ _ _ _ ?_ run
      rintro t ⟨tpc, r, value, ret, _⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ret.mem⟩
      · subst hrs
        simpa [X86.Asm.Pregmap.set, X86.Asm.Pregmap.get, tpc] using retCode
      · intro r'
        subst hrs
        have saved := ret.saved
        have sp := ret.sp
        rw [post_ireg]
        cases r' <;> simp only [reduceCtorEq, false_or, or_false, or_self, ite_true, ite_false]
        case RAX =>
          rw [value]
          simp only [wordIn, physicalRegister, Reg64s.get64]
          simp only [bv32_ir, ret.value]
        case RSP =>
          simpa [physicalRegister, Reg64s.get64, sp] using call.sp
        all_goals first
          | exact trivial
          | simpa [physicalRegister, Reg64s.get64, saved] using call.regs _ (by decide)
      · rw [ret.mem]; exact call.memory
      · rw [ret.df]; exact call.df

end NautyVerified.Hybrid.Abi
