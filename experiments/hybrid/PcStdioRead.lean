import PcMainInput
import PcStdioImage
import Kraken.Tactics

namespace NautyVerified.Hybrid.Stdio

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean Common.AST Common.Events Common.Values Common.Memory Common.Globalenvs
open Common.Smallstep Common.ExternalCalls Foundation.Numbers.Rocq.Coq Lib.Integers NautyVerified.Word
open MainInput PcReturnAddress

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def readTrace (w : Lib.Integers.int64) : trace := [.Event_syscall Statement.nameRead [] (.EVlong w)]

/-- The repository's ordinary C external environment records a converted long
    as one syscall event. This is also the native provider's observable trace. -/
theorem read_event (oracle : MachineState → UInt64) (w : Lib.Integers.int64) (m : mem) :
    external_call (hybridCalls oracle) (.EF_external Statement.nameRead Statement.sigRead)
      (Genv.to_senv targetEnv) [] m (readTrace w) (.Vlong w) m := by
  change (if Statement.nameRead = leafName ∧ Statement.sigRead = leafSignature then LeafExternal oracle else
      Statement.extSem Statement.nameRead Statement.sigRead) _ [] m _ _ m
  rw [ite_eq_right (by decide +kernel)]
  simp only [Statement.extSem,and_self,ite_true]
  change Statement.ReadStep _ [] m _ _ m
  exact .intro _ _ _ _ (.ev_match_long w)

private def readBlock := (Genv.find_symbol targetEnv readId).getD (posOfNatDirect 1)
omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem readAt : Genv.symbol_address targetEnv readId Ptrofs.zero = .Vptr readBlock Ptrofs.zero :=
  by decide +kernel
omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem readFun : Genv.find_funct_ptr targetEnv readBlock =
    some (.External (.EF_external Statement.nameRead Statement.sigRead)) := by
  have h : (match Genv.find_funct_ptr targetEnv readBlock with
    | some (.External (.EF_external nm sg)) => decide (nm = Statement.nameRead ∧ sg = Statement.sigRead)
    | _ => false) = true := by decide +kernel
  split at h <;> try contradiction
  rename_i nm sg e
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
  exact e

theorem source_read (oracle : MachineState → UInt64) (rs : X86.Asm.regset) (m : mem)
    (w : Lib.Integers.int64) (atRead : rs .PC = Genv.symbol_address targetEnv readId Ptrofs.zero) :
    ∃ r, X86.Asm.step Build.config (hybridCalls oracle) targetEnv (.State rs m) (readTrace w) (.State r m) ∧
      r .PC = rs .RA ∧ r (.IR .RAX) = .Vlong w ∧ r (.IR .RSP) = rs (.IR .RSP) := by
  let r := X86.Asm.Pregmap.set .PC (rs .RA) (X86.Asm.set_pair (X86.Asm.loc_external_result Statement.sigRead)
    (.Vlong w) (X86.Asm.undef_caller_save_regs Build.config rs))
  refine ⟨r,.exec_step_external readBlock _ [] (.Vlong w) rs m _ r m (atRead.trans readAt) readFun ?_
    (read_event oracle w m) rfl,rfl,rfl,rfl⟩
  exact .nil _

abbrev retOp : Directive := .instr (.regular .W64 .W64 .ret)
def retCode : Program := [retOp]

instance : Kraken.WellFormedLayout retCode where
  start := readRetAddress
  instrSize _ := 1
  instrSize_pos _ := by decide
  unique_labels := by decide +kernel
  no_overflow := by decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
/-- RET itself always executes the pinned Kraken semantics and obtains the
    continuation by loading from memory. This rule can also serve a tail-called
    output provider when its linked return instruction is supplied. -/
theorem abi_return {p : Program} [Kraken.WellFormedLayout p] {k : Nat} (ret : p[k]? = some retOp)
    (s : MachineData) (ra : _root_.Int64)
    (slot : _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    Eventually (step1 p.toExecutable) (fun t => t.pc = ra ∧ t.data.dmem = s.dmem ∧
      t.data.regs = {s.regs with rsp := s.regs.rsp + 8}) ⟨s,p.toExecutable.addrOf k⟩ := by
  apply step_at ret
  change (Kraken.require_access .require_read_access _ 8 _).All _
  rw [Kraken.Effects.All_require_read_access]
  change _root_.Mem.loadInt s.dmem (s.regs.get64 .rsp) Width.W64.bytes = _ at slot
  rw [slot]
  apply Eventually.done
  refine ⟨?_,rfl,rfl⟩
  simp

/-- Contract for the successful stdio conversion up to its linked RET. The
    physical stack slot at entry survives, the ABI stack pointer is restored,
    and nonwrapping caller memory reads at or above the entry stack pointer survive. C and libc are trusted at this boundary. Caller-save registers,
    scratch storage, and status bits may change arbitrarily. -/
structure ReadSuccess (w : Lib.Integers.int64) (entry beforeRet : MachineState) : Prop where
  entryPC : entry.pc = readAddress
  retPC : beforeRet.pc = readRetAddress
  result : beforeRet.data.regs.rax.toBitVec = bv64 w
  stack : beforeRet.data.regs.rsp = entry.data.regs.rsp
  calleeSaved : ∀ r ∈ [Reg64.rbx,.rbp,.r12,.r13,.r14,.r15],
    beforeRet.data.regs.get64 r = entry.data.regs.get64 r
  callerMemory : ∀ a n, entry.data.regs.rsp.toBitVec.toNat ≤ a.toNat →
    a.toNat + n ≤ 2^64 → _root_.Mem.loadInt beforeRet.data.dmem a n = _root_.Mem.loadInt entry.data.dmem a n

def Provider (exec : MachineState → MachineState → Prop) (w : Lib.Integers.int64) :=
  ∀ entry : MachineState, entry.pc = readAddress → ∃ beforeRet, exec entry beforeRet ∧ ReadSuccess w entry beforeRet

/-- This is the external boundary transition. It records the same event that
    CompCert's extSem accepts. The surrounding linked code runs in Kraken. -/
def providerStep (exec : MachineState → MachineState → Prop) (w : Lib.Integers.int64) (entry : MachineState) (t : trace) (beforeRet : MachineState) :=
  exec entry beforeRet ∧ ReadSuccess w entry beforeRet ∧ t = readTrace w

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
theorem native_read (exec : MachineState → MachineState → Prop) (w : Lib.Integers.int64) (contract : Provider exec w) (entry : MachineState)
    (atRead : entry.pc = readAddress) (ra : _root_.Int64)
    (slot : _root_.Mem.loadInt entry.data.dmem entry.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int))
    (fits : entry.data.regs.rsp.toBitVec.toNat + 8 ≤ 2^64) :
    ∃ beforeRet, providerStep exec w entry (readTrace w) beforeRet ∧
      Eventually (step1 retCode.toExecutable) (fun last => last.pc = ra ∧
        last.data.regs.rax.toBitVec = bv64 w ∧ last.data.regs.rsp = entry.data.regs.rsp + 8 ∧
        (∀ a n, entry.data.regs.rsp.toBitVec.toNat ≤ a.toNat → a.toNat + n ≤ 2^64 →
          _root_.Mem.loadInt last.data.dmem a n = _root_.Mem.loadInt entry.data.dmem a n)) beforeRet := by
  obtain ⟨u,actual,h⟩ := contract entry atRead
  have s : _root_.Mem.loadInt u.data.dmem u.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int) := by
    rw [h.stack,h.callerMemory _ 8 (Nat.le_refl _) fits]
    exact slot
  have run := abi_return (p := retCode) (k := 0) rfl u.data ra s
  refine ⟨u,⟨actual,h,rfl⟩,?_⟩
  rcases u with ⟨d,pc⟩
  have retPC := h.retPC
  change pc = _ at retPC
  subst pc
  refine eventually_weaken _ _ _ _ ?_ run
  rintro last ⟨pc,mem,regs⟩
  rw [regs,mem]
  exact ⟨pc,h.result,congrArg (· + 8) h.stack,h.callerMemory⟩


omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
/-- The byte at the successful stdio return site is an ordinary near RET. -/
theorem read_ret_bytes : readBytes[9]? = some [0xc3] ∧ readRetAddress = 0x40b223 ∧
    readAddress = 0x40b200 := by decide +kernel

/-- Start at the process's main entry and read exactly one input. The supplied
    native-body execution relation denotes the successful stdio call up to RET;
    the final RET comes from the linked code. The sole abstract event describes
    the same input word as the native ABI register at the main continuation. -/
theorem main_reads_word (oracle : MachineState → UInt64) (s : MachineData) (ret : BitVec 64)
    (w : Lib.Integers.int64) (exec : MachineState → MachineState → Prop)
    (provider : Provider exec w)
    (stack : Mapped s) (oldRet : _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ret.toNat : _root_.Int))
    (fits : (pushed s).toNat + 8 ≤ 2^64) :
    ∃ m r μ fresh, X86.Asm.initial_state externalTarget (.State (X86.Asm.initial_regset externalTarget) m) ∧
      star (X86.Asm.step Build.config (hybridCalls oracle)) targetEnv
        (.State (X86.Asm.initial_regset externalTarget) m) (readTrace w) (.State r μ) ∧
      r .PC = Genv.symbol_address targetEnv (posOfNatDirect 156) (siteOffset 8) ∧
      r (.IR .RAX) = .Vlong w ∧ r (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧
      Eventually (step1 nativeCode.toExecutable) (fun entry => entry.pc = readAddress ∧
        ∃ beforeRet, providerStep exec w entry (readTrace w) beforeRet ∧
          Eventually (step1 retCode.toExecutable) (fun last => last.pc = 0x404117 ∧
            last.data.regs.rax.toBitVec = bv64 w ∧ last.data.regs.rsp.toBitVec = base s ∧
            (∀ a n, (pushed s).toNat ≤ a.toNat → a.toNat+n ≤ 2^64 →
              _root_.Mem.loadInt last.data.dmem a n = _root_.Mem.loadInt (finalMem s) a n)) beforeRet)
        ⟨s,0x4040e0⟩ := by
  obtain ⟨m,atBoundary,μ,fresh,init,reach,pc,continuation,_,sp,_,_,_,native⟩ :=
    entry_to_nv_read (hybridCalls oracle) s ret stack oldRet
  obtain ⟨r,read,pc',value,sp'⟩ := source_read oracle atBoundary μ w pc
  refine ⟨m,r,μ,fresh,init,?_,pc'.trans continuation,value,sp'.trans sp,eventually_weaken _ _ _ _ ?_ native⟩
  · exact star_trans _ _ _ _ _ _ _ reach _ _ _ (.star_step _ _ _ E0 _ _ read (.star_refl _) rfl) rfl
  · rintro entry ⟨atRead,rsp,mem,pushedRA,_,_,_⟩
    obtain ⟨u,actual,run⟩ := native_read exec w provider entry atRead 0x404117 pushedRA (rsp ▸ fits)
    refine ⟨atRead,u,actual,eventually_weaken _ _ _ _ ?_ run⟩
    rintro last ⟨pcLast,word,stackLast,frame⟩
    refine ⟨pcLast,word,?_,?_⟩
    · rw [stackLast]
      change entry.data.regs.rsp.toBitVec + 8 = _
      rw [rsp]
      exact BitVec.sub_add_cancel (base s) (8#64)
    · intro a n lo hi
      exact (frame a n (rsp ▸ lo) hi).trans (congrArg (fun m => _root_.Mem.loadInt m a n) mem)

end NautyVerified.Hybrid.Stdio
