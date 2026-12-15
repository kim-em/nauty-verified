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

/-- The native byte address of offset `ofs` in data block `b`. -/
def byteAddress (p : Placement) (b : block) (ofs : Z) : BitVec 64 :=
  p.data b + BitVec.ofInt 64 (intOfZ ofs)

/-- Native memory realizes every readable CompCert byte, not only aligned
    64-bit words. A routine that writes an `int` array needs this granularity. -/
def BytesIn (p : Placement) (m : mem) (flat : DataMem) : Prop :=
  ∀ b ofs (x : byte), Common.Memory.Mem.perm m b ofs .Cur .Readable →
    Lib.Maps.ZMap.get ofs (Lib.Maps.PMap.get b m.mem_contents) = .Byte x →
    _root_.Mem.loadInt flat (byteAddress p b ofs) 1 = some (intOfZ (Byte.unsigned x))

/-- Native memory realizes every readable CompCert pointer word: a 64-bit load
    that yields a pointer finds that pointer's native address. A routine that
    reads pointers from memory, such as a struct of array pointers, needs this. -/
def PointersIn (p : Placement) (m : mem) (flat : DataMem) : Prop :=
  ∀ b (ofs : ptrofs) b' (o' : ptrofs),
    Common.Memory.Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (.Vptr b' o') →
    _root_.Mem.loadInt flat (p.data b + bvp ofs) 8 = some ((p.data b' + bvp o').toNat : _root_.Int)

/-- The placement keeps every accessible CompCert location at its own native
    address. Native writes to one location then leave every other location's
    image intact. -/
def Separated (p : Placement) (m : mem) : Prop :=
  ∀ b₁ o₁ b₂ o₂, (b₁, o₁) ≠ (b₂, o₂) →
    Common.Memory.Mem.perm m b₁ o₁ .Cur .Nonempty → Common.Memory.Mem.perm m b₂ o₂ .Cur .Nonempty →
    byteAddress p b₁ o₁ ≠ byteAddress p b₂ o₂

/-- The slot of the pushed return address, the 8 bytes at native `sp`, is not the
    image of any accessible CompCert location. It lies in the native stack below
    the caller's frame, which no CompCert block occupies. A routine that writes
    memory needs this to know that its stores leave the return address intact. -/
def SlotApart (p : Placement) (m : mem) (sp : BitVec 64) : Prop :=
  ∀ b o, Common.Memory.Mem.perm m b o .Cur .Nonempty → 8 ≤ (byteAddress p b o - sp).toNat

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
  bytes : BytesIn p m s.data.dmem
  pointers : PointersIn p m s.data.dmem
  separated : Separated p m
  slot : SlotApart p m s.data.regs.rsp.toBitVec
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
  bytes : BytesIn p m t.data.dmem
  pointers : PointersIn p m t.data.dmem
  df : t.data.df = false

/-! ## Generic bridge (proved)

A routine that replaces a C function satisfies `Realizes`: from any native entry
that realizes the arguments and memory, every Kraken execution of its bytes
returns to the pushed address with the result in RAX. That execution preserves
RSP, the callee-saved registers and DF, and realizes CompCert's post-call
memory. `external_bridge` turns this into the ABI statement about CompCert's
`exec_step_external`, for any program and any external-call provider. This is
the only theorem a new routine needs to instantiate. -/

/-- The native return of a routine. `s` is the entry state, `ra` the pushed
    address, `v` and `m'` CompCert's result and post-call memory. -/
structure NativeReturn (p : Placement) (v : val) (m' : mem) (ra : _root_.Int64)
    (s t : MachineState) : Prop where
  pc : t.pc = ra
  value : wordIn p.data v t.data.regs.rax.toBitVec
  sp : t.data.regs.rsp = s.data.regs.rsp + 8
  saved : t.data.regs.rbx = s.data.regs.rbx ∧ t.data.regs.rbp = s.data.regs.rbp ∧
    t.data.regs.r12 = s.data.regs.r12 ∧ t.data.regs.r13 = s.data.regs.r13 ∧
    t.data.regs.r14 = s.data.regs.r14 ∧ t.data.regs.r15 = s.data.regs.r15
  memory : MemoryIn p m' t.data.dmem
  bytes : BytesIn p m' t.data.dmem
  pointers : PointersIn p m' t.data.dmem
  df : t.data.df = s.data.df

/-- The proof obligation for a routine with register arguments `args`. Each
    event of the external's CompCert semantics `sem` is silent and is realized
    by `exe` from every native entry state. `post` records any additional native
    facts proved by the routine. -/
def Realizes (exe : Executable) (sem : extcall_sem) (args : List X86.Machregs.mreg)
    (post : MachineState → MachineState → Prop) : Prop :=
  ∀ ge (rs : X86.Asm.regset) m t v m' (p : Placement) (s : MachineState) (ra : _root_.Int64),
    sem ge (args.map fun r => rs (X86.Asm.preg_of r)) m t v m' →
    s.pc = exe.addrOf 0 →
    (∀ r, r ≠ .RSP → wordIn p.data (rs (.IR r)) (s.data.regs.get64 (physicalRegister r))) →
    MemoryIn p m s.data.dmem → BytesIn p m s.data.dmem → PointersIn p m s.data.dmem → Separated p m →
    SlotApart p m s.data.regs.rsp.toBitVec →
    _root_.Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int) →
    t = E0 ∧ Eventually (step1 exe) (fun u => NativeReturn p v m' ra s u ∧ post s u) s

/-- CompCert's register file after an external step with its result in RAX:
    the result, the six SysV callee-saved registers, and RSP. -/
theorem post_ireg (rs : X86.Asm.regset) (v : val) (r : X86.Asm.ireg) :
    X86.Asm.Pregmap.set .PC (X86.Asm.Pregmap.get .RA rs)
      (X86.Asm.set_pair (.One (.IR .RAX)) v (X86.Asm.undef_caller_save_regs Build.config rs)) (.IR r) =
      if r = .RAX then v
      else if r = .RBX ∨ r = .RBP ∨ r = .R12 ∨ r = .R13 ∨ r = .R14 ∨ r = .R15 ∨ r = .RSP
      then rs (.IR r) else .Vundef := by
  cases r <;> rfl

/-- Arguments passed in registers are read from those registers. -/
theorem register_arguments {rs : X86.Asm.regset} {m sg} (regs : List X86.Machregs.mreg)
    (locs : CompCert4Lean.X86.Conventions1.loc_arguments Build.config sg = regs.map fun r => .One (.R r))
    {args} (h : X86.Asm.extcall_arguments Build.config rs m sg args) :
    args = regs.map fun r => rs (X86.Asm.preg_of r) := by
  unfold X86.Asm.extcall_arguments at h
  rw [locs] at h
  clear locs
  induction regs generalizing args with
  | nil => cases h; rfl
  | cons r rest ih =>
    cases h with | cons _ _ ha h =>
    cases ha with | extcall_arg_one _ _ ha =>
    cases ha
    exact congrArg _ (ih h)

/-- **Generic bridge.** Fix any program and provider in which block `b` is the
    external `ef`, whose CompCert semantics is realized by `exe`. Every CompCert
    Asm step from the entry of `b` is realized natively: from every placement
    and every native state at the routine's address that satisfies `AtCall`,
    every Kraken execution of `exe` reaches a state that satisfies `AtReturn`
    for CompCert's successor state. -/
theorem external_bridge {ge : X86.Asm.genv} {xi : ExternalCalls} {b : block}
    {ef : Common.AST.external_function} {exe : Executable} {sem : extcall_sem}
    {args : List X86.Machregs.mreg} {post : MachineState → MachineState → Prop}
    (fn : Genv.find_funct_ptr ge b = some (.External ef))
    (calls : ∀ se vs m t v m', external_call xi ef se vs m t v m' → sem se vs m t v m')
    (locs : CompCert4Lean.X86.Conventions1.loc_arguments Build.config (Common.AST.ef_sig ef) =
      args.map fun r => .One (.R r))
    (result : X86.Asm.loc_external_result (Common.AST.ef_sig ef) = .One (.IR .RAX))
    (real : Realizes exe sem args post)
    (p : Placement) {rs m tr rs' m'} (pc : rs .PC = .Vptr b Ptrofs.zero)
    (step : X86.Asm.step Build.config xi ge (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = exe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧ Eventually (step1 exe) (fun u => AtReturn p rs' m' u ∧ post s u) s := by
  cases step with
  | exec_step_internal _ _ _ _ _ _ _ _ hpc hf =>
    have e := hpc.symm.trans pc; injection e with hb; subst hb; rw [fn] at hf; cases hf
  | exec_step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ hpc hf =>
    have e := hpc.symm.trans pc; injection e with hb; subst hb; rw [fn] at hf; cases hf
  | exec_step_external _ _ vs res _ _ _ _ _ hpc hf hargs hcall hrs =>
    have e := hpc.symm.trans pc; injection e with hb; subst hb; rw [fn] at hf; cases hf
    obtain rfl := register_arguments args locs hargs
    obtain ⟨ra, retCode, slot⟩ := call.ret
    obtain ⟨rfl, run⟩ := real _ rs m _ res m' p s ra (calls _ _ _ _ _ _ hcall) entry call.regs
      call.memory call.bytes call.pointers call.separated call.slot slot
    refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
    rintro t ⟨ret, extra⟩
    refine ⟨⟨?_, ?_, ret.memory, ret.bytes, ret.pointers, ?_⟩, extra⟩
    · subst hrs
      simpa [X86.Asm.Pregmap.set, X86.Asm.Pregmap.get, ret.pc] using retCode
    · intro r'
      subst hrs
      have saved := ret.saved
      have sp := ret.sp
      rw [result, post_ireg]
      cases r' <;> simp only [reduceCtorEq, false_or, or_false, or_self, ite_true, ite_false]
      case RAX => simpa [physicalRegister, Reg64s.get64] using ret.value
      case RSP => simpa [physicalRegister, Reg64s.get64, sp] using call.sp
      all_goals first
        | exact trivial
        | simpa [physicalRegister, Reg64s.get64, saved] using call.regs _ (by decide)
    · rw [ret.df]; exact call.df

/-! ## The bridge for `nextelement` (proved) -/

/-- The block of the external `nextelement` in the compiled program. -/
def leafBlock := (Genv.find_symbol targetEnv Source.dense.id.nextelement).getD (posOfNatDirect 1)

set_option maxRecDepth 100000 in
theorem leafAddress : Genv.symbol_address targetEnv Source.dense.id.nextelement Ptrofs.zero =
    .Vptr leafBlock Ptrofs.zero := by decide +kernel

set_option maxRecDepth 100000 in
theorem leafDefinition : Genv.find_funct_ptr targetEnv leafBlock = some (.External leafFunction) := by
  rfl

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

/-- The linked leaf bytes realize `FrameExternal`, and leave data memory unchanged. -/
theorem leaf_realizes :
    Realizes leafExe FrameExternal [.DI, .SI, .DX] (fun s u => u.data.dmem = s.data.dmem) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers _ _ slot
  change FrameExternal ge [rs (.IR .RDI), rs (.IR .RSI), rs (.IR .RDX)] m t v m' at sem
  rw [frameExternal_eq (fun _ => 0)] at sem
  generalize hdi : rs (.IR .RDI) = vdi at sem
  generalize hsi : rs (.IR .RSI) = vsi at sem
  generalize hdx : rs (.IR .RDX) = vdx at sem
  cases sem with
  | exec _ blk ofs count pos _ ws last row run domain =>
    have rdi := regs .RDI (by decide)
    have rsi := regs .RSI (by decide)
    have rdx := regs .RDX (by decide)
    rw [hdi] at rdi; rw [hsi] at rsi; rw [hdx] at rdx
    obtain ⟨-, -, run⟩ := external_frame_correct
      (LeafExternal.exec ge blk ofs count pos m ws last row run domain)
      s.data ra (p.data blk) (memory blk) rdi rsi rdx slot
    refine ⟨rfl, ?_⟩
    obtain ⟨data, addr⟩ := s
    simp only at entry
    subst entry
    refine eventually_weaken _ _ _ _ ?_ run
    rintro t ⟨tpc, r, value, ret, _⟩
    refine ⟨⟨tpc, ?_, ret.sp, ret.saved, ret.mem ▸ memory, ret.mem ▸ bytes,
      ret.mem ▸ pointers, ret.df⟩, ret.mem⟩
    rw [value]
    simp only [wordIn, bv32_ir, ret.value]

set_option maxRecDepth 100000 in
/-- **Bridge for `nextelement`.** Every CompCert Asm step from the entry of the
    external `nextelement` is realized by the bytes linked at that symbol. Take
    any placement and any native state at the leaf's linked address that
    realizes the CompCert state in the sense of `AtCall`. Then every Kraken
    execution of the linked instructions returns to the caller in a state that
    realizes CompCert's successor state in the sense of `AtReturn`, with the
    data memory unchanged. The step is silent. -/
theorem leaf_bridge (p : Placement) {rs m tr rs' m'}
    (pc : rs .PC = Genv.symbol_address targetEnv Source.dense.id.nextelement Ptrofs.zero)
    (step : X86.Asm.step Build.config frameCalls targetEnv (.State rs m) tr (.State rs' m'))
    (s : MachineState) (entry : s.pc = leafExe.addrOf 0) (call : AtCall p rs m s) :
    tr = E0 ∧
      Eventually (step1 leafExe) (fun t => AtReturn p rs' m' t ∧ t.data.dmem = s.data.dmem) s := by
  rw [leafAddress] at pc
  refine external_bridge leafDefinition ?_ rfl rfl leaf_realizes p pc step s entry call
  intro se vs m t v m' h
  change (if leafName = leafName ∧ leafSignature = leafSignature then FrameExternal
    else if leafName = cellsName ∧ leafSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if leafName = trivName ∧ leafSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if leafName = bcName ∧ leafSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if leafName = iaName ∧ leafSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if leafName = rcName ∧ leafSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if leafName = psName ∧ leafSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if leafName = puName ∧ leafSignature = puSignature then Footprint.Sem PutCore.spec
    else if leafName = caName ∧ leafSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem leafName leafSignature) se vs m t v m' at h
  rwa [ite_eq_left (show leafName = leafName ∧ leafSignature = leafSignature from ⟨rfl, rfl⟩)] at h

end NautyVerified.Hybrid.Abi
