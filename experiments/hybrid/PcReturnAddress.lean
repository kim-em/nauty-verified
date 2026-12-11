import LinkedPc
import LinkedPrologues
import RegisterMoves

namespace NautyVerified.Hybrid.PcReturnAddress

open CompCert4Lean Common.Values Common.Memory Common.Events Common.Globalenvs
open Foundation.Numbers.Rocq.Coq Lib.Integers NautyVerified.Word PcAlignment NativeFrame
set_option maxRecDepth 100000

/-- The terminal cut also represents a continuation. Erased instructions can
    share a boundary, so correspondence goes from the abstract PC to bytes. -/
def boundary (f : FunctionMap) (i : Nat) : Option Nat := do
  let cut ← f.cuts[i]?
  f.addresses[cut]?

def codeBlock (b : block) : Prop := ∃ f ∈ linked,
  Genv.find_symbol targetEnv (posOfNatDirect f.id) = some b

def CodeWord (v : val) (bits : BitVec 64) : Prop :=
  ∃ f ∈ linked, ∃ b i a, Genv.find_symbol targetEnv (posOfNatDirect f.id) = some b ∧
    v = .Vptr b (siteOffset i) ∧ boundary f i = some a ∧ bits = BitVec.ofNat 64 a

/-- Code and data pointers use the representation belonging to their block.
    A data pointer cannot use an arbitrary linker address for a code block. -/
noncomputable def represented (place : block → BitVec 64) (v : val) (bits : BitVec 64) : Prop := by
  classical
  exact match v with
  | .Vptr b _ => if _ : codeBlock b then CodeWord v bits else wordIn place v bits
  | _ => wordIn place v bits

theorem data_pointer (place) {b o bits} (data : ¬codeBlock b) :
    represented place (.Vptr b o) bits ↔ wordIn place (.Vptr b o) bits := by
  simp [represented, data]

theorem code_represented {v bits} (place) (code : CodeWord v bits) : represented place v bits := by
  obtain ⟨f,h,b,i,a,sym,rfl,cut,rfl⟩ := code
  have ck : codeBlock b := ⟨f,h,sym⟩
  simpa [represented,ck] using (show CodeWord (.Vptr b (siteOffset i)) (BitVec.ofNat 64 a) from
    ⟨f,h,b,i,a,sym,rfl,cut,rfl⟩)

theorem saved_pc {f : FunctionMap} {b i a z} (h : f ∈ linked)
    (sym : Genv.find_symbol targetEnv (posOfNatDirect f.id) = some b)
    (slice : f.slice i = some (a,z)) :
    CodeWord (Val.offset_ptr (.Vptr b (siteOffset i)) Ptrofs.one) (.ofNat 64 z) := by
  have off : Val.offset_ptr (.Vptr b (siteOffset i)) Ptrofs.one = .Vptr b (siteOffset (i+1)) := by
    apply congrArg (val.Vptr b)
    apply bvp_inj.mp
    change bvp (Ptrofs.add (siteOffset i) Ptrofs.one) = _
    rw [bvp_add]
    simp [siteOffset, bvp_repr, intOfZ_zOfInt, BitVec.ofInt_add]
    rfl
  refine ⟨f,h,b,i+1,z,sym,off,?_,rfl⟩
  unfold FunctionMap.slice at slice
  unfold boundary
  cases e : f.cuts[i]? <;> simp [e] at slice
  cases q : f.cuts[i+1]? <;> simp [q] at slice ⊢
  rename_i c d
  cases x : f.addresses[c]? <;> simp [x] at slice
  cases y : f.addresses[d]? <;> simp_all

def relativeCall (disp : _root_.Int64) : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.int64 disp))))

/-- Ordinary direct rel32 CALL starts at the final call instruction even if
    its compiler slice contains a prefix. The linker continuation is its upper
    boundary. The physical stack at entry to the callee contains that word. -/
theorem native_call {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {disp}
    (ins : p[k]? = some (relativeCall disp)) (s : MachineData)
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome) :
    let next := p.toExecutable.addrOf (k+1)
    Eventually (step1 p.toExecutable) (fun t => t.pc = next + disp ∧
      t.data = pushedCall s next ∧
      _root_.Mem.loadInt t.data.dmem t.data.regs.rsp.toBitVec 8 = some (next.toBitVec.toNat : _root_.Int))
      ⟨s,p.toExecutable.addrOf k⟩ := by
  apply step_at ins
  obtain ⟨_, old⟩ := Option.isSome_iff_exists.mp mapped
  change (Kraken.require_access .require_write_access _ 8 _).All _
  rw [Kraken.Effects.All_require_write_access]
  change _root_.Mem.loadInt s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes = _ at old
  rw [old]
  apply Eventually.done
  exact ⟨rfl,rfl,KrakenPilot.loadStoredReturn _ _ _⟩

/-- Uniform joint rule for a checked source call, a linked PC slice, and a
    Kraken CALL at the end of the slice. It places no condition on data placement. -/
theorem ordinary_call {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {disp} {f : FunctionMap}
    {b i a z fn dest sg} (hf : f ∈ linked)
    (sym : Genv.find_symbol targetEnv (posOfNatDirect f.id) = some b)
    (slice : f.slice i = some (a,z)) (hi : Genv.find_funct_ptr targetEnv b = some (.Internal fn))
    (op : X86.Asm.find_instr (Ptrofs.unsigned (siteOffset i)) fn.fn_code = some (.Pcall_s dest sg))
    (ins : p[k]? = some (relativeCall disp)) (upper : p.toExecutable.addrOf (k+1) = .ofNat z)
    (xi : Common.ExternalCalls.ExternalCalls) (rs : X86.Asm.regset) (m : mem) (s : MachineData)
    (pc : rs .PC = .Vptr b (siteOffset i))
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome) :
    ∃ r, X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State r m) ∧
      r .PC = Genv.symbol_address targetEnv dest Ptrofs.zero ∧
      r .RA = Val.offset_ptr (rs .PC) Ptrofs.one ∧
      Eventually (step1 p.toExecutable) (fun t => t.pc = .ofNat z + disp ∧
        t.data = pushedCall s (.ofNat z) ∧ CodeWord (r .RA) (.ofNat 64 z) ∧
          _root_.Mem.loadInt t.data.dmem t.data.regs.rsp.toBitVec 8 = some ((BitVec.ofNat 64 z).toNat : _root_.Int))
        ⟨s,p.toExecutable.addrOf k⟩ := by
  let r := X86.Asm.Pregmap.set .RA (Val.offset_ptr (rs .PC) Ptrofs.one)
    (X86.Asm.Pregmap.set .PC (Genv.symbol_address targetEnv dest Ptrofs.zero) rs)
  refine ⟨r,.exec_step_internal _ _ _ _ _ _ _ _ pc hi op rfl,rfl,rfl,?_⟩
  have run := native_call ins s mapped
  dsimp only at run
  rw [upper] at run
  refine eventually_weaken _ _ _ _ ?_ run
  rintro t ⟨target,post,load⟩
  refine ⟨target,post,?_,load⟩
  change CodeWord (Val.offset_ptr (rs .PC) Ptrofs.one) _
  rw [pc]
  exact saved_pc hf sym slice


def registerCall (src : X86.Asm.ireg) : Directive :=
  .instr (.regular .W64 .W64 (.call (.reg (.low (physicalRegister src) .W64))))

/-- Register-indirect CALL pushes the same upper boundary as a direct CALL. -/
theorem native_register_call {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {src}
    (ins : p[k]? = some (registerCall src)) (s : MachineData)
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome) :
    let next := p.toExecutable.addrOf (k+1)
    Eventually (step1 p.toExecutable) (fun t => t.pc = .ofBitVec (s.regs.get64 (physicalRegister src)) ∧
      t.data = pushedCall s next ∧
      _root_.Mem.loadInt t.data.dmem t.data.regs.rsp.toBitVec 8 = some (next.toBitVec.toNat : _root_.Int))
      ⟨s,p.toExecutable.addrOf k⟩ := by
  apply step_at ins
  obtain ⟨_, old⟩ := Option.isSome_iff_exists.mp mapped
  change (Kraken.require_access .require_write_access _ 8 _).All _
  rw [Kraken.Effects.All_require_write_access]
  change _root_.Mem.loadInt s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes = _ at old
  rw [old]
  apply Eventually.done
  refine ⟨?_,rfl,KrakenPilot.loadStoredReturn _ _ _⟩
  change Int64.ofBitVec (s.regs.get (.low (physicalRegister src) .W64)) = _
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, Width.bits]

/-- A register-indirect call checks the destination register independently of
    the saved return word. A code-register invariant can then relate the targets. -/
theorem ordinary_register_call {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {src} {f : FunctionMap}
    {b i a z fn sg} (hf : f ∈ linked)
    (sym : Genv.find_symbol targetEnv (posOfNatDirect f.id) = some b)
    (slice : f.slice i = some (a,z)) (hi : Genv.find_funct_ptr targetEnv b = some (.Internal fn))
    (op : X86.Asm.find_instr (Ptrofs.unsigned (siteOffset i)) fn.fn_code = some (.Pcall_r src sg))
    (ins : p[k]? = some (registerCall src)) (upper : p.toExecutable.addrOf (k+1) = .ofNat z)
    (xi : Common.ExternalCalls.ExternalCalls) (rs : X86.Asm.regset) (m : mem) (s : MachineData)
    (pc : rs .PC = .Vptr b (siteOffset i))
    (mapped : (_root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome) :
    ∃ r, X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State r m) ∧
      r .PC = rs (.IR src) ∧
      r .RA = Val.offset_ptr (rs .PC) Ptrofs.one ∧
      Eventually (step1 p.toExecutable) (fun t => t.pc = .ofBitVec (s.regs.get64 (physicalRegister src)) ∧
        t.data = pushedCall s (.ofNat z) ∧ CodeWord (r .RA) (.ofNat 64 z) ∧
          _root_.Mem.loadInt t.data.dmem t.data.regs.rsp.toBitVec 8 = some ((BitVec.ofNat 64 z).toNat : _root_.Int))
        ⟨s,p.toExecutable.addrOf k⟩ := by
  let r := X86.Asm.Pregmap.set .RA (Val.offset_ptr (rs .PC) Ptrofs.one)
    (X86.Asm.Pregmap.set .PC (rs (.IR src)) rs)
  refine ⟨r,.exec_step_internal _ _ _ _ _ _ _ _ pc hi op rfl,rfl,rfl,?_⟩
  have run := native_register_call ins s mapped
  dsimp only at run
  rw [upper] at run
  refine eventually_weaken _ _ _ _ ?_ run
  rintro t ⟨target,post,load⟩
  refine ⟨target,post,?_,load⟩
  change CodeWord (Val.offset_ptr (rs .PC) Ptrofs.one) _
  rw [pc]
  exact saved_pc hf sym slice


/-- At Pallocframe the abstract store contains the continuation pointer.
    The hardware CALL word is still in the slot at physical offset take.
    Some linked frames have a padding word between these two offset conventions. -/
theorem enter_with_saved_pc (j : Fin linkedEntries.size) (xi : Common.ExternalCalls.ExternalCalls)
    (rs : X86.Asm.regset) (m : mem) (s : MachineData) {bits : BitVec 64}
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect (linkedEntry j).caller) Ptrofs.zero)
    (code : CodeWord (rs .RA) bits)
    (ret : _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (bits.toNat : _root_.Int))
    (mapped : let e := linkedEntry j
      ∃ v, _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - (Int64.ofNat e.take).toBitVec +
        (Int64.ofNat e.link).toBitVec) 8 = some v) :
    let e := linkedEntry j
    ∃ r μ fresh, X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State r μ) ∧
      r (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧
      Common.Memory.Mem.loadv Common.AST.Mptr μ (Val.offset_ptr (.Vptr fresh Ptrofs.zero)
        (siteOffset e.ra)) = some (rs .RA) ∧ CodeWord (rs .RA) bits ∧
      Eventually (step1 (@List.toExecutable _ _ e.code (linkedLayout j).toLayout))
        (fun t => t.pc = e.finish ∧ _root_.Mem.loadInt t.data.dmem
          (t.data.regs.rsp.toBitVec + BitVec.ofNat 64 e.take) 8 = some (bits.toNat : _root_.Int))
        ⟨s,e.start⟩ := by
  dsimp only
  obtain ⟨m2,m3,_,ra,st⟩ := linked_target_step j rs m pc xi
  refine ⟨_,m3,_,st,rfl,?_,code,eventually_weaken _ _ _ _ ?_ (linked_prologue j s mapped)⟩
  · have isptr : ∃ b o, rs .RA = .Vptr b o := by
      obtain ⟨_,_,b,i,_,_,eq,_,_⟩ := code
      exact ⟨b,siteOffset i,eq⟩
    obtain ⟨b,o,eq⟩ := isptr
    rw [eq] at ra ⊢
    exact Common.Memory.Mem.load_store_same _ _ _ _ _ _ ra
  · rintro t ⟨done,regs,memEq,_⟩
    refine ⟨done,?_⟩
    rw [regs,memEq]
    exact (linked_return_slot j s).trans ret

end NautyVerified.Hybrid.PcReturnAddress
