import PrologueSites

namespace NautyVerified.Hybrid.NativeFrame

open CompCert4Lean Common.AST Common.Events Common.Globalenvs Common.Values
open CompCert4Lean.Lib.Integers Foundation.Numbers.Rocq.Coq

structure ReturnSite where
  entry : Entry
  index : Nat
  start : Int64
  retPC : Int64
  addLength : Nat

def epilogue (take : Int64) : Program := [
  .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 take)))),
  .instr (.regular .W64 .W64 .ret)]

def ReturnSite.code (r : ReturnSite) : Program := epilogue (.ofNat r.entry.take)

@[instance_reducible]
def ReturnSite.layout (r : ReturnSite) : Kraken.Layout r.code where
  start := r.start
  instrSize i := if i = 0 then max 1 r.addLength else 1
  instrSize_pos i := by split <;> omega

theorem run_epilogue (take : Int64) [layout : Kraken.WellFormedLayout (epilogue take)]
    (s : MachineData) (ra : Int64)
    (slot : _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec + take.toBitVec) 8 =
      some (ra.toBitVec.toNat : _root_.Int)) :
    let exe := (epilogue take).toExecutable
    Eventually (step1 exe) (fun t => t.pc = ra ∧
      t.data.regs = {s.regs with rsp := UInt64.ofBitVec (s.regs.rsp.toBitVec + take.toBitVec) + 8} ∧
      t.data.dmem = s.dmem ∧ t.data.df = s.df) ⟨s, exe.addrOf 0⟩ := by
  dsimp only
  sym =>
    kstep 1
    kstep 1
    case hread =>
      tactic => simpa (config := {zetaDelta := true}) [BitVec.add_comm] using slot
    kstep 0
    tactic =>
      apply Eventually.done
      exact ⟨by simp, by simp (config := {zetaDelta := true}) [BitVec.add_comm, UInt64.add_comm], rfl, rfl⟩

/-- Every frame teardown and every return in the retained target code. -/
def targetReturnOffsets : List (Nat × Nat × Bool) :=
  externalTarget.prog_defs.flatMap fun (id, gd) =>
    match gd with
    | .Gfun (.Internal f) => f.fn_code.zipIdx.filterMap fun (op, i) =>
        match op with
        | .Pfreeframe .. => some (posToNat id, i, false)
        | .Pret => some (posToNat id, i, true)
        | _ => none
    | _ => []

def ReturnSite.checked (r : ReturnSite) : Bool := Id.run do
  let some b := Genv.find_symbol targetEnv (posOfNatDirect r.entry.caller) | return false
  let some (.Internal f) := Genv.find_funct_ptr targetEnv b | return false
  let ofs := siteOffset r.index
  let some (.Pfreeframe size ra link) := X86.Asm.find_instr (Ptrofs.unsigned ofs) f.fn_code
    | return false
  let some .Pret := X86.Asm.find_instr (Ptrofs.unsigned (Ptrofs.add ofs Ptrofs.one)) f.fn_code
    | return false
  return decide (size = zOfInt r.entry.size ∧ ra = siteOffset r.entry.ra ∧
    link = siteOffset r.entry.link)

def ReturnSite.TargetReturn (r : ReturnSite) : Prop :=
  ∀ (rs : X86.Asm.regset) (m m' : Common.Memory.mem) (stk : block)
    (savedRA savedSP : val) (xi : Common.ExternalCalls.ExternalCalls),
    rs .PC = Genv.symbol_address targetEnv (posOfNatDirect r.entry.caller) (siteOffset r.index) →
    rs (.IR .RSP) = .Vptr stk Ptrofs.zero →
    Common.Memory.Mem.loadv Mptr m (Val.offset_ptr (.Vptr stk Ptrofs.zero)
      (siteOffset r.entry.ra)) = some savedRA →
    Common.Memory.Mem.loadv Mptr m (Val.offset_ptr (.Vptr stk Ptrofs.zero)
      (siteOffset r.entry.link)) = some savedSP →
    Common.Memory.Mem.free m stk .Z0 (zOfInt r.entry.size) = some m' →
    ∃ final, Common.Smallstep.star (X86.Asm.step Build.config xi) targetEnv
      (.State rs m) E0 (.State final m') ∧ final .PC = savedRA ∧
      final (.IR .RSP) = savedSP ∧ final (.IR .RAX) = rs (.IR .RAX)

set_option maxRecDepth 100000 in
theorem ReturnSite.target_return {r : ReturnSite} (ok : r.checked = true) : r.TargetReturn := by
  intro rs m m' stk ra sp xi pc rsp loadRA loadSP free
  unfold ReturnSite.checked at ok
  simp only [Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i b hb
  split at ok <;> try contradiction
  rename_i f hf
  split at ok <;> try contradiction
  rename_i size raOfs linkOfs hfree
  split at ok <;> try contradiction
  rename_i hret
  obtain ⟨rfl, rfl, rfl⟩ := (by simpa using ok :
    size = zOfInt r.entry.size ∧ raOfs = siteOffset r.entry.ra ∧ linkOfs = siteOffset r.entry.link)
  have here : rs .PC = .Vptr b (siteOffset r.index) := by simpa [Genv.symbol_address, hb] using pc
  let after := X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RSP) sp (X86.Asm.Pregmap.set .RA ra rs))
  have first : X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State after m') := by
    refine .exec_step_internal _ _ _ _ _ _ _ _ here hf hfree ?_
    simp only [X86.Asm.exec_instr, X86.Asm.Pregmap.get, rsp, loadRA, loadSP, free]
    rfl
  let final := X86.Asm.Pregmap.set .PC ra after
  have second : X86.Asm.step Build.config xi targetEnv (.State after m') E0 (.State final m') := by
    refine .exec_step_internal _ _ _ _ _ _ _ _ ?_ hf hret rfl
    change Val.offset_ptr (rs .PC) Ptrofs.one = _
    rw [here]
    rfl
  exact ⟨final, .star_step _ _ _ _ _ _ first (.star_step _ _ _ _ _ _ second (.star_refl _) rfl) rfl,
    rfl, rfl, rfl⟩

/-- The caller's block survives deallocation of the separate callee frame.
    Both machines return to the supplied continuations and restore their
    caller stack pointers. -/
def ReturnSite.PreservesRow (r : ReturnSite) (layout : Kraken.WellFormedLayout r.code) : Prop :=
  ∀ (rs : X86.Asm.regset) (m : Common.Memory.mem) (xi : Common.ExternalCalls.ExternalCalls)
    (stk row : block) (base : BitVec 64) (savedRA savedSP : val)
    (s : MachineData) (nativeRA : Int64) (callerSP : UInt64),
    rs .PC = Genv.symbol_address targetEnv (posOfNatDirect r.entry.caller) (siteOffset r.index) →
    rs (.IR .RSP) = .Vptr stk Ptrofs.zero →
    Common.Memory.Mem.loadv Mptr m (Val.offset_ptr (.Vptr stk Ptrofs.zero) (siteOffset r.entry.ra)) =
      some savedRA →
    Common.Memory.Mem.loadv Mptr m (Val.offset_ptr (.Vptr stk Ptrofs.zero) (siteOffset r.entry.link)) =
      some savedSP →
    Common.Memory.Mem.range_perm m stk .Z0 (zOfInt r.entry.size) .Cur .Freeable →
    row ≠ stk → BlockImage m row base s.dmem →
    s.regs.rsp.toBitVec = callerSP.toBitVec - 8 - BitVec.ofNat 64 r.entry.take →
    _root_.Mem.loadInt s.dmem (callerSP.toBitVec - 8) 8 = some (nativeRA.toBitVec.toNat : _root_.Int) →
    ∃ final m', Common.Memory.Mem.free m stk .Z0 (zOfInt r.entry.size) = some m' ∧
      Common.Smallstep.star (X86.Asm.step Build.config xi) targetEnv (.State rs m) E0 (.State final m') ∧
      final .PC = savedRA ∧ final (.IR .RSP) = savedSP ∧ final (.IR .RAX) = rs (.IR .RAX) ∧
      Eventually (step1 (@List.toExecutable _ _ r.code layout.toLayout))
        (fun t => t.pc = nativeRA ∧ t.data.regs = {s.regs with rsp := callerSP} ∧
          BlockImage m' row base t.data.dmem) ⟨s, r.start⟩

theorem ReturnSite.return_preserves_row (r : ReturnSite) (layout : Kraken.WellFormedLayout r.code)
    (ok : r.checked = true)
    (start : (@List.toExecutable _ _ r.code layout.toLayout).addrOf 0 = r.start) :
    r.PreservesRow layout := by
  intro rs m xi stk row base ra sp s nativeRA callerSP pc rsp abstractRA abstractSP perms apart image stack slot
  obtain ⟨m', free⟩ := Common.Memory.Mem.range_perm_free m stk .Z0 (zOfInt r.entry.size) perms
  obtain ⟨final, steps, pc', sp', result⟩ := r.target_return ok rs m m' stk ra sp xi pc rsp abstractRA abstractSP free
  refine ⟨final, m', free, steps, pc', sp', result, ?_⟩
  have addr : s.regs.rsp.toBitVec + (Int64.ofNat r.entry.take).toBitVec = callerSP.toBitVec - 8 := by
    change s.regs.rsp.toBitVec + BitVec.ofNat 64 r.entry.take = _
    rw [stack, BitVec.sub_add_cancel]
  have restored : UInt64.ofBitVec (s.regs.rsp.toBitVec + (Int64.ofNat r.entry.take).toBitVec) + 8 = callerSP := by
    apply UInt64.toBitVec_inj.mp
    change (s.regs.rsp.toBitVec + (Int64.ofNat r.entry.take).toBitVec) + 8 = _
    rw [addr, BitVec.sub_add_cancel]
  rw [← start]
  apply eventually_weaken _ _ _ _ _ (@run_epilogue _ layout s nativeRA (by rw [addr]; exact slot))
  rintro t ⟨returned, regs, memEq, _⟩
  refine ⟨returned, restored ▸ regs, ?_⟩
  intro ofs w load
  rw [Common.Memory.Mem.load_free _ _ _ _ _ free _ _ _ (.inl apart)] at load
  rw [memEq]
  exact image ofs w load

end NautyVerified.Hybrid.NativeFrame
