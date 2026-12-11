import EntryPoint
import FrameRegisters
import StackSlot

namespace NautyVerified.Hybrid.NativeFrame

open CompCert4Lean Common.Globalenvs Common.Values Common.Events Common.AST
open Foundation.Numbers.Rocq.Coq Lib.Integers NautyVerified.Word

set_option maxRecDepth 100000

abbrev mainFrameIndex : Fin linkedEntries.size := ⟨18, by decide⟩
abbrev mainFrameEntry := linkedEntry mainFrameIndex

/-- The root frame saves two abstract null sentinels. The native ABI supplies
    a caller stack and a return PC for those slots. Only these two slots and
    the temporary RAX copy receive this special interpretation. -/
theorem main_frame_sentinels (xi : Common.ExternalCalls.ExternalCalls)
    (place : block → BitVec 64) (s : MachineData) (ret : BitVec 64)
    (returnSlot : _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ret.toNat : Int))
    (mapped : ∃ v, let e := mainFrameEntry
      _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - (Int64.ofNat e.take).toBitVec +
        (Int64.ofNat e.link).toBitVec) 8 = some v) :
    let e := mainFrameEntry
    let rs := X86.Asm.initial_regset externalTarget
    let base := s.regs.rsp.toBitVec - (Int64.ofNat e.take).toBitVec
    ∃ m fresh rs' m', X86.Asm.initial_state externalTarget (.State rs m) ∧
      X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State rs' m') ∧
      rs' (.IR .RAX) = Vnullptr ∧ rs' (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧
      Common.Memory.Mem.loadv Mptr m' (Val.offset_ptr (.Vptr fresh Ptrofs.zero) (siteOffset e.ra)) = some Vnullptr ∧
      Common.Memory.Mem.loadv Mptr m' (Val.offset_ptr (.Vptr fresh Ptrofs.zero) (siteOffset e.link)) = some Vnullptr ∧
      Eventually (step1 (@List.toExecutable _ _ e.code (linkedLayout mainFrameIndex).toLayout))
        (fun t => t.pc = e.finish ∧ t.data.regs.rax = s.regs.rsp + 8 ∧
          (∀ r, r ≠ .RAX → wordIn (withFrame place fresh base) (rs' (.IR r))
            (t.data.regs.get64 (physicalRegister r))) ∧
          _root_.Mem.loadInt t.data.dmem (base + BitVec.ofNat 64 e.take) 8 = some (ret.toNat : Int) ∧
          _root_.Mem.loadInt t.data.dmem (base + BitVec.ofNat 64 e.link) 8 =
            some ((s.regs.rsp.toBitVec + 8#64).toNat : Int)) ⟨s, e.start⟩ := by
  dsimp only
  obtain ⟨m, init⟩ := NativeGlobals.target_initializes
  let rs := X86.Asm.initial_regset externalTarget
  let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt mainFrameEntry.size)
  have symbol : externalTarget.prog_main = posOfNatDirect mainFrameEntry.caller := by decide +kernel
  have pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect mainFrameEntry.caller) Ptrofs.zero := by
    change Genv.symbol_address targetEnv externalTarget.prog_main _ = _
    rw [symbol]
  obtain ⟨m2,m3,sp,ra,target⟩ := linked_target_step mainFrameIndex rs m pc xi
  refine ⟨m, mm.2, _, m3, .initial_state_intro _ init, target, rfl, rfl, ?_, ?_,
    eventually_weaken _ _ _ _ ?_ (linked_prologue mainFrameIndex s mapped)⟩
  · exact Common.Memory.Mem.load_store_same _ _ _ _ _ _ ra
  · simp only [Common.Memory.Mem.loadv, Val.offset_ptr]
    rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ ra Mptr mm.2 _ (Or.inr (Or.inl (by decide +kernel)))]
    exact Common.Memory.Mem.load_store_same _ _ _ _ _ _ sp
  · rintro t ⟨done, regs, mem, _⟩
    refine ⟨done, by rw [regs], ?_, ?_, ?_⟩
    · intro r neq
      rw [regs]
      cases r <;> try contradiction
      case RSP => simp [wordIn, withFrame, bvp_zero, X86.Asm.nextinstr, X86.Asm.Pregmap.set,
                         Reg64s.get64, physicalRegister, mm]
      all_goals trivial
    · rw [mem]
      exact (linked_return_slot mainFrameIndex s).trans returnSlot
    · rw [mem]
      exact KrakenPilot.loadStoredReturn _ _ (.ofBitVec (s.regs.rsp.toBitVec + 8#64))

end NautyVerified.Hybrid.NativeFrame
