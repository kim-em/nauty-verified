import FrameImage
import RegisterMoves

namespace NautyVerified.Hybrid.NativeFrame

open CompCert4Lean Common.Values Common.Globalenvs Common.Events
open Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers NautyVerified.Word

def withFrame (old : block → BitVec 64) (fresh : block) (frame : BitVec 64) :=
  fun b => if b = fresh then frame else old b

private theorem wordIn_fresh {place : block → BitVec 64} {fresh frame value bits}
    (ok : wordIn place value bits)
    (bound : ∀ b o, value = val.Vptr b o → b ≠ fresh) :
    wordIn (withFrame place fresh frame) value bits := by
  cases value <;> try exact ok
  rename_i b o
  simpa only [wordIn, withFrame, ite_eq_right (bound b o rfl)] using ok

/-- At a linked callee entry, extend the placement by the freshly allocated
    abstract stack block. RAX receives the pre-CALL caller stack pointer and
    RSP the base of the new frame. The register relation survives in all GPRs. -/
theorem linked_frame_registers (i : Fin linkedEntries.size)
    (rs : X86.Asm.regset) (m : Common.Memory.mem) (s : MachineData)
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect (linkedEntry i).caller) Ptrofs.zero)
    (xi : Common.ExternalCalls.ExternalCalls) (place : block → BitVec 64)
    (caller : wordIn place (rs (.IR .RSP)) (s.regs.rsp.toBitVec + 8#64))
    (others : ∀ r, r ≠ .RSP → wordIn place (rs (.IR r)) (s.regs.get64 (physicalRegister r)))
    (live : ∀ r b o, rs (.IR r) = val.Vptr b o → Common.Memory.Mem.valid_block m b)
    (mapped : ∃ v, let e := linkedEntry i
      _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - (Int64.ofNat e.take).toBitVec +
        (Int64.ofNat e.link).toBitVec) 8 = some v) :
    let e := linkedEntry i
    let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
    let frame := s.regs.rsp.toBitVec - (Int64.ofNat e.take).toBitVec
    let rs' := X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (rs (.IR .RSP))
      (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr mm.2 Ptrofs.zero) rs))
    ∃ m', X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State rs' m') ∧
      Eventually (step1 (@List.toExecutable _ _ e.code (linkedLayout i).toLayout))
        (fun t => t.pc = e.finish ∧ IntegerRegisters (withFrame place mm.2 frame) rs' t.data.regs)
        ⟨s, e.start⟩ := by
  obtain ⟨_, m3, _, _, target⟩ := linked_target_step i rs m pc xi
  refine ⟨m3, target, eventually_weaken _ _ _ _ ?_ (linked_prologue i s mapped)⟩
  rintro t ⟨done, regs, _, _⟩
  refine ⟨done, ?_⟩
  let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt (linkedEntry i).size)
  have oldPtr (r b o) (h : rs (.IR r) = val.Vptr b o) : b ≠ mm.2 := fun eq =>
    Common.Memory.Mem.fresh_block_alloc m .Z0 (zOfInt (linkedEntry i).size) mm.1 mm.2 rfl
      (eq ▸ live _ _ _ h)
  intro r
  rw [regs]
  cases r
  case RAX => exact wordIn_fresh caller (oldPtr .RSP)
  case RSP => simp [wordIn, physicalRegister, X86.Asm.nextinstr, X86.Asm.Pregmap.set,
                    Reg64s.get64, withFrame, bvp_zero]
  all_goals apply wordIn_fresh (others _ (by decide)) (oldPtr _)

end NautyVerified.Hybrid.NativeFrame
