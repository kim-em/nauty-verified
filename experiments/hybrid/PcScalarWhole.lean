import PcScalarFrame

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Memory Common.Memtype Common.Memdata
open Common.Globalenvs Common.Events Common.Smallstep Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

/-- Both exits of the linked group-size block preserve the writable field's entire
    WordSlots relation and commit the same binary64 result. The block reads the
    ELF literal from live memory. Its two exit PCs depend only on the rounded product. -/
theorem linked_block (base : Executable) (c : UInt32) (mode : supportedControl c = true)
    (xi : Common.ExternalCalls.ExternalCalls) (rs : X86.Asm.regset) (m : mem) (s : MachineData)
    (place : block → BitVec 64) (b : block) (o : ptrofs) (v : Lib.Floats.float) (k : Lib.Integers.int)
    (pc : rs .PC = .Vptr caller (siteOffset 387)) (regs : IntegerRegisters place rs s.regs)
    (r10 : rs (.IR .R10) = .Vptr b o) (r14 : rs (.IR .R14) = .Vint k)
    (placed : NativeGlobals.address statsIdent = some (place statsBlock).toNat)
    (ptrImage : WordSlots m statsBlock (place statsBlock) place s.dmem)
    (fieldImage : WordSlots m b (place b) place s.dmem)
    (global : Common.Memory.Mem.load .Mint64 m statsBlock (Ptrofs.unsigned Ptrofs.zero) = some (.Vptr b o))
    (field : Common.Memory.Mem.load .Mfloat64 m b (Ptrofs.unsigned o) = some (.Vfloat v))
    (writable : Common.Memory.Mem.valid_access m .Mfloat64 b (Ptrofs.unsigned o) Writable)
    (aligned : ZArith.BinInt.Z.divide (align_chunk .Mint64) (Ptrofs.unsigned o))
    (sep : b ≠ statsBlock) (apartPtr : Apart 0x40f9a8 (place b + bvp o))
    (apartLit : Apart 0x40c018 (place b + bvp o)) (literal : slotRead s.dmem 0x40c018 threshold)
    (hv : nanBits v.bits = false) (hk : nanBits (Lib.Floats.Float.of_int k).bits = false)
    (hp : nanBits (packed .mul v.bits (Lib.Floats.Float.of_int k).bits) = false)
    (hq : nanBits (packed .div (packed .mul v.bits (Lib.Floats.Float.of_int k).bits) threshold) = false) :
    let prod := sourceProduct v k
    let small := (flags prod.bits threshold).cf
    let value := if small then prod else sourceScaled prod
    ∃ r μ t, star (X86.Asm.step Build.config xi) targetEnv (.State rs m) E0 (.State r μ) ∧
      Eventually (step linkedRows c base) (fun last => last = t) ⟨s,entry⟩ ∧
      r .PC = .Vptr caller (siteOffset (if small then 407 else 401)) ∧
      t.pc = (if small then exitSmall else exitScaled) ∧
      WordSlots μ b (place b) place t.data.dmem ∧
      Common.Memory.Mem.load .Mfloat64 μ b (Ptrofs.unsigned o) = some (.Vfloat value) ∧
      slotRead t.data.dmem (place b + bvp o) value.bits := by
  obtain ⟨r,μ,t,source,machine,sourcePC,nativePC,slots,read,flat,_⟩ :=
    linked_block_framed base c mode xi rs m s place b o v k pc regs r10 r14 placed ptrImage
      fieldImage global field writable aligned sep apartPtr apartLit literal hv hk hp hq
  exact ⟨r,μ,t,source,machine,sourcePC,nativePC,slots,read,flat⟩

end NautyVerified.Hybrid.PcScalar.Dispatch
