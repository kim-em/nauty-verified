import Kraken.Tactics
import Kraken.X64.OmniSemantics

namespace NautyVerified.Hybrid.NativeFrame

def stackAddr (d : Int64) : AddrExpr := ⟨some (.reg .rsp), none, .int64 d⟩

/-- The three native instructions emitted for the target's CompCert Pallocframe. -/
def prologue (take link : Int64) : Program := [
  .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 take)))),
  .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (stackAddr (take + 8)))),
  .instr (.regular .W64 .W64 (.mov (.mem (stackAddr link)) (.reg (.low .rax .W64))))]

/-- Entry RSP points to the return address already pushed by CALL. The new
    RSP is the flat base for the abstract allocation, and the stack link
    and RAX both hold the caller's pre-CALL RSP. -/
theorem allocframe (take link : Int64) [layout : Kraken.WellFormedLayout (prologue take link)]
    (s : MachineData)
    (slot : ∃ v, Mem.loadInt s.dmem
      (s.regs.rsp.toBitVec - take.toBitVec + link.toBitVec) 8 = some v) :
    let p := prologue take link
    let base := s.regs.rsp.toBitVec - take.toBitVec
    Eventually (step1 p.toExecutable) (fun t => t.pc = p.toExecutable.addrOf 3 ∧
      t.data.regs = {s.regs with rsp := .ofBitVec base, rax := s.regs.rsp + 8} ∧
      t.data.dmem = Mem.storeInt s.dmem (base + link.toBitVec) 8
        (s.regs.rsp.toBitVec + 8#64).toInt ∧ t.data.df = s.df) ⟨s, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨v, slot⟩ := slot
  dsimp only
  sym => kstep 2; tactic =>
    simp (config := {zetaDelta := true}) only [stackAddr, address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, BitVec.add_zero, BitVec.ofNat_uInt64ToNat,
      Width.bits, ConstExpr.interp!]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [stackAddr, address_size, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, BitVec.add_zero, BitVec.ofNat_uInt64ToNat, Width.bits,
        show BitVec.ofInt 64 (0 : Int) = 0#64 by rfl, ConstExpr.interp!, Int64.toInt, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        MachineData.store, Width.bytes, slot, Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      apply Eventually.done
      refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp (config := {zetaDelta := true})
      · apply UInt64.toBitVec_inj.mp
        change s.regs.rsp.toBitVec - take.toBitVec + (take.toBitVec + 8#64) = _
        rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
        rfl
      · rw [show s.regs.rsp.toBitVec.toInt - take.toInt + (take.toInt + 8) =
              s.regs.rsp.toBitVec.toInt + 8 by omega]

end NautyVerified.Hybrid.NativeFrame
