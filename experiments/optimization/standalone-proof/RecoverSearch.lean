import RecoverCorrect
import LinkedSearch

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

/-- The full linked search executes the verified partition recovery routine. -/
theorem search_recover_ptn_correct (s : MachineData) (st : SearchState n κ) (inf level : Nat)
    (ra : Int64) (size : st.ptn.size = n) (nb : n < 2^32) (lb : level < 2^31) (fb : inf < 2^31)
    (values : ∀ j < n, st.ptn[j]! < 2^31) (labels : LabelsAt s.dmem s.regs.rdi.toBitVec st.ptn)
    (hn : BitVec.ofNat 32 s.regs.rdx.toNat = BitVec.ofNat 32 n)
    (hl : BitVec.ofNat 32 s.regs.rsi.toNat = BitVec.ofNat 32 level)
    (hf : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 inf)
    (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (apart : OutsideLabels s.regs.rdi.toBitVec n s.regs.rsp.toBitVec 8) :
    Eventually (step1 LinkedSearch.executable) (fun t => t.pc = ra ∧
      t.data.regs = {s.regs with rax := .ofNat n, rsp := s.regs.rsp + 8} ∧
      LabelsAt t.data.dmem s.regs.rdi.toBitVec (recoverPtn inf level st).ptn ∧
      ∀ addr w, OutsideLabels s.regs.rdi.toBitVec n addr w →
        Mem.loadInt t.data.dmem addr w = Mem.loadInt s.dmem addr w) ⟨s, recoverExe.addrOf 1⟩ := by
  apply LinkedSearch.recover_execution
  exact linked_recover_ptn_correct s st inf level ra size nb lb fb values labels hn hl hf ret apart

end NautyVerified.Standalone
