import LinkedSearch
import PolicyMemory

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

theorem search_policy_first (s : MachineData) (base firstcode : BitVec 64)
    (level code : Nat) (flag : BitVec 32) (ra : Int64) (st : SearchState n κ)
    (levelFit : level < 2^32) (codeFit : code < 2^31)
    (baseRead : policyRead s.dmem (s.regs.rdi.toBitVec + 56#64) 8 base)
    (levelRead : policyRead s.dmem (s.regs.rsi.toBitVec + 8#64) 4 (BitVec.ofNat 32 level))
    (codeRead : policyRead s.dmem (s.regs.rsi.toBitVec + 20#64) 4 (BitVec.ofNat 32 code))
    (firstPtr : policyRead s.dmem (base + 16#64) 8 firstcode)
    (firstRead : policyRead s.dmem (s.regs.rsi.toBitVec + 16#64) 4 flag)
    (first : flag ≠ 0#32)
    (bounded : level < st.firstcode.size)
    (codes : LabelsAt s.dmem firstcode st.firstcode)
    (oldFit : st.firstcode[level]! < 2^32)
    (returnRead : policyRead s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec)
    (returnApart : ByteDisjoint s.regs.rsp.toBitVec 8 (labelSlot firstcode level) 4)
    (codeApart : ∀ j < st.firstcode.size, j ≠ level →
      ByteDisjoint (labelSlot firstcode j) 4 (labelSlot firstcode level) 4) :
    Eventually (step1 LinkedSearch.executable) (fun t =>
      t.pc = ra ∧
      t.data.regs.rax.toBitVec = (BitVec.ofInt 32 (policyHint true level (recordFirst level code st))).setWidth 64 ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧
      LabelsAt t.data.dmem firstcode (recordFirst level code st).firstcode ∧
      (∀ a w, ByteDisjoint a w (labelSlot firstcode level) 4 →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w)) ⟨s, policyExe.addrOf 1⟩ := by
  apply LinkedSearch.policy_execution
  apply policy_first_matches <;> assumption

theorem search_policy_other (s : MachineData) (p : PolicyOther) (st : SearchState n κ)
    (entry : p.EntryReadable s) (input : p.Represents st)
    (numcells : Nat) (cells : numcells ≤ n) (hintRange : st.firsttc[p.level.toNat]! ≠ -2) :
    let level := p.level.toNat
    let next := compareCodes level p.code.toNat st
    Eventually (step1 LinkedSearch.executable) (fun t =>
      t.pc = p.returnAddress ∧
      t.data.regs.rsp = s.regs.rsp + 8 ∧
      t.data.regs.rax.toBitVec = (BitVec.ofInt 32 (policyHint false level next)).setWidth 64 ∧
      policyRead t.data.dmem (p.base + 96#64) 4 (BitVec.ofNat 32 next.eqlevFirst) ∧
      policyRead t.data.dmem (p.base + 100#64) 4 (BitVec.ofInt 32 next.eqlevCanon) ∧
      policyRead t.data.dmem (p.base + 124#64) 4 (BitVec.ofInt 32 next.compCanon) ∧
      policyRead t.data.dmem (policySlot p.canoncode p.level) 4 (BitVec.ofNat 32 next.canoncode[level]!) ∧
      ((t.data.regs.rax.toBitVec.setWidth 32 != 4294967294#32) && numcells != n) =
        (numcells < n && (next.eqlevFirst == level || next.compCanon >= 0)) ∧
      (∀ a w, p.OutsideWrites a w → Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w)) ⟨s, policyExe.addrOf 1⟩ := by
  apply LinkedSearch.policy_execution
  apply policy_other_entry_matches <;> assumption

end NautyVerified.Standalone
