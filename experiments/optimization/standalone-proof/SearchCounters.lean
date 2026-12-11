import LinkedSearch
import Counter

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty LinkedSearch

set_option maxRecDepth 100000 in
private theorem increment_code : search[canupdatesIndex]? = some counterIncrement := rfl

theorem search_canupdates (s : MachineData) (st : SearchState n κ) (level sr : Nat)
    (input : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 184#64) 8 =
      some ((BitVec.ofNat 64 st.canupdates).toNat : Int)) :
    Eventually (step1 executable) (fun t =>
      t.pc = executable.addrOf (canupdatesIndex + 1) ∧ t.data.regs = s.regs ∧
      Mem.loadInt t.data.dmem (s.regs.r14.toBitVec + 184#64) 8 =
        some ((BitVec.ofNat 64 (install level sr st).canupdates).toNat : Int) ∧
      ∀ a w, ByteDisjoint a w (s.regs.r14.toBitVec + 184#64) 8 →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w)
      ⟨s, executable.addrOf canupdatesIndex⟩ :=
  @counter_step _ _ search layout _ increment_code s st level sr input

end NautyVerified.Standalone
