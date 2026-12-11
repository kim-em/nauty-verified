import LinkedSearch
import SplitCall

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

/-- The split contract executes in the full linked handwritten search.
    The continuation is supplied by its caller. -/
theorem search_split_correct (s : MachineData) (lab : Array Nat) (g : VSet n)
    (words : Nat → BitVec 64) (ra : Int64) (lo hi fuel : Nat)
    (image : SplitImage s lab g words ra) (size : lab.size ≤ n) (signed : n ≤ 2^31)
    (bounds : lo ≤ hi ∧ hi < lab.size)
    (rl : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (rr : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (fuelFits : hi + 1 - lo ≤ fuel) :
    let out := splitCellLoop g fuel lab (lo : Int) (hi : Int)
    Eventually (step1 LinkedSearch.executable) (fun t =>
      t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧ PreservesCalleeSaved s.regs t.data.regs ∧
      t.data.regs.rax.toNat = out.2.1.toNat ∧ LabelsAt t.data.dmem s.regs.rsi.toBitVec out.1 ∧
      ∀ addr w, OutsideLabels s.regs.rsi.toBitVec lab.size addr w →
        Mem.loadInt t.data.dmem addr w = Mem.loadInt s.dmem addr w) ⟨s, splitExe.addrOf 1⟩ := by
  apply LinkedSearch.split_execution
  exact linked_split_cell_correct s lab g words ra lo hi fuel image size signed bounds rl rr fuelFits

/-- In the full search image the refinement call pushes its actual linked
    continuation, partitions the cell, and returns to the caller. -/
theorem search_refine_split_call_correct (s : MachineData) (lab : Array Nat) (g : VSet n)
    (words : Nat → BitVec 64) (lo hi fuel : Nat)
    (image : SplitCallImage s lab g words) (size : lab.size ≤ n) (signed : n ≤ 2^31)
    (bounds : lo ≤ hi ∧ hi < lab.size)
    (rl : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (rr : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (fuelFits : hi + 1 - lo ≤ fuel) :
    let out := splitCellLoop g fuel lab (lo : Int) (hi : Int)
    Eventually (step1 LinkedSearch.executable) (fun t =>
      t.pc = splitRefineExe.addrOf (splitCallIndex + 1) ∧ t.data.regs.rsp = s.regs.rsp ∧
      PreservesCalleeSaved s.regs t.data.regs ∧
      t.data.regs.rax.toNat = out.2.1.toNat ∧ LabelsAt t.data.dmem s.regs.rsi.toBitVec out.1 ∧
      ∀ addr w, OutsideLabels s.regs.rsi.toBitVec lab.size addr w →
        ByteDisjoint addr w (s.regs.rsp.toBitVec - 8#64) 8 →
        Mem.loadInt t.data.dmem addr w = Mem.loadInt s.dmem addr w)
      ⟨s, splitRefineExe.addrOf splitCallIndex⟩ := by
  apply LinkedSearch.refine_execution
  exact linked_refine_split_call_correct s lab g words lo hi fuel image size signed bounds rl rr fuelFits

end NautyVerified.Standalone
