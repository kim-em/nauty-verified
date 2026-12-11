import SplitCorrect

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty Std Kraken.X64.Parser

set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout

abbrev splitRefineExe := (splitProgram ++ refineProgram).toExecutable

private theorem labelsBound : splitProgram.usedLabels ⊆ Kraken.Program.labels splitProgram := by
  decide +kernel

private theorem splitExecutable_prefix :
    letI := splitRefineLayout.take splitProgram
    splitProgram.toExecutable = splitExe := by
  rfl

private theorem liftSplit {s : MachineData} {P : MachineState → Prop} (h : SplitAt 1 s P) :
    Eventually (step1 splitRefineExe) P ⟨s, splitExe.addrOf 1⟩ := by
  change Eventually (step1 ((splitProgram ++ refineProgram).toExecutable)) P _
  apply Eventually.append_left splitProgram refineProgram labelsBound
  rw [splitExecutable_prefix]
  exact h

private abbrev continuation : Int64 := splitRefineExe.addrOf (splitCallIndex + 1)
private abbrev returnSlot (s : MachineData) : BitVec 64 := s.regs.rsp.toBitVec - 8#64
private abbrev pushedFrame (s : MachineData) : DataMem :=
  Mem.storeInt s.dmem (returnSlot s) 8 continuation.toBitVec.toInt

private theorem nativeCall (s : MachineData)
    (slot : ∃ v, Mem.loadInt s.dmem (returnSlot s) 8 = some v) :
    Eventually (step1 splitRefineExe) (fun t =>
      t.pc = splitExe.addrOf 1 ∧ t.data.regs = {s.regs with rsp := s.regs.rsp - 8} ∧
      t.data.dmem = pushedFrame s) ⟨s, splitRefineExe.addrOf splitCallIndex⟩ := by
  obtain ⟨v, hv⟩ := slot
  apply eventually_of_interp (p := splitProgram ++ refineProgram) (k := splitCallIndex)
    (d := ⸨dir| call L0 ⸩) rfl
  letI := splitRefineExe.labels
  have target : Kraken.label! "L0" = splitExe.addrOf 1 := by
    rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
      (p := splitProgram ++ refineProgram) (k := 0) (lbl := "L0") rfl)]
    rfl
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!,
    Width.bytes, target, MachineData.store,
    Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  have present : Mem.loadInt s.dmem
      (s.regs.get64 .rsp - Width.W64.bytesv) 8 = some v := hv
  rw [present]
  simp only [Kraken.Effects.All, Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl

/-- Memory and adjacency representation before the caller executes its
direct CALL. The call itself creates the leaf's return address slot. -/
structure SplitCallImage (s : MachineData) (lab : Array Nat) (g : VSet n)
    (words : Nat → BitVec 64) : Prop where
  values : ∀ i < lab.size, lab[i]! < n
  labels : LabelsAt s.dmem s.regs.rsi.toBitVec lab
  row : ∀ i < (n+63)/64,
    Mem.loadInt s.dmem (wordSlot s.regs.rdi.toBitVec i) 8 = some ((words i).toNat : Int)
  adjacency : ∀ v < n, member (words (v >>> 6)) (BitVec.ofNat 32 v) = g.mem v
  stackSlot : ∃ v, Mem.loadInt s.dmem (returnSlot s) 8 = some v
  labelsApart : ∀ i < lab.size, ∀ j < lab.size, i ≠ j →
    ByteDisjoint (labelSlot s.regs.rsi.toBitVec i) 4 (labelSlot s.regs.rsi.toBitVec j) 4
  rowApart : ∀ i < (n+63)/64, OutsideLabels s.regs.rsi.toBitVec lab.size
    (wordSlot s.regs.rdi.toBitVec i) 8
  rowStackApart : ∀ i < (n+63)/64, ByteDisjoint (wordSlot s.regs.rdi.toBitVec i) 8 (returnSlot s) 8
  stackApart : OutsideLabels s.regs.rsi.toBitVec lab.size (returnSlot s) 8

/-- The actual direct call in the linked refinement function pushes its own
continuation, runs the entire cell split, and resumes with the reference
label array and first non-neighbour position. -/
theorem linked_refine_split_call_correct (s : MachineData) (lab : Array Nat) (g : VSet n)
    (words : Nat → BitVec 64) (lo hi fuel : Nat)
    (image : SplitCallImage s lab g words) (size : lab.size ≤ n) (signed : n ≤ 2^31)
    (bounds : lo ≤ hi ∧ hi < lab.size)
    (rl : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (rr : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (fuelFits : hi + 1 - lo ≤ fuel) :
    let out := splitCellLoop g fuel lab (lo : Int) (hi : Int)
    Eventually (step1 splitRefineExe) (fun t =>
      t.pc = continuation ∧ t.data.regs.rsp = s.regs.rsp ∧
      PreservesCalleeSaved s.regs t.data.regs ∧
      t.data.regs.rax.toNat = out.2.1.toNat ∧ LabelsAt t.data.dmem s.regs.rsi.toBitVec out.1 ∧
      ∀ addr w, OutsideLabels s.regs.rsi.toBitVec lab.size addr w →
        ByteDisjoint addr w (returnSlot s) 8 →
        Mem.loadInt t.data.dmem addr w = Mem.loadInt s.dmem addr w)
      ⟨s, splitRefineExe.addrOf splitCallIndex⟩ := by
  apply eventually_trans _ _ _ _ (nativeCall s image.stackSlot)
  intro p hp
  rcases hp with ⟨pc, regs, mem⟩
  have stack : p.data.regs.rsp.toBitVec = returnSlot s := by
    rw [regs]
    rfl
  have post : SplitImage p.data lab g words continuation := by
    refine ⟨image.values, ?_, ?_, image.adjacency, ?_, ?_, ?_, ?_⟩
    · intro i ih
      rw [regs, mem, load_store_other _ _ _ _ _ _ (by
        intro j hj k hk heq
        exact image.stackApart i ih k hk j hj heq.symm)]
      exact image.labels i ih
    · intro i ih
      rw [regs, mem, load_store_other _ _ _ _ _ _ (image.rowStackApart i ih)]
      exact image.row i ih
    · rw [stack, mem]
      have pos : continuation.toBitVec.toInt = (continuation.toBitVec.toNat : Int) := by decide +kernel
      rw [show pushedFrame s = Mem.storeInt s.dmem (returnSlot s) 8 continuation.toBitVec.toInt by rfl, pos]
      exact load_store_same _ _ _ _ (by decide) (by omega) (by
        have := continuation.toBitVec.isLt
        omega)
    · simpa [regs] using image.labelsApart
    · simpa [regs] using image.rowApart
    · simpa [regs, stack] using image.stackApart
  have run := liftSplit (linked_split_cell_correct p.data lab g words continuation lo hi fuel
    post size signed bounds (by simpa [regs] using rl) (by simpa [regs] using rr) fuelFits)
  have start : (⟨p.data, splitExe.addrOf 1⟩ : MachineState) = p := by
    cases p
    simp_all
  rw [start] at run
  apply eventually_weaken _ _ _ _ _ run
  rintro u ⟨donePC, rsp, saved, index, labs, frame⟩
  refine ⟨donePC, ?_, by simpa [PreservesCalleeSaved, regs] using saved, index,
    by simpa [regs] using labs, ?_⟩
  · rw [rsp, regs]
    exact UInt64.sub_add_cancel _ _
  · intro a w outside sep
    rw [frame a w (by simpa [regs] using outside), mem]
    exact load_store_other _ _ _ _ _ _ sep

end NautyVerified.Standalone
