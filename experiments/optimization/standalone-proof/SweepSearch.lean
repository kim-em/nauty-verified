import SplitMemory
import LinkedSearch
import SweepDispatch
import HexGraphIso.Nauty.Search.Search

namespace NautyVerified.Standalone.Sweep

open Hex.GraphIso.Nauty LinkedSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem linkedCode : DispatchCode search := by constructor <;> rfl

/-- At the child call in the full search, the argument registers encode the
    recursive node's arguments and the return slot contains its linked continuation. -/
theorem search_child_dispatch (s : MachineData) (first : Bool) (level cells tv tv1 : Nat)
    (frame : FrameImage s first level cells tv tv1) (hl : level+1 < 2^32)
    (hc : cells+1 < 2^32) (hv : tv < 2^32) (hv1 : tv1 < 2^32) :
    let firstChild := first && tv == tv1
    Eventually (step1 executable) (fun t =>
      t.pc = executable.addrOf (if firstChild then nv_firstpathnode else nv_othernode) ∧
      t.data.regs.rsp = s.regs.rsp - 8 ∧ t.data.regs.rdi = s.regs.r12 ∧
      t.data.regs.rsi = .ofNat (level+1) ∧ t.data.regs.rdx = .ofNat (cells+1) ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8
        (executable.addrOf (if firstChild then 788 else 791)).toBitVec.toInt)
      ⟨s, executable.addrOf 776⟩ :=
  @dispatch search layout linkedCode s first level cells tv tv1 frame hl hc hv hv1

theorem search_child_continuation (s : MachineData) (firstChild : Bool) :
    Eventually (step1 executable) (fun t => t.pc = executable.addrOf 791 ∧ t.data = s)
      ⟨s, executable.addrOf (if firstChild then 788 else 791)⟩ :=
  @child_continuation search layout linkedCode s firstChild

theorem search_backjump (s : MachineData) (target level : Nat)
    (rv : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 52#64) 4 = some (target : Int))
    (rl : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level : Int))
    (tb : target < 2^31) (lb : level < 2^31) :
    Eventually (step1 executable) (fun t =>
      t.pc = executable.addrOf (if target < level then 840 else 813) ∧
      t.data.regs = {s.regs with rax := .ofNat target} ∧ t.data.dmem = s.dmem)
      ⟨s, executable.addrOf 809⟩ :=
  @backjump search layout linkedCode s target level rv rl tb lb

/-- For an eligible child that unwinds above this parent, the same comparison
    determines the linked leave branch and the original sweep's returned exit. -/
theorem search_backjump_matches_sweep (s : MachineData) (first short : Bool) (ctx : Ctx n)
    (inf tcLevel fuel cfuel level cells tc tv1 tv index target : Nat) (tcell : VSet n)
    (st raw : Search n) (eligible : (!first || st.orbits[tv]! == tv) = true)
    (childOut : node (first && tv == tv1) ctx inf tcLevel fuel (level+1) (cells+1)
      (child first level tc tv st) = (.unwind target short, raw))
    (rv : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 52#64) 4 = some (target : Int))
    (rl : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level : Int))
    (lt : target < level) (lb : level < 2^31) :
    let middle := if first && tv == tv1 then afterChildFirst level tv1 raw else raw
    sweep first ctx inf tcLevel fuel (cfuel+1) level cells tc tv1 (some tv) tcell index st =
      (.unwind target short, index, {middle with fixedpts := middle.fixedpts.erase tv}) ∧
    Eventually (step1 executable) (fun t => t.pc = executable.addrOf 840 ∧
      t.data.regs = {s.regs with rax := .ofNat target} ∧ t.data.dmem = s.dmem)
      ⟨s, executable.addrOf 809⟩ := by
  constructor
  · rw [sweep.eq_3]
    cases h : first && tv == tv1 <;> rw [h] at childOut <;> simp [eligible, childOut, lt]
  · simpa [lt] using search_backjump s target level rv rl (by omega) lb


/-- A node that receives a backjump target below its level unwinds its native
    stack frame, returns to either kind of caller, and reaches the common
    parent continuation with the target still in EAX. -/
theorem search_backjump_returns_to_parent (s : MachineData) (target level : Nat)
    (parentFirstChild : Bool) (parentNode parentContext parentBase : UInt64)
    (frame : SavedFrame s parentNode parentContext parentBase
      (executable.addrOf (if parentFirstChild then 788 else 791)))
    (rv : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 52#64) 4 = some (target : Int))
    (rl : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level : Int))
    (lt : target < level) (lb : level < 2^31) :
    Eventually (step1 executable) (fun t => t.pc = executable.addrOf 791 ∧
      t.data.regs = {s.regs with rax := .ofNat target, r13 := parentNode, r12 := parentContext, rbp := parentBase, rsp := s.regs.rbp + 16} ∧ t.data.dmem = s.dmem)
      ⟨s, executable.addrOf 809⟩ := by
  apply eventually_trans _ _ _ _ (search_backjump s target level rv rl (by omega) lb)
  rintro ⟨next, pc⟩ ⟨pc_eq, regs, mem⟩
  dsimp only at regs mem pc_eq
  subst pc
  simp only [lt, ite_true]
  have saved : SavedFrame next parentNode parentContext parentBase
      (executable.addrOf (if parentFirstChild then 788 else 791)) := by
    obtain ⟨a, b, d, e⟩ := frame
    constructor <;> simp only [regs, mem] <;> assumption
  apply eventually_trans _ _ _ _ (@leave search layout linkedCode next _ _ _ _ saved)
  rintro ⟨ret, pc⟩ ⟨pc_eq, restored, sameMem⟩
  dsimp only at restored sameMem pc_eq
  subst pc
  apply eventually_trans _ _ _ _ (search_child_continuation ret parentFirstChild)
  rintro t ⟨resume, data_eq⟩
  apply Eventually.done
  exact ⟨resume, by simp only [data_eq, restored, regs], by simp only [data_eq, sameMem, mem]⟩


/-- The returned level survives the three pops, RET, and first-child jump.
    The parent records it in its own frame before updating its fixed set. -/
theorem search_parent_receives_backjump (s : MachineData) (target level : Nat)
    (firstChild : Bool) (parentNode parentContext parentBase : UInt64)
    (frame : SavedFrame s parentNode parentContext parentBase
      (executable.addrOf (if firstChild then 788 else 791)))
    (rv : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 52#64) 4 = some (target : Int))
    (rl : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level : Int))
    (slot : ∃ old, Mem.loadInt s.dmem (parentNode.toBitVec + 52#64) 4 = some old)
    (lt : target < level) (lb : level < 2^31) :
    Eventually (step1 executable) (fun t => t.pc = executable.addrOf 793 ∧
      t.data.regs = {s.regs with rax := .ofNat target, r13 := parentNode, r12 := parentContext, rbp := parentBase, rsp := s.regs.rbp + 16} ∧
      t.data.dmem = Mem.storeInt s.dmem (parentNode.toBitVec + 52#64) 4 (target : Int))
      ⟨s, executable.addrOf 809⟩ := by
  apply eventually_trans _ _ _ _
    (search_backjump_returns_to_parent s target level firstChild _ _ _ frame rv rl lt lb)
  rintro ⟨returned, pc⟩ ⟨pc_eq, regs, mem⟩
  dsimp only at pc_eq regs mem
  subst pc
  apply eventually_trans _ _ _ _ (@save_child_target search layout linkedCode returned target
    (by omega) (by rw [regs]) (by simpa only [regs, mem] using slot))
  rintro t ⟨pc, newRegs, newMem⟩
  exact Eventually.done _ ⟨pc, newRegs.trans regs, by simpa only [regs, mem] using newMem⟩


private theorem load_saved_pc (m : DataMem) (slot : BitVec 64) (pc : Int64) :
    Mem.loadInt (Mem.storeInt m slot 8 pc.toBitVec.toInt) slot 8 = some (pc.toBitVec.toNat : Int) := by
  let v := pc.toBitVec
  have bytes : Int.toBytes 8 v.toInt = Int.toBytes 8 v.toNat := by
    rw [← Int.toBytes_emod]
    congr 1
    have h : (v.toNat : Int) < 2^64 := by exact_mod_cast v.isLt
    simp [BitVec.toInt_eq_msb_cond, Int.take]
    split <;> omega
  change Mem.loadInt (Mem.storeInt m slot 8 v.toInt) slot 8 = some (v.toNat : Int)
  unfold Mem.storeInt
  rw [bytes]
  exact load_store_same _ _ _ _ (by decide) (by omega) (by exact_mod_cast v.isLt)

/-- From the parent's original frame to the shared recursive node prologue,
    the machine computes all four node arguments and installs the return slot. -/
theorem search_child_starts_node (s : MachineData) (first : Bool) (level cells tv tv1 : Nat)
    (frame : FrameImage s first level cells tv tv1) (hl : level+1 < 2^32)
    (hc : cells+1 < 2^32) (hv : tv < 2^32) (hv1 : tv1 < 2^32) :
    let firstChild := first && tv == tv1
    let ra := executable.addrOf (if firstChild then 788 else 791)
    Eventually (step1 executable) (fun t =>
      t.pc = executable.addrOf 609 ∧ t.data.regs.rdi = s.regs.r12 ∧
      t.data.regs.rsi = .ofNat (level+1) ∧ t.data.regs.rdx = .ofNat (cells+1) ∧
      t.data.regs.rcx = (if firstChild then 1 else 0) ∧
      t.data.regs.rsp = s.regs.rsp - 8 ∧
      Mem.loadInt t.data.dmem t.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 ra.toBitVec.toInt)
      ⟨s, executable.addrOf 776⟩ := by
  apply eventually_trans _ _ _ _ (search_child_dispatch s first level cells tv tv1 frame hl hc hv hv1)
  rintro ⟨entry, pc⟩ ⟨start, sp, ctx, lev, ncell, _, _, mem⟩
  dsimp only at start sp ctx lev ncell mem
  subst pc
  apply eventually_trans _ _ _ _ (@node_mode search layout linkedCode entry (first && tv == tv1))
  rintro t ⟨pc, regs, sameMem⟩
  apply Eventually.done
  refine ⟨pc, by simpa only [regs] using ctx, by simpa only [regs] using lev,
    by simpa only [regs] using ncell, by rw [regs], by simpa only [regs] using sp, ?_, sameMem.trans mem⟩
  rw [sameMem, mem, regs]
  change Mem.loadInt _ entry.regs.rsp.toBitVec 8 = _
  rw [sp]
  exact load_saved_pc _ _ _

end NautyVerified.Standalone.Sweep
