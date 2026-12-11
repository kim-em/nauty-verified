import FrameImage
import Dispatch

namespace NautyVerified.Hybrid.NativeFrame

open CompCert4Lean Common.Globalenvs Common.Values Common.Events
open Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NativeGlobals
set_option maxRecDepth 100000

/-- A stack write preserves reads from any disjoint file-backed address range. -/
private theorem load_after_stack_write (mem : DataMem) (sp addr : Nat)
    (v : _root_.Int) (sz : Nat) (below : addr + sz ≤ sp) (bound : sp + 8 ≤ 2^64) :
    _root_.Mem.loadInt (_root_.Mem.storeInt mem (BitVec.ofNat 64 sp) 8 v)
      (BitVec.ofNat 64 addr) sz = _root_.Mem.loadInt mem (BitVec.ofNat 64 addr) sz := by
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have outside : BitVec.ofNat 64 addr + BitVec.ofNat 64 i ∉
      (Int.toBytes 8 v).At (BitVec.ofNat 64 sp) := by
    rw [mem_At_iff]
    rintro ⟨j, hj, overlap⟩
    rw [Int.toBytes_length] at hj
    have hi := List.mem_range.mp hi
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at overlap
    have bad := congrArg BitVec.toNat overlap
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show addr + i < 2^64 by omega),
      Nat.mod_eq_of_lt (show sp + j < 2^64 by omega)] at bad
    omega
  simp only [_root_.Mem.storeInt, _root_.Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union_of_not_mem_right outside]

private abbrev mainIndex : Fin linkedEntries.size := ⟨18, by decide⟩
private abbrev mainEntry := linkedEntry mainIndex

set_option maxRecDepth 100000 in
private theorem mainSymbol : externalTarget.prog_main = posOfNatDirect mainEntry.caller := by decide +kernel

private theorem mainPC : (X86.Asm.initial_regset externalTarget) .PC =
    Genv.symbol_address targetEnv (posOfNatDirect mainEntry.caller) Ptrofs.zero := by
  change Genv.symbol_address targetEnv externalTarget.prog_main _ = _
  rw [mainSymbol]

/-- Starting at the externally invoked main with the linked data installed
    and a mapped caller stack, both models enter the first harness frame.
    The native frame write preserves all reads from the linked data segment. -/
theorem linked_main_entry (xi : Common.ExternalCalls.ExternalCalls) (before : DataMem)
    (s : MachineData) (stack : Nat) (fits : stack < 2^64)
    (above : dataStart + linkedData.size + mainEntry.take ≤ stack)
    (rsp : s.regs.rsp.toBitVec = BitVec.ofNat 64 stack)
    (mapped : ∃ v, _root_.Mem.loadInt s.dmem
      (BitVec.ofNat 64 (stack - mainEntry.take + mainEntry.link)) 8 = some v)
    (dataInstalled : s.dmem = _root_.Mem.storeBytes before (BitVec.ofNat 64 dataStart) linkedData.toList) :
    let rs := X86.Asm.initial_regset externalTarget
    ∃ m₀ target, X86.Asm.initial_state externalTarget (.State rs m₀) ∧
      X86.Asm.step Build.config xi targetEnv (.State rs m₀) E0 target ∧
      Eventually (step1 (@List.toExecutable _ _ mainEntry.code (linkedLayout mainIndex).toLayout))
        (fun t => t.pc = mainEntry.finish ∧
          ∀ addr sz, dataStart ≤ addr → addr + sz ≤ dataStart + linkedData.size →
            _root_.Mem.loadInt t.data.dmem (BitVec.ofNat 64 addr) sz =
              ((linkedData.extract (addr-dataStart) (addr-dataStart+sz)).toList |> Int.ofBytes |> some))
        ⟨s, mainEntry.start⟩ := by
  obtain ⟨m, init⟩ := target_initializes
  obtain ⟨_, m3, _, _, targetStep⟩ := linked_target_step mainIndex _ m mainPC xi
  have range : mainEntry.link + 8 ≤ mainEntry.take := by decide
  have lower : mainEntry.take ≤ stack := by omega
  have addrEq : s.regs.rsp.toBitVec - (Int64.ofNat mainEntry.take).toBitVec +
      (Int64.ofNat mainEntry.link).toBitVec =
      BitVec.ofNat 64 (stack-mainEntry.take+mainEntry.link) := by
    rw [rsp, BitVec.ofNat_add]
    have sub := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel lower)
    rw [BitVec.ofNat_add] at sub
    change BitVec.ofNat 64 stack - BitVec.ofNat 64 mainEntry.take + _ = _
    rw [← sub, BitVec.add_sub_cancel]
    rfl
  have slot : ∃ v, _root_.Mem.loadInt s.dmem _ 8 = some v := addrEq ▸ mapped
  refine ⟨m, _, .initial_state_intro _ init, targetStep,
    eventually_weaken _ _ _ _ ?_ (linked_prologue mainIndex s slot)⟩
  rintro t ⟨done, _, written, _⟩
  refine ⟨done, ?_⟩
  intro addr sz lo hi
  rw [written, addrEq, load_after_stack_write _ _ _ _ _ (by omega) (by omega), dataInstalled]
  unfold _root_.Mem.loadInt
  rw [load_data _ _ _ _ _ (by decide +kernel) lo hi]
  rfl

end NautyVerified.Hybrid.NativeFrame
