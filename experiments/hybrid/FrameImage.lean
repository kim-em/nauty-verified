import LinkedPrologues
import NativeStores

namespace NautyVerified.Hybrid.NativeFrame

open CompCert4Lean Common.Values Common.Globalenvs Common.AST Common.Events
open CompCert4Lean.Common.Memory (mem)
open Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers

/-- The two abstract frame stores cannot modify an already allocated row. -/
private theorem row_loads {m m2 m3 : mem} {e : Entry} {b : block}
    (valid : Common.Memory.Mem.valid_block m b) (oldSP oldRA : val)
    (link : let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
      Common.Memory.Mem.storev Mptr mm.1 (Val.offset_ptr (.Vptr mm.2 Ptrofs.zero) (siteOffset e.link))
        oldSP = some m2)
    (ra : let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
      Common.Memory.Mem.storev Mptr m2 (Val.offset_ptr (.Vptr mm.2 Ptrofs.zero) (siteOffset e.ra))
        oldRA = some m3)
    (ofs : ptrofs) :
    Common.Memory.Mem.load .Mint64 m3 b (Ptrofs.unsigned ofs) =
    Common.Memory.Mem.load .Mint64 m b (Ptrofs.unsigned ofs) := by
  let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
  have diff : b ≠ mm.2 := fun eq => Common.Memory.Mem.fresh_block_alloc m .Z0
    (zOfInt e.size) mm.1 mm.2 rfl (eq ▸ valid)
  simp only [Common.Memory.Mem.storev, Val.offset_ptr] at link ra
  rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ ra _ _ _ (.inl diff),
      Common.Memory.Mem.load_store_other _ _ _ _ _ _ link _ _ _ (.inl diff)]
  exact Common.Memory.Mem.load_alloc_unchanged _ _ _ _ _ rfl _ _ _ valid

/-- Execute both models of a linked function entry, carrying an existing
    graph row through the fresh abstract frame and the physical stack write. -/
theorem linked_entry_preserves_row (i : Fin linkedEntries.size)
    (rs : X86.Asm.regset) (m : mem) (s : MachineData) (xi : Common.ExternalCalls.ExternalCalls)
    (pc : rs .PC = Genv.symbol_address targetEnv (posOfNatDirect (linkedEntry i).caller) Ptrofs.zero)
    (b : block) (base : BitVec 64) (valid : Common.Memory.Mem.valid_block m b)
    (image : BlockImage m b base s.dmem)
    (mapped : ∃ v, let e := linkedEntry i
      _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - BitVec.ofNat 64 e.take +
        BitVec.ofNat 64 e.link) 8 = some v)
    (sep : let e := linkedEntry i
      StackSeparate m b base (s.regs.rsp.toBitVec - BitVec.ofNat 64 e.take + BitVec.ofNat 64 e.link)) :
    let e := linkedEntry i
    let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt e.size)
    let sp := val.Vptr mm.2 Ptrofs.zero
    ∃ m3, X86.Asm.step Build.config xi targetEnv (.State rs m) E0
      (.State (X86.Asm.nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (rs (.IR .RSP))
        (X86.Asm.Pregmap.set (.IR .RSP) sp rs))) m3) ∧
      Eventually (step1 (@List.toExecutable _ _ e.code (linkedLayout i).toLayout))
        (fun t => t.pc = e.finish ∧ BlockImage m3 b base t.data.dmem ∧
          _root_.Mem.loadInt t.data.dmem s.regs.rsp.toBitVec 8 =
          _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8) ⟨s, e.start⟩ := by
  obtain ⟨m2, m3, link, ra, step⟩ := linked_target_step i rs m pc xi
  refine ⟨m3, step, eventually_weaken _ _ _ _ ?_ (linked_prologue i s mapped)⟩
  rintro t ⟨done, _, memEq, _⟩
  refine ⟨done, ?_, ?_⟩
  · intro ofs w load
    rw [row_loads valid _ _ link ra] at load
    rw [memEq]
    exact blockImage_push (.ofBitVec (s.regs.rsp.toBitVec + 8#64)) image sep ofs w load
  · rw [memEq]
    simpa [Int64.ofNat, Int64.toBitVec, BitVec.sub_add_cancel] using linked_return_slot i s

end NautyVerified.Hybrid.NativeFrame
