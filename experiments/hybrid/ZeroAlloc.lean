import ZeroFill
import NativeGlobals
import NautyVerified.Proofs.Alloc.Zero

namespace NautyVerified.Hybrid.ZeroFill

open CompCert4Lean Cfrontend.Clight Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Logic NautyVerified.Program NautyVerified.Proofs.Alloc

/-- The external allocator has returned a mapped byte range. Its allocation
does not cover the two stack words the native epilogue must read. -/
structure MallocReturn (s : MachineData) (size : Nat) (saved : UInt64) (ra : _root_.Int64) : Prop where
  nonnull : s.regs.rax.toBitVec ≠ 0
  count : s.regs.rbx.toNat = size
  mapped : ∀ i < size, ∃ v, _root_.Mem.loadInt s.dmem (s.regs.rax.toBitVec + .ofNat 64 i) 1 = some v
  separate : ∀ d ∈ [8, 24], ∀ j < 8, ∀ i < size,
    s.regs.rsp.toBitVec + .ofNat 64 d + .ofNat 64 j ≠ s.regs.rax.toBitVec + .ofNat 64 i
  savedSlot : _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8) 8 = some (saved.toNat : _root_.Int)
  returnSlot : _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 24) 8 = some (ra.toBitVec.toNat : _root_.Int)

private theorem load_zeros (mem : DataMem) (base : BitVec 64) (size offset width : Nat)
    (small : size < 2^62) (inside : offset + width ≤ size) :
    _root_.Mem.loadBytes (filled mem base size) (base + BitVec.ofNat 64 offset) width =
      some (List.replicate width 0) := by
  let image : Array UInt8 := (List.replicate size 0).toArray
  have read := NativeGlobals.load_data mem image base.toNat (base.toNat + offset) width
    (by simp [image]; omega) (by omega) (by simp [image]; omega)
  simpa [image, filled, BitVec.ofNat_add, Nat.add_sub_cancel_left, List.extract_toArray,
    List.extract, List.take_replicate, List.drop_replicate, Nat.min_eq_left inside]
    using read

/-- The CompCert call returns a fresh block. Every complete 64-bit row word
loads as zero on both machines, and all bytes of the native image are specified. -/
def AllocatorCorrect (exe : Executable) (pc : _root_.Int64) : Prop :=
  ∀ {ge : genv} [NautyEnv ge]
    (xi : ExternalCalls) (size : Nat) (_small : size < 2^62) (m : mem) (k : cont) (_hk : is_call_cont k)
    (s : MachineData) (saved : UInt64) (ra : _root_.Int64) (_entry : MallocReturn s size saved ra),
    ∃ b m', Steps xi ge (.Callstate (.Internal Source.dense.fn.nauty_zalloc) [.Vlong (lr size)] k m)
        E0 (.Returnstate (.Vptr b Ptrofs.zero) k m') ∧
      (zallocSpec size).post [.Vlong (lr size)] m E0 (.Vptr b Ptrofs.zero) m' ∧
      ArrayAt m' .Mint64 b 0 (fun _ => .Vlong (lr 0)) (size / 8) ∧
      Eventually (step1 exe) (fun t => t.pc = ra ∧ t.data.regs.rax = s.regs.rax ∧
        t.data.regs.rbx = saved ∧ t.data.regs.rsp = s.regs.rsp + 32 ∧
        t.data.dmem = filled s.dmem s.regs.rax.toBitVec size ∧
        _root_.Mem.loadBytes t.data.dmem s.regs.rax.toBitVec size = some (List.replicate size 0) ∧
        ∀ i < size / 8, _root_.Mem.loadInt t.data.dmem (s.regs.rax.toBitVec + .ofNat 64 (8*i)) 8 = some 0)
        ⟨s, pc⟩

theorem matches_clight [Kraken.WellFormedLayout code] :
    AllocatorCorrect code.toExecutable (code.toExecutable.addrOf 0) := by
  intro ge env xi size small m k hk s saved ra entry
  obtain ⟨t, v, m', steps, post⟩ := zalloc_satisfies (ge := ge) (xi := xi) size
    [.Vlong (lr size)] m ⟨rfl, small⟩ k hk
  obtain ⟨rfl, b, rfl, fresh, bytes⟩ := post
  refine ⟨b, m', steps, ⟨rfl, b, rfl, fresh, bytes⟩, zero_longs bytes
    (fun o lo hi => fresh.perm o (by omega) hi) small _ (by omega), ?_⟩
  refine eventually_trans _ _ _ _ (after_malloc s size saved ra small entry.nonnull entry.count
    entry.mapped entry.separate entry.savedSlot entry.returnSlot) ?_
  rintro ⟨data, pc⟩ ⟨rfl, ptr, reg, sp, finalMem⟩
  apply Eventually.done
  refine ⟨rfl, ptr, reg, sp, finalMem, ?_, ?_⟩
  · dsimp only at *
    rw [finalMem]
    simpa using load_zeros s.dmem s.regs.rax.toBitVec size 0 size small (by omega)
  · intro i hi
    dsimp only at *
    erw [finalMem, _root_.Mem.loadInt, load_zeros _ _ _ _ _ small (by omega)]
    rfl

end NautyVerified.Hybrid.ZeroFill
