import RegisterMoves
import NativeStores

namespace NautyVerified.Hybrid

open CompCert4Lean Common.Values Common.Memory Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word

/-- Every loaded 64-bit word in the block, including a spilled pointer or
    an uninitialized register saved on the stack, has a native representation. -/
def WordSlots (mem : Common.Memory.mem) (b : block) (base : BitVec 64)
    (place : block → BitVec 64) (flat : DataMem) : Prop :=
  ∀ o : ptrofs, ∀ value, Common.Memory.Mem.load .Mint64 mem b (Ptrofs.unsigned o) = some value →
    ∃ bits : BitVec 64, _root_.Mem.loadInt flat (base + bvp o) 8 = some (bits.toNat : Int) ∧
      wordIn place value bits

theorem WordSlots.blockImage {m b base place flat} (image : WordSlots m b base place flat) :
    BlockImage m b base flat := by
  intro ofs w h
  obtain ⟨bits, load, eq⟩ := image ofs _ h
  change bits = bv64 w at eq
  simpa only [eq] using load

/-- Save a typed value and its physical word at the same offset. Every
    other represented slot remains available to later argument loads. -/
theorem WordSlots.store {m m' : Common.Memory.mem} {b base place flat} {offset : ptrofs}
    {value : val} {bits : BitVec 64} (before : WordSlots m b base place flat)
    (encoded : wordIn place value bits)
    (stored : Common.Memory.Mem.store .Mint64 m b (Ptrofs.unsigned offset) value = some m') :
    WordSlots m' b base place (_root_.Mem.storeInt flat (base + bvp offset) 8 bits.toInt) := by
  intro atOfs v load
  by_cases same : atOfs = offset
  · subst atOfs
    rw [Common.Memory.Mem.load_store_same _ _ _ _ _ _ stored] at load
    cases load
    refine ⟨bits, KrakenPilot.loadStoredReturn _ _ (_root_.Int64.ofBitVec bits), ?_⟩
    cases value <;> simp_all [Val.load_result, wordIn] <;> rfl
  have wa := aligned_word (Common.Memory.Mem.store_valid_access_3 _ _ _ _ _ _ stored)
  have ra := aligned_word (Common.Memory.Mem.load_valid_access _ _ _ _ _ load)
  have diff : bvp atOfs ≠ bvp offset := fun eq => same (bvp_inj.mp eq)
  have ne : (bvp atOfs).toNat ≠ (bvp offset).toNat := fun eq => diff (BitVec.eq_of_toNat_eq eq)
  have old := Common.Memory.Mem.load_store_other _ _ _ _ _ _ stored .Mint64 b (Ptrofs.unsigned atOfs)
    (Or.inr (by
      change ZArith.BinInt.Z.le (ZArith.BinInt.Z.add _ _) _ ∨ ZArith.BinInt.Z.le (ZArith.BinInt.Z.add _ _) _
      simp only [Z_le_iff, intOfZ_add, intOfZ_Ptrofs_unsigned]
      change (bvp atOfs).toNat + (8 : _root_.Int) ≤ (bvp offset).toNat ∨
        (bvp offset).toNat + (8 : _root_.Int) ≤ (bvp atOfs).toNat
      omega))
  rw [old] at load
  obtain ⟨word, read, ok⟩ := before atOfs v load
  refine ⟨word, ?_, ok⟩
  rw [← read]
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have outside : base + bvp atOfs + BitVec.ofNat 64 i ∉
      (Int.toBytes 8 bits.toInt).At (base + bvp offset) := by
    rw [mem_At_iff]
    rintro ⟨j, hj, eq⟩
    rw [Int.toBytes_length] at hj
    exact separate_word_bytes diff ra wa i (List.mem_range.mp hi) j hj eq
  simp only [_root_.Mem.storeInt, _root_.Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union_of_not_mem_right outside]

end NautyVerified.Hybrid
