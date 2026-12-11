import Call

namespace NautyVerified.Hybrid

open CompCert4Lean Common.Values Lib.Integers
open CompCert4Lean.Common.Memory (mem)
open Foundation.Numbers.Rocq.Coq NautyVerified.Word

theorem aligned_word {μ : mem} {b offset v}
    (ok : Common.Memory.Mem.valid_access μ .Mint64 b (Ptrofs.unsigned offset) v) :
    (bvp offset).toNat % 8 = 0 := by
  obtain ⟨k, eqn⟩ := ok.2
  have eq := congrArg intOfZ eqn
  change intOfZ (Ptrofs.unsigned offset) = intOfZ (zOfInt (8 * intOfZ k)) at eq
  rw [intOfZ_Ptrofs_unsigned, intOfZ_zOfInt] at eq
  omega

theorem separate_word_bytes {base a b : BitVec 64} (ne : a ≠ b)
    (alignedA : a.toNat % 8 = 0) (alignedB : b.toNat % 8 = 0) :
    ∀ i < 8, ∀ j < 8, base + a + BitVec.ofNat 64 i ≠ base + b + BitVec.ofNat 64 j := by
  intro i hi j hj he
  have same : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, BitVec.add_assoc] at he
    exact (BitVec.add_right_inj _).mp he
  have eq := congrArg BitVec.toNat same
  have ai := a.isLt
  have bi := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  apply ne
  apply BitVec.eq_of_toNat_eq
  omega

/-- After corresponding aligned 64-bit writes, the whole CompCert block
    still agrees with the flat native memory, including every other row word.
    Placement may wrap modulo 2^64. -/
theorem blockImage_store_word {m m' : mem} {b base flat} {offset : ptrofs} {value}
    (image : BlockImage m b base flat)
    (store : Common.Memory.Mem.store .Mint64 m b (Ptrofs.unsigned offset) (.Vlong value) = some m') :
    BlockImage m' b base (_root_.Mem.storeInt flat (base + bvp offset) 8 (bv64 value).toInt) := by
  intro atOfs w load
  by_cases same : atOfs = offset
  · subst atOfs
    rw [Common.Memory.Mem.load_store_same _ _ _ _ _ _ store] at load
    cases load
    exact KrakenPilot.loadStoredReturn _ _ (_root_.Int64.ofBitVec (bv64 value))
  have wa := aligned_word (Common.Memory.Mem.store_valid_access_3 _ _ _ _ _ _ store)
  have ra := aligned_word (Common.Memory.Mem.load_valid_access _ _ _ _ _ load)
  have diff : bvp atOfs ≠ bvp offset := fun e => same (bvp_inj.mp e)
  have old := Common.Memory.Mem.load_store_other _ _ _ _ _ _ store .Mint64 b (Ptrofs.unsigned atOfs)
    (Or.inr (by
      change ZArith.BinInt.Z.le (ZArith.BinInt.Z.add _ _) _ ∨
        ZArith.BinInt.Z.le (ZArith.BinInt.Z.add _ _) _
      simp only [Z_le_iff, intOfZ_add, intOfZ_Ptrofs_unsigned]
      change (bvp atOfs).toNat + (8 : _root_.Int) ≤ (bvp offset).toNat ∨
        (bvp offset).toNat + (8 : _root_.Int) ≤ (bvp atOfs).toNat
      have ne : (bvp atOfs).toNat ≠ (bvp offset).toNat := fun e => diff (BitVec.eq_of_toNat_eq e)
      omega))
  rw [old] at load
  rw [← image _ _ load]
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have outside : base + bvp atOfs + BitVec.ofNat 64 i ∉
      (Int.toBytes 8 (bv64 value).toInt).At (base + bvp offset) := by
    rw [mem_At_iff]
    rintro ⟨j, hj, e⟩
    exact separate_word_bytes diff ra wa i (List.mem_range.mp hi) j
      (by simpa [Int.toBytes_length] using hj) e
  simp only [_root_.Mem.storeInt, _root_.Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union_of_not_mem_right outside]

end NautyVerified.Hybrid
