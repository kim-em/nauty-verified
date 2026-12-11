import PcScalarCoupled
import WordSlots

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Memory Common.Memdata Common.Memtype
open Foundation.Numbers.Rocq.Coq Lib.Integers NautyVerified.Word

/-- A successful binary64 load necessarily came from eight bytes. Reading those
    same bytes as Mint64 therefore lets WordSlots furnish the native load. -/
theorem read_float_slot {m : mem} {b : block} {o : ptrofs} {base place flat}
    (image : WordSlots m b base place flat)
    (aligned : ZArith.BinInt.Z.divide (align_chunk .Mint64) (Ptrofs.unsigned o)) {v : Lib.Floats.float}
    (load : Common.Memory.Mem.load .Mfloat64 m b (Ptrofs.unsigned o) = some (.Vfloat v)) :
    _root_.Mem.loadInt flat (base + bvp o) 8 = some (v.bits.toNat : Int) := by
  have valid := Common.Memory.Mem.load_valid_access _ _ _ _ _ load
  obtain ⟨w, lw⟩ := Common.Memory.Mem.valid_access_load m .Mint64 b (Ptrofs.unsigned o) ⟨valid.1, aligned⟩
  have bytes := Common.Memory.Mem.load_result _ _ _ _ _ load
  have word := Common.Memory.Mem.load_result _ _ _ _ _ lw
  let contents := Common.Memory.Mem.getN 8 (Ptrofs.unsigned o)
    (CompCert4Lean.Lib.Maps.PMap.get b m.mem_contents)
  change .Vfloat v = decode_val .Mfloat64 contents at bytes
  change w = decode_val .Mint64 contents at word
  cases h : proj_bytes contents with
  | none => simp only [decode_val, h] at bytes; contradiction
  | some bs =>
    simp only [decode_val, h] at bytes word
    subst w
    cases bytes
    obtain ⟨bits, physical, represented⟩ := image o _ lw
    change bits = bv64 _ at represented
    subst bits
    exact physical

/-- Disjoint eight-byte objects stay readable across a native binary64 write. -/
def Apart (a b : BitVec 64) := ∀ i < 8, ∀ j < 8,
  a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

theorem load_other {flat : DataMem} {a b : BitVec 64} (v : BitVec 64) (apart : Apart a b) :
    _root_.Mem.loadInt (_root_.Mem.storeInt flat b 8 v.toInt) a 8 = _root_.Mem.loadInt flat a 8 := by
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have outside : a + .ofNat 64 i ∉ (Int.toBytes 8 v.toInt).At b := by
    rw [mem_At_iff]
    rintro ⟨j, hj, eq⟩
    exact apart i (List.mem_range.mp hi) j (by simpa only [Int.toBytes_length] using hj) eq
  simp only [_root_.Mem.storeInt, _root_.Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union_of_not_mem_right outside]

/-- An aligned Mfloat64 store writes the same bytes as a Mint64 store of the
    IEEE bit pattern, so even the other live words of the block stay related. -/
theorem store_float_slots {m m' : mem} {b : block} {o : ptrofs} {base place flat}
    {v : Lib.Floats.float} (image : WordSlots m b base place flat)
    (aligned : ZArith.BinInt.Z.divide (align_chunk .Mint64) (Ptrofs.unsigned o))
    (stored : Common.Memory.Mem.store .Mfloat64 m b (Ptrofs.unsigned o) (.Vfloat v) = some m') :
    WordSlots m' b base place (_root_.Mem.storeInt flat (base + bvp o) 8 v.bits.toInt) := by
  let w := Lib.Floats.Float.to_bits v
  have valid := Common.Memory.Mem.store_valid_access_3 _ _ _ _ _ _ stored
  obtain ⟨μ, iw⟩ := Common.Memory.Mem.valid_access_store m .Mint64 b (Ptrofs.unsigned o)
    (.Vlong w) ⟨valid.1, aligned⟩
  have same : μ = m' := by
    unfold Common.Memory.Mem.store at iw stored
    split at iw <;> try contradiction
    split at stored <;> try contradiction
    cases iw
    cases stored
    rfl
  subst μ
  apply image.store (value := .Vlong w) (bits := v.bits) _ iw
  change v.bits = bv64 (Lib.Integers.Int64.repr (zOfInt v.bits.toNat))
  simp only [bv64_repr, intOfZ_zOfInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end NautyVerified.Hybrid.PcScalar.Dispatch
