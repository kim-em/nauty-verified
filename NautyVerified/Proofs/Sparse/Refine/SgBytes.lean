import NautyVerified.Proofs.Refine.CellsBytes
import NautyVerified.Proofs.Sparse.RefineSg.Model
import NautyVerified.Proofs.Sparse.RefineSg.Spec
import NautyVerified.Proofs.Sparse.Marks
import NautyVerified.Proofs.Search.Ops

/-!
# Bytes of `refine_sg_pure`'s regions

`refine_sg_pure`'s model (`RefineSg.arr`, `sAt`, `uAt`, `words`, `wordAt`) reads
and writes the same little-endian bytes as `refine_cells`'s (`RefineCells.ints`,
`intAt`, `words`, `wordAt`), so `CellsBytes`' lemmas apply. The `short` mark arrays
are new: `bytes_of_array16` and `array16_of_bytes` relate a `Mint16signed` array of
values in `[0, 32768)` to `arr 2`.
-/

namespace NautyVerified.Sparse.RefineSg.SB

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Logic
open NautyVerified.RefineCells.CB (toMem le_lt leBytes_le le_leBytes leBytes_lt length_leBytes
  toMem_map_byteNat proj_bytes_some intOfZ_int_of_bytes byteNat_lt loadbytes_join loadbytes_sub
  toMem_append toMem_drop_take chunk_flatMap ints_chunk words_chunk intAt_ints wordAt_words
  ints_lt words_lt decode_int_le proj_bytes_toMem)

theorem le_eq : ∀ l : List Nat, le l = RefineCells.le l
  | [] => rfl
  | b :: r => by simp only [le, RefineCells.le, le_eq r]

theorem leBytes_eq : leBytes = RefineCells.leBytes := rfl

theorem byteNat_eq : byteNat = RefineCells.byteNat := rfl

theorem natByte_eq : natByte = RefineCells.natByte := rfl

theorem sBytes4 (v : Int) : sBytes 4 v = RefineCells.intBytes v := rfl

theorem arr4_eq (f : Nat → Int) (k : Nat) : arr 4 f k = RefineCells.ints f k := rfl

theorem words_eq (f : Nat → BitVec 64) (k : Nat) : words f k = RefineCells.words f k := rfl

theorem sAt4_eq (bs : List Nat) (i : Nat) : sAt 4 bs i = RefineCells.intAt bs i := by
  simp only [sAt, uAt, RefineCells.intAt, le_eq]

theorem wordAt_eq (bs : List Nat) (k : Nat) : wordAt bs k = RefineCells.wordAt bs k := by
  simp only [wordAt, uAt, RefineCells.wordAt, le_eq]

theorem uAt8_words {f : Nat → BitVec 64} {k i : Nat} (hi : i < k) :
    uAt 8 (RefineCells.words f k) i = (f i).toNat := by
  unfold uAt
  rw [le_eq, words_chunk hi, le_leBytes _ _ (by have := (f i).isLt; simpa using this)]

/-- `intAt` of a concatenation, inside the first part. -/
theorem intAt_append {a b : List Nat} {i : Nat} (h : 4 * i + 4 ≤ a.length) :
    RefineCells.intAt (a ++ b) i = RefineCells.intAt a i := by
  unfold RefineCells.intAt
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-! ## `short`s -/

/-- `sign_ext 16` of a 16-bit pattern. -/
theorem sext16 {u : Int} (h0 : 0 ≤ u) (h1 : u < 65536) :
    Lib.Integers.Int.sign_ext (zOfInt 16) (ir u) = ir (if u < 32768 then u else u - 65536) := by
  have h := CompCert4Lean.Lib.Integers.Int.sign_ext_shr_shl_proof (zOfInt 16) (ir u)
    ⟨show (0 : _root_.Int) < intOfZ (zOfInt 16) by decide,
     show intOfZ (zOfInt 16) ≤ 32 by decide⟩
  simp only at h
  rw [h]
  change Lib.Integers.Int.shr (Lib.Integers.Int.shl (ir u) (ir 16)) (ir 16) = _
  apply bv32_inj.1
  rw [bv32_shr, bv32_shl, bv32_ir, bv32_ir, bv32_ir]
  simp only [BitVec.toNat_ofInt]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_shiftLeft]
  have hu : (BitVec.ofInt 32 u).toNat = u.toNat := by rw [BitVec.toNat_ofInt]; omega
  rw [hu]
  simp only [show ((16 : Int) % ((2 ^ 32 : Nat) : Int)).toNat = 16 from rfl, Nat.shiftLeft_eq]
  have e1 : ((u.toNat * 2 ^ 16 : Nat) : Int) = u * 65536 := by omega
  rw [e1]
  have hb : (u * 65536).bmod (2 ^ 32) = if u < 32768 then u * 65536 else u * 65536 - 2 ^ 32 := by
    unfold Int.bmod
    have em : (u * 65536) % ((2 ^ 32 : Nat) : Int) = u * 65536 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    simp only [em]
    split <;> split <;> omega
  rw [hb]
  split
  · rw [show (u * 65536) / 2 ^ 16 = u by omega]
  · rw [show (u * 65536 - 2 ^ 32) / 2 ^ 16 = u - 65536 by omega]

theorem ir_inj {a b : Int} (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648) (h : ir a = ir b) : a = b := by
  have := congrArg (fun x => (bv32 x).toInt) h
  rwa [toInt_ir ⟨ha.1, ha.2⟩, toInt_ir ⟨hb.1, hb.2⟩] at this

theorem sBytes2 {v : Int} (h0 : 0 ≤ v) (h1 : v < 32768) : sBytes 2 v = leBytes 2 v.toNat := by
  unfold sBytes
  rw [Int.emod_eq_of_lt h0 (by simp; omega)]

/-- The bytes of a `short` holding `x ∈ [0, 32768)`. -/
theorem bytes_of_load16 {m : mem} {b : block} {o : Z} {x : Int} (h0 : 0 ≤ x) (h1 : x < 32768)
    (h : Mem.load .Mint16signed m b o = some (.Vint (ir x))) :
    Mem.loadbytes m b o (size_chunk .Mint16signed) = some (toMem (leBytes 2 x.toNat)) := by
  obtain ⟨bytes, hl, hv⟩ := Mem.load_loadbytes _ _ _ _ _ h
  have hlen := Mem.loadbytes_length _ _ _ _ _ hl
  rw [hl]
  unfold decode_val at hv
  split at hv
  · rename_i bl hp
    have he := proj_bytes_some hp
    subst he
    simp only [List.length_map] at hlen
    have h2 : bl.length = 2 := hlen
    simp only [val.Vint.injEq] at hv
    have hlt := le_lt (bl.map RefineCells.byteNat) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y)
    rw [List.length_map, h2] at hlt
    have hd : decode_int bl = zOfInt (RefineCells.le (bl.map RefineCells.byteNat) : Int) := by
      apply intOfZ_injective
      show intOfZ (int_of_bytes (rev_if_be bl)) = _
      rw [show rev_if_be bl = bl from rfl, intOfZ_int_of_bytes, intOfZ_zOfInt]
    have hv' : Lib.Integers.Int.sign_ext (zOfInt 16)
        (ir (RefineCells.le (bl.map RefineCells.byteNat) : Int)) = ir x := by
      show Lib.Integers.Int.sign_ext _ (Lib.Integers.Int.repr (zOfInt _)) = _
      rw [← hd]; exact hv.symm
    rw [sext16 (by omega) (by simp at hlt; omega)] at hv'
    have hu' : (RefineCells.le (bl.map RefineCells.byteNat) : Int) = x := by
      by_cases hc : (RefineCells.le (bl.map RefineCells.byteNat) : Int) < 32768
      · rw [if_pos hc] at hv'
        exact ir_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hv'
      · rw [if_neg hc] at hv'
        have := ir_inj ⟨by simp at hlt; omega, by omega⟩ ⟨by omega, by omega⟩ hv'
        omega
    congr 1
    rw [← toMem_map_byteNat, leBytes_eq]
    congr 1
    have := leBytes_le (bl.map RefineCells.byteNat) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y)
    rw [List.length_map, h2] at this
    rw [show x.toNat = RefineCells.le (bl.map RefineCells.byteNat) by omega]
    exact this.symm
  · simp at hv

theorem length_sBytes2 (v : Int) : (sBytes 2 v).length = 2 := by simp [sBytes, leBytes]

theorem arr2_succ (f : Nat → Int) (k : Nat) : arr 2 f (k + 1) = arr 2 f k ++ sBytes 2 (f k) := by
  simp [arr, List.range_succ, List.flatMap_append]

theorem bytes_of_array16 {m : mem} {b : block} {base : Int} {f : Nat → Int} {k : Nat}
    (h : ArrayAt m .Mint16signed b base (NautyVerified.Proofs.Sparse.markVals f) k)
    (hf : ∀ i < k, 0 ≤ f i ∧ f i < 32768) :
    Mem.loadbytes m b (zOfInt base) (zOfInt (2 * k : Nat)) = some (toMem (arr 2 f k)) := by
  suffices ∀ j ≤ k, Mem.loadbytes m b (zOfInt base) (zOfInt (2 * j : Nat)) =
      some (toMem (arr 2 f j)) from this k (Nat.le_refl _)
  intro j hj
  induction j with
  | zero => exact Mem.loadbytes_empty _ _ _ _ (by simp [intOfZ_zOfInt])
  | succ j ih =>
    have h1 := ih (by omega)
    have hfj := hf j (by omega)
    have h2 := bytes_of_load16 hfj.1 hfj.2 (h.load j (by omega))
    rw [arr2_succ, toMem_append, sBytes2 hfj.1 hfj.2, show 2 * (j + 1) = 2 * j + 2 by omega]
    refine loadbytes_join h1 ?_
    have : zOfInt (base + ((2 * j : Nat) : Int)) = elemOfs .Mint16signed base j := by
      simp only [elemOfs, csize]; congr 1
    rw [this]
    exact h2

theorem arr2_chunk {f : Nat → Int} {k i : Nat} (hi : i < k) :
    (((arr 2 f k).drop (2 * i)).take 2) = sBytes 2 (f i) :=
  chunk_flatMap 2 (fun i => sBytes 2 (f i)) (fun _ => length_sBytes2 _) k i hi

theorem sAt2_arr2 {f : Nat → Int} {k i : Nat} (hi : i < k) (h0 : 0 ≤ f i) (h1 : f i < 32768) :
    sAt 2 (arr 2 f k) i = f i := by
  unfold sAt uAt
  rw [arr2_chunk hi, sBytes2 h0 h1, le_eq, leBytes_eq,
    le_leBytes _ _ (by simp; omega)]
  simp only
  rw [if_pos (by simp; omega)]
  omega

theorem sBytes_lt (w : Nat) (v : Int) : ∀ x ∈ sBytes w v, x < 256 := leBytes_lt _ _

theorem arr_lt (w : Nat) (f : Nat → Int) (k : Nat) : ∀ x ∈ arr w f k, x < 256 := by
  intro x hx
  simp only [arr, List.mem_flatMap] at hx
  obtain ⟨_, _, hx⟩ := hx
  exact sBytes_lt _ _ x hx

theorem load16_of_bytes {m : mem} {b : block} {o : Z} {v : Int} (h0 : 0 ≤ v) (h1 : v < 32768)
    (h : Mem.loadbytes m b o (size_chunk .Mint16signed) = some (toMem (leBytes 2 v.toNat)))
    (ha : ZArith.BinInt.Z.divide (align_chunk .Mint16signed) o) :
    Mem.load .Mint16signed m b o = some (.Vint (ir v)) := by
  rw [Mem.loadbytes_load _ _ _ _ _ h ha]
  simp only [decode_val, proj_bytes_toMem]
  rw [leBytes_eq, decode_int_le (leBytes_lt _ _), le_leBytes _ _ (by simp; omega)]
  have := sext16 h0 (by omega)
  rw [if_pos h1] at this
  rw [show ((v.toNat : Nat) : Int) = v by omega]
  exact congrArg (fun x => some (val.Vint x)) this

theorem array16_of_bytes {m : mem} {b : block} {base : Int} {f : Nat → Int} {k : Nat}
    (h : Mem.loadbytes m b (zOfInt base) (zOfInt (2 * k : Nat)) = some (toMem (arr 2 f k)))
    (hf : ∀ i < k, 0 ≤ f i ∧ f i < 32768)
    (hw : ∀ i < k, Mem.valid_access m .Mint16signed b (elemOfs .Mint16signed base i) .Writable)
    (h0 : 0 ≤ base) (hfit : base + 2 * k < 2 ^ 64) :
    ArrayAt m .Mint16signed b base (NautyVerified.Proofs.Sparse.markVals f) k := by
  have c2 : intOfZ (size_chunk .Mint16signed) = 2 := rfl
  refine ⟨h0, by simpa [csize, c2] using hfit, fun i hi => ?_, hw⟩
  have hs := loadbytes_sub h (s := 2 * i) (k := 2) (by omega)
  rw [toMem_drop_take, arr2_chunk hi, sBytes2 (hf i hi).1 (hf i hi).2] at hs
  exact load16_of_bytes (hf i hi).1 (hf i hi).2 (o := elemOfs .Mint16signed base i)
    (by simp only [elemOfs, csize, c2]; exact hs) (hw i hi).2

end NautyVerified.Sparse.RefineSg.SB
