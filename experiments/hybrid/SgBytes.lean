import CellsBytes
import NautyVerified.Proofs.Sparse.RefineSg.Model

/-!
# Byte images of `refine_sg_pure`'s arrays

`RefineSg`'s 4- and 8-byte decoders and encoders are `RefineCells`'; `CellsBytes`'
images `ib` (`int` arrays) and `wb` (word arrays) serve unchanged. This module adds the
image `hb` of a `short` array (`vm1`, `vm2`): the bytes `RefineSg.arr 2` produces, the
bytes a 2-byte load reads back as the element and a 2-byte store writes.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse

set_option linter.deprecated false

/-! ## `RefineSg`'s byte lists are `RefineCells`' -/

theorem le_eq : ∀ l : List Nat, RefineSg.le l = RefineCells.le l
  | [] => rfl
  | b :: l => by simp only [RefineSg.le, RefineCells.le, le_eq l]

theorem sAt4 (bs : List Nat) (i : Nat) : RefineSg.sAt 4 bs i = RefineCells.intAt bs i := by
  simp only [RefineSg.sAt, RefineSg.uAt, RefineCells.intAt, le_eq]

theorem wordAt_eq (bs : List Nat) (k : Nat) : RefineSg.wordAt bs k = RefineCells.wordAt bs k := by
  simp only [RefineSg.wordAt, RefineSg.uAt, RefineCells.wordAt, le_eq]

theorem le_lt_pow : ∀ l : List Nat, (∀ b ∈ l, b < 256) → RefineCells.le l < 256 ^ l.length
  | [] => fun _ => by simp [RefineCells.le]
  | b :: l => fun h => by
    have := le_lt_pow l (fun x hx => h x (by simp [hx]))
    have := h b (by simp)
    simp only [RefineCells.le, List.length_cons, Nat.pow_succ]
    have : 256 * RefineCells.le l + 256 ≤ 256 * 256 ^ l.length := by omega
    rw [Nat.mul_comm (256 ^ l.length)]; omega

theorem le_take_lt (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (o w : Nat) :
    RefineCells.le ((bs.drop o).take w) < 2 ^ (8 * w) := by
  have h1 := le_lt_pow ((bs.drop o).take w) (fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have h2 : ((bs.drop o).take w).length ≤ w := by simp; omega
  have : 256 ^ ((bs.drop o).take w).length ≤ 2 ^ (8 * w) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) h2
  omega

theorem uAt8 (bs : List Nat) (k : Nat) (hb : ∀ b ∈ bs, b < 256) :
    RefineSg.uAt 8 bs k = (RefineCells.wordAt bs k).toNat := by
  have lt := le_take_lt bs hb (8 * k) 8
  simp only [RefineSg.uAt, RefineCells.wordAt, le_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

theorem sBytes4 (v : Int) : RefineSg.sBytes 4 v = RefineCells.intBytes v := rfl

theorem leBytes_eq (w v : Nat) : RefineSg.leBytes w v = RefineCells.leBytes w v := rfl

theorem arr4 (f : Nat → Int) (len : Nat) : RefineSg.arr 4 f len = RefineCells.ints f len := rfl

theorem words_eq (f : Nat → BitVec 64) (len : Nat) : RefineSg.words f len = RefineCells.words f len := rfl

theorem upd_eq {α : Type} (f : Nat → α) (i : Nat) (x : α) : RefineSg.upd f i x = RefineCells.upd f i x := rfl

/-! ## Halfwords -/

/-- Byte `k` of the 16-bit two's complement image of `x`. -/
def hByte (x : Int) (k : Nat) : Nat := (x % 2 ^ 16).toNat / 256 ^ k % 256

def hb (f : Nat → Int) (j : Nat) : UInt8 := UInt8.ofNat (hByte (f (j / 2)) (j % 2))

theorem range2 : List.range 2 = [0, 1] := rfl

theorem ofBytes_hb (f : Nat → Int) (i : Nat) :
    Int.ofBytes ((List.range 2).map fun j => hb f (2 * i + j)) = f i % 2 ^ 16 := by
  have h : ∀ j < 2, (2 * i + j) / 2 = i ∧ (2 * i + j) % 2 = j := fun j hj => ⟨by omega, by omega⟩
  simp only [range2, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
    hb, (h 0 (by decide)).1, (h 0 (by decide)).2, (h 1 (by decide)).1, (h 1 (by decide)).2,
    UInt8.toNat_ofNat', hByte, Nat.mod_mod]
  have h0 : 0 ≤ f i % 2 ^ 16 := Int.emod_nonneg _ (by decide)
  have h1 : f i % 2 ^ 16 < 2 ^ 16 := Int.emod_lt_of_pos _ (by decide)
  generalize f i % 2 ^ 16 = u at h0 h1
  have : (u.toNat : Int) = u := Int.toNat_of_nonneg h0
  generalize u.toNat = w at this
  subst this
  simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow]
  omega

theorem toBytes2 (x : Int) : Int.toBytes 2 x = [(x % 256).toNat.toUInt8, (x / 256 % 256).toNat.toUInt8] := by
  simp [Int.toBytes, Int.take]

/-- The bytes a 2-byte store of `BitVec.ofInt 16 x` writes. -/
theorem store2_byte (x : Int) (k : Nat) (hk : k < 2) :
    (Int.toBytes 2 (BitVec.ofInt 16 x).toInt)[k]! = UInt8.ofNat (hByte x k) := by
  rw [toBytes2, BitVec.toInt_ofInt]
  have hb : ∀ y : Int, y.bmod (2 ^ 16) = if y % 2 ^ 16 < 2 ^ 15 then y % 2 ^ 16 else y % 2 ^ 16 - 2 ^ 16 := by
    intro y; simp [Int.bmod]
  rw [hb x]
  have h0 : 0 ≤ x % 2 ^ 16 := Int.emod_nonneg _ (by decide)
  have h1 : x % 2 ^ 16 < 2 ^ 16 := Int.emod_lt_of_pos _ (by decide)
  simp only [hByte]
  generalize x % 2 ^ 16 = u at h0 h1
  have : (u.toNat : Int) = u := Int.toNat_of_nonneg h0
  generalize u.toNat = w at this
  subst this
  apply UInt8.toNat_inj.mp
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    split <;> simp [UInt8.toNat_ofNat', toUInt8_eq] <;> omega

/-- A 2-byte store of element `i` of a `short` array. -/
theorem hb_store (f : Nat → Int) (i : Nat) (x : Int) :
    (fun j => if 2 * i ≤ j ∧ j < 2 * i + 2 then (Int.toBytes 2 (BitVec.ofInt 16 x).toInt)[j - 2 * i]!
      else hb f j) = hb (RefineCells.upd f i x) := by
  funext j
  split
  · rename_i h
    rw [store2_byte _ _ (by omega), hb, RefineCells.upd, if_pos (by omega)]
    congr 2; omega
  · rename_i h
    rw [hb, hb, RefineCells.upd, if_neg (by omega)]

theorem le_bytes2 (l : List Nat) (hl : l.length = 2) (hb : ∀ b ∈ l, b < 256) (k : Nat) (hk : k < 2) :
    RefineCells.le l / 256 ^ k % 256 = l.getD k 0 := by
  match l, hl with
  | [b0, b1], _ =>
    have := hb b0 (by simp); have := hb b1 (by simp)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [RefineCells.le] <;> omega

theorem le_lt2 (l : List Nat) (hl : l.length = 2) (hb : ∀ b ∈ l, b < 256) : RefineCells.le l < 2 ^ 16 := by
  match l, hl with
  | [b0, b1], _ =>
    have := hb b0 (by simp); have := hb b1 (by simp)
    simp [RefineCells.le]; omega

/-- Decoding and re-encoding a `short` reproduces its bytes. -/
theorem hByte_sAt2 (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (i k : Nat) (hi : 2 * i + 2 ≤ bs.length)
    (hk : k < 2) : hByte (RefineSg.sAt 2 bs i) k = bs.getD (2 * i + k) 0 := by
  have hl := length_take_drop bs (2 * i) 2 hi
  have hb' : ∀ b ∈ (bs.drop (2 * i)).take 2, b < 256 := fun b h => hb b (mem_take_drop h)
  have key := le_bytes2 _ hl hb' k hk
  have lt := le_lt2 _ hl hb'
  rw [getD_take_drop _ _ _ _ hk] at key
  rw [← key, hByte]
  simp only [RefineSg.sAt, RefineSg.uAt, le_eq]
  generalize RefineCells.le ((bs.drop (2 * i)).take 2) = u at lt ⊢
  congr 2
  split <;> omega

/-- A decoded `short` is in range. -/
theorem sAt2_range (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (i : Nat) :
    -2 ^ 15 ≤ RefineSg.sAt 2 bs i ∧ RefineSg.sAt 2 bs i < 2 ^ 15 := by
  have := le_take_lt bs hb (2 * i) 2
  simp only [RefineSg.sAt, RefineSg.uAt, le_eq]
  split <;> omega

theorem arr2_getD (f : Nat → Int) (len j : Nat) (hj : j < 2 * len) :
    (RefineSg.arr 2 f len).getD j 0 = hByte (f (j / 2)) (j % 2) := by
  unfold RefineSg.arr
  rw [getD_flatMap_const _ 2 len j (by intro i; simp [RefineSg.sBytes, RefineSg.leBytes]) hj (by decide)]
  simp only [RefineSg.sBytes, RefineSg.leBytes, hByte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by decide))]
  rfl

theorem hByte_lt (x : Int) (k : Nat) : hByte x k < 256 := Nat.mod_lt _ (by decide)

end NautyVerified.Hybrid.SgAsm
