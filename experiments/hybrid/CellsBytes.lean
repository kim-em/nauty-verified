import CellsMem
import NautyVerified.Proofs.RefineCells.Model

/-!
# Byte images of the model's arrays

`ib f` is the little-endian byte image of the `int` array `f`, `wb f` that of the
word array `f`. These are the bytes `RefineCells.ints` and `RefineCells.words`
produce, the bytes a 4- or 8-byte native load reads back as the element, and the
bytes a native store of the element writes.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

/-- Byte `k` of the 32-bit two's complement image of `x`. -/
def intByte (x : Int) (k : Nat) : Nat := (x % 2 ^ 32).toNat / 256 ^ k % 256

/-- Byte `k` of the word `x`. -/
def wordByte (x : BitVec 64) (k : Nat) : Nat := x.toNat / 256 ^ k % 256

def ib (f : Nat → Int) (j : Nat) : UInt8 := UInt8.ofNat (intByte (f (j / 4)) (j % 4))

def wb (f : Nat → BitVec 64) (j : Nat) : UInt8 := UInt8.ofNat (wordByte (f (j / 8)) (j % 8))

theorem intByte_lt (x : Int) (k : Nat) : intByte x k < 256 := Nat.mod_lt _ (by decide)

theorem wordByte_lt (x : BitVec 64) (k : Nat) : wordByte x k < 256 := Nat.mod_lt _ (by decide)

theorem toNat_ofNat_lt {a : Nat} (h : a < 256) : (UInt8.ofNat a).toNat = a := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl
theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

/-! ## Loads -/

theorem ofBytes_ib (f : Nat → Int) (i : Nat) :
    Int.ofBytes ((List.range 4).map fun j => ib f (4 * i + j)) = f i % 2 ^ 32 := by
  have h : ∀ j < 4, (4 * i + j) / 4 = i ∧ (4 * i + j) % 4 = j := fun j hj => ⟨by omega, by omega⟩
  simp only [range4, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
    ib, (h 0 (by decide)).1, (h 0 (by decide)).2, (h 1 (by decide)).1, (h 1 (by decide)).2,
    (h 2 (by decide)).1, (h 2 (by decide)).2, (h 3 (by decide)).1, (h 3 (by decide)).2,
    UInt8.toNat_ofNat', intByte, Nat.mod_mod]
  have h0 : 0 ≤ f i % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h1 : f i % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  generalize f i % 2 ^ 32 = u at h0 h1
  have : (u.toNat : Int) = u := Int.toNat_of_nonneg h0
  generalize u.toNat = w at this
  subst this
  simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow]
  omega

theorem ofBytes_wb (f : Nat → BitVec 64) (i : Nat) :
    Int.ofBytes ((List.range 8).map fun j => wb f (8 * i + j)) = (f i).toNat := by
  have h : ∀ j < 8, (8 * i + j) / 8 = i ∧ (8 * i + j) % 8 = j := fun j hj => ⟨by omega, by omega⟩
  simp only [range8, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
    wb, (h 0 (by decide)).1, (h 0 (by decide)).2, (h 1 (by decide)).1, (h 1 (by decide)).2,
    (h 2 (by decide)).1, (h 2 (by decide)).2, (h 3 (by decide)).1, (h 3 (by decide)).2,
    (h 4 (by decide)).1, (h 4 (by decide)).2, (h 5 (by decide)).1, (h 5 (by decide)).2,
    (h 6 (by decide)).1, (h 6 (by decide)).2, (h 7 (by decide)).1, (h 7 (by decide)).2,
    UInt8.toNat_ofNat', wordByte, Nat.mod_mod]
  have := (f i).isLt
  generalize (f i).toNat = w at this
  simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow]
  omega

/-! ## Stores -/

theorem toBytes4 (x : Int) : Int.toBytes 4 x =
    [(x % 256).toNat.toUInt8, (x / 256 % 256).toNat.toUInt8, (x / 256 / 256 % 256).toNat.toUInt8,
      (x / 256 / 256 / 256 % 256).toNat.toUInt8] := by
  simp [Int.toBytes, Int.take]

theorem toBytes8 (x : Int) : Int.toBytes 8 x =
    [(x % 256).toNat.toUInt8, (x / 256 % 256).toNat.toUInt8, (x / 256 / 256 % 256).toNat.toUInt8,
      (x / 256 / 256 / 256 % 256).toNat.toUInt8, (x / 256 / 256 / 256 / 256 % 256).toNat.toUInt8,
      (x / 256 / 256 / 256 / 256 / 256 % 256).toNat.toUInt8,
      (x / 256 / 256 / 256 / 256 / 256 / 256 % 256).toNat.toUInt8,
      (x / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256).toNat.toUInt8] := by
  simp [Int.toBytes, Int.take]

theorem toUInt8_eq (a : Nat) : a.toUInt8 = UInt8.ofNat a := rfl

/-- The bytes a 4-byte store of `BitVec.ofInt 32 x` writes. -/
theorem store4_byte (x : Int) (k : Nat) (hk : k < 4) :
    (Int.toBytes 4 (BitVec.ofInt 32 x).toInt)[k]! = UInt8.ofNat (intByte x k) := by
  rw [toBytes4, BitVec.toInt_ofInt]
  have hb : ∀ y : Int, y.bmod (2 ^ 32) = if y % 2 ^ 32 < 2 ^ 31 then y % 2 ^ 32 else y % 2 ^ 32 - 2 ^ 32 := by
    intro y; simp [Int.bmod]
  rw [hb x]
  have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h1 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  simp only [intByte]
  generalize x % 2 ^ 32 = u at h0 h1
  have : (u.toNat : Int) = u := Int.toNat_of_nonneg h0
  generalize u.toNat = w at this
  subst this
  apply UInt8.toNat_inj.mp
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    split <;> simp [UInt8.toNat_ofNat', toUInt8_eq] <;> omega

/-- The bytes an 8-byte store of `x` writes. -/
theorem store8_byte (x : BitVec 64) (k : Nat) (hk : k < 8) :
    (Int.toBytes 8 x.toInt)[k]! = UInt8.ofNat (wordByte x k) := by
  rw [toBytes8, BitVec.toInt_eq_toNat_bmod]
  have hb : ∀ y : Int, y.bmod (2 ^ 64) = if y % 2 ^ 64 < 2 ^ 63 then y % 2 ^ 64 else y % 2 ^ 64 - 2 ^ 64 := by
    intro y; simp [Int.bmod]
  rw [hb]
  have := x.isLt
  simp only [wordByte]
  generalize x.toNat = w at this
  apply UInt8.toNat_inj.mp
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    split <;> simp [UInt8.toNat_ofNat', toUInt8_eq] <;> omega

/-- A 4-byte store of element `i` of an `int` array. -/
theorem ib_store (f : Nat → Int) (i : Nat) (x : Int) :
    (fun j => if 4 * i ≤ j ∧ j < 4 * i + 4 then (Int.toBytes 4 (BitVec.ofInt 32 x).toInt)[j - 4 * i]!
      else ib f j) = ib (upd f i x) := by
  funext j
  split
  · rename_i h
    rw [store4_byte _ _ (by omega), ib, upd, if_pos (by omega)]
    congr 2; omega
  · rename_i h
    rw [ib, ib, upd, if_neg (by omega)]

/-- An 8-byte store of word `i` of a word array. -/
theorem wb_store (f : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    (fun j => if 8 * i ≤ j ∧ j < 8 * i + 8 then (Int.toBytes 8 x.toInt)[j - 8 * i]!
      else wb f j) = wb (upd f i x) := by
  funext j
  split
  · rename_i h
    rw [store8_byte _ _ (by omega), wb, upd, if_pos (by omega)]
    congr 2; omega
  · rename_i h
    rw [wb, wb, upd, if_neg (by omega)]

/-! ## The model's byte lists -/

theorem le_bytes4 (l : List Nat) (hl : l.length = 4) (hb : ∀ b ∈ l, b < 256) (k : Nat) (hk : k < 4) :
    le l / 256 ^ k % 256 = l.getD k 0 := by
  match l, hl with
  | [b0, b1, b2, b3], _ =>
    have := hb b0 (by simp); have := hb b1 (by simp); have := hb b2 (by simp); have := hb b3 (by simp)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [le] <;> omega

theorem le_lt4 (l : List Nat) (hl : l.length = 4) (hb : ∀ b ∈ l, b < 256) : le l < 2 ^ 32 := by
  match l, hl with
  | [b0, b1, b2, b3], _ =>
    have := hb b0 (by simp); have := hb b1 (by simp); have := hb b2 (by simp); have := hb b3 (by simp)
    simp [le]; omega

theorem le_bytes8 (l : List Nat) (hl : l.length = 8) (hb : ∀ b ∈ l, b < 256) (k : Nat) (hk : k < 8) :
    le l % 2 ^ 64 / 256 ^ k % 256 = l.getD k 0 := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have := hb b0 (by simp); have := hb b1 (by simp); have := hb b2 (by simp); have := hb b3 (by simp)
    have := hb b4 (by simp); have := hb b5 (by simp); have := hb b6 (by simp); have := hb b7 (by simp)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [le] <;> omega

theorem getD_take_drop (bs : List Nat) (o n k : Nat) (hk : k < n) :
    ((bs.drop o).take n).getD k 0 = bs.getD (o + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk, List.getElem?_drop]

theorem length_take_drop (bs : List Nat) (o n : Nat) (h : o + n ≤ bs.length) :
    ((bs.drop o).take n).length = n := by
  simp; omega

theorem mem_take_drop {bs : List Nat} {o n b : Nat} (h : b ∈ (bs.drop o).take n) : b ∈ bs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- Decoding and re-encoding an `int` reproduces its bytes. -/
theorem intByte_intAt (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (i k : Nat) (hi : 4 * i + 4 ≤ bs.length)
    (hk : k < 4) : intByte (intAt bs i) k = bs.getD (4 * i + k) 0 := by
  have hl := length_take_drop bs (4 * i) 4 hi
  have hb' : ∀ b ∈ (bs.drop (4 * i)).take 4, b < 256 := fun b h => hb b (mem_take_drop h)
  have key := le_bytes4 _ hl hb' k hk
  have lt := le_lt4 _ hl hb'
  rw [getD_take_drop _ _ _ _ hk] at key
  rw [← key, intByte, intAt]
  generalize le ((bs.drop (4 * i)).take 4) = u at lt ⊢
  congr 2
  split <;> omega

/-- Decoding and re-encoding a word reproduces its bytes. -/
theorem wordByte_wordAt (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (i k : Nat) (hi : 8 * i + 8 ≤ bs.length)
    (hk : k < 8) : wordByte (wordAt bs i) k = bs.getD (8 * i + k) 0 := by
  have hl := length_take_drop bs (8 * i) 8 hi
  have hb' : ∀ b ∈ (bs.drop (8 * i)).take 8, b < 256 := fun b h => hb b (mem_take_drop h)
  have key := le_bytes8 _ hl hb' k hk
  rw [getD_take_drop _ _ _ _ hk] at key
  rw [← key, wordByte, wordAt, BitVec.toNat_ofNat]

theorem getD_flatMap_const (f : Nat → List Nat) (w len j : Nat) (hf : ∀ i, (f i).length = w)
    (hj : j < w * len) (hw : 0 < w) :
    ((List.range len).flatMap f).getD j 0 = (f (j / w)).getD (j % w) 0 := by
  induction len generalizing j with
  | zero => simp at hj
  | succ len ih =>
    rw [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD, List.getElem?_append]
    have hlen : ((List.range len).flatMap f).length = w * len := by
      simp only [List.length_flatMap, hf]
      clear ih hj
      induction len with
      | zero => rfl
      | succ len ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.mul_succ]
    split
    · rename_i h
      rw [← List.getD_eq_getElem?_getD, ih j (by omega)]
    · rename_i h
      rw [hlen] at h ⊢
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← List.getD_eq_getElem?_getD]
      have e1 : j / w = len := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        · rw [Nat.mul_comm]; exact hj
      have e2 : j % w = j - w * len := by
        rw [Nat.mod_eq_sub_mul_div, e1, Nat.mul_comm]
      rw [e1, e2]

theorem ints_getD (f : Nat → Int) (len j : Nat) (hj : j < 4 * len) :
    (ints f len).getD j 0 = intByte (f (j / 4)) (j % 4) := by
  unfold ints
  rw [getD_flatMap_const _ 4 len j (by intro i; simp [intBytes, leBytes]) hj (by decide)]
  simp only [intBytes, leBytes, intByte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by decide))]
  rfl

theorem words_getD (f : Nat → BitVec 64) (len j : Nat) (hj : j < 8 * len) :
    (words f len).getD j 0 = wordByte (f (j / 8)) (j % 8) := by
  unfold words
  rw [getD_flatMap_const _ 8 len j (by intro i; simp [leBytes]) hj (by decide)]
  simp only [leBytes, wordByte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by decide))]
  rfl

end NautyVerified.Hybrid.CellsAsm
