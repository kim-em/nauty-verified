import RcCallImg
import CellsBytes

/-!
# The ends of a main-loop iteration: set-up, call, return to `.Lloop`

`triv_tail`: instructions 167 (a trivial splitting cell) to 106: `blk_triv`, `call refine_trivial`
on region images (`call_triv_img`), `blk_rt`. `cells_tail`: 217 to 106: `blk_cells`,
`call refine_cells` (`call_cells_img`), `blk_rc`. The callee's `hint` region (and `maxpos`) is
written by the set-up, so its image is computed (`img_store4`); the other regions' images are
the caller's. The new `hint` (`maxpos`) is read back from the callee's image (`load_img`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes le leBytes)
open NautyVerified.Proofs.RefineCells (intBytes_lt le_leBytes)
set_option linter.deprecated false

theorem uint8_toNat_ofNat {a : Nat} (h : a < 256) : (UInt8.ofNat a).toNat = a := by
  first
    | exact UInt8.toNat_ofNat_of_lt (by omega)
    | (simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h])
    | simp [Nat.mod_eq_of_lt h]

/-- A load of a whole image reads its little-endian value. -/
theorem load_img {m : DataMem} {b : BitVec 64} {w : Nat} {bs : List Nat} (h : Img m (b, w) bs)
    (hl : bs.length = w) (hb : ∀ x ∈ bs, x < 256) : Mem.loadInt m b w = some (le bs : Int) := by
  rw [loadInt_of_bytes _ _ _ (fun j => UInt8.ofNat (bs.getD j 0)) h, ← le_ofBytes']
  congr 3
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]
  exact uint8_toNat_ofNat (hb _ (List.getElem_mem h2))

theorem le_intBytes' (x : Int) : (le (intBytes x) : Int) = ((BitVec.ofInt 32 x).toNat : Int) := by
  unfold intBytes
  rw [le_leBytes 4 _ (by have := Int.emod_lt_of_pos x (show (0 : Int) < 2 ^ 32 by decide); omega),
    BitVec.toNat_ofInt]
  rfl

/-- An `int` image loads as its 32-bit pattern. -/
theorem load_img_int {m : DataMem} {b : BitVec 64} {x : Int} (h : Img m (b, 4) (intBytes x)) :
    Mem.loadInt m b 4 = some ((BitVec.ofInt 32 x).toNat : Int) := by
  rw [load_img h (by simp [intBytes, leBytes]) (intBytes_lt x), le_intBytes']

/-- The second half of an image. -/
theorem Img.drop {m : DataMem} {b : BitVec 64} {w v : Nat} {xs ys : List Nat} (h : Img m (b, w + v) (xs ++ ys))
    (hx : xs.length = w) : Img m (b + BitVec.ofNat 64 w, v) ys := by
  intro j hj
  have := h (w + j) (by simp; omega)
  rw [← add_ofNat_ofNat] at this
  rw [this]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show xs.length ≤ w + j by omega), hx,
    Nat.add_sub_cancel_left]

/-- The first half of an image. -/
theorem Img.take {m : DataMem} {b : BitVec 64} {w v : Nat} {xs ys : List Nat} (h : Img m (b, w + v) (xs ++ ys))
    (hx : xs.length = w) : Img m (b, w) xs := by
  intro j hj
  rw [h j (by simp; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < xs.length by omega)]

theorem intBytes_getD' (v : Int) {j : Nat} (hj : j < 4) :
    (intBytes v).getD j 0 = intByte v j := by
  simp [intBytes, leBytes, intByte, List.getD_eq_getElem?_getD, hj]

/-- A 4-byte store of an `int` is its image. -/
theorem img_store4 (m : DataMem) (b : BitVec 64) (x : Int) :
    Img (Mem.storeInt m b 4 (BitVec.ofInt 32 x).toInt) (b, 4) (intBytes x) := by
  intro j hj
  rw [getElem?_storeInt _ _ _ _ _ (by decide),
    show b + BitVec.ofNat 64 j - b = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by simp at hj; omega), if_pos hj, store4_byte x j hj, intBytes_getD' x hj]

theorem ofNat32_eq_ofInt (h : Nat) : BitVec.ofNat 32 h = BitVec.ofInt 32 (h : Int) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

end NautyVerified.Hybrid.RcAsm
