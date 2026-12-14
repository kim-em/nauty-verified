import RcTails
import NautyVerified.Proofs.RefineCore.Cut

/-!
# Region images of `int` and word arrays

`Img m (b, 4n) (ints f n)` and `Img m (b, 8n) (words f n)` hold the arrays byte by byte
(`ib`, `wb`). Loads of an entry read its 32-bit pattern or its word (`load_ints`,
`load_words`); a word store replaces that entry (`img_store_word`); `EMPTYSET` zeroes the words
(`img_ezMem`). The model's cut arrays have the same images as the arrays (`ints_cutI`,
`words_cutW`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words upd)
open NautyVerified.Proofs.RefineCells (length_ints length_words)
set_option linter.deprecated false

theorem img_ints_byte {m : DataMem} {b : BitVec 64} {f : Nat → Int} {n w : Nat} (h : Img m (b, w) (ints f n))
    {j : Nat} (hj : j < w) (hjn : j < 4 * n) : m[b + BitVec.ofNat 64 j]? = some (ib f j) := by
  rw [h j hj, ints_getD f n j hjn]; rfl

theorem img_words_byte {m : DataMem} {b : BitVec 64} {f : Nat → BitVec 64} {n w : Nat} (h : Img m (b, w) (words f n))
    {j : Nat} (hj : j < w) (hjn : j < 8 * n) : m[b + BitVec.ofNat 64 j]? = some (wb f j) := by
  rw [h j hj, words_getD f n j hjn]; rfl

theorem toNat_ofInt32_eq (x : Int) : (((BitVec.ofInt 32 x).toNat : Nat) : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]
  have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  rw [show (((2 ^ 32 : Nat)) : Int) = 2 ^ 32 from rfl]; exact Int.toNat_of_nonneg h0

/-- Entry `i` of an `int` image loads as its 32-bit pattern. -/
theorem load_ints {m : DataMem} {b : BitVec 64} {f : Nat → Int} {n w : Nat} (h : Img m (b, w) (ints f n))
    (hw : 4 * n ≤ w) {i : Nat} (hi : i < n) :
    Mem.loadInt m (b + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (f i)).toNat : Int) := by
  rw [loadInt_of_bytes _ _ _ (fun j => ib f (4 * i + j)) (fun j hj => by
    rw [add_ofNat_ofNat]; exact img_ints_byte h (by omega) (by omega)), ofBytes_ib, toNat_ofInt32_eq]

/-- Word `i` of a word image loads as the word. -/
theorem load_words {m : DataMem} {b : BitVec 64} {f : Nat → BitVec 64} {n w : Nat} (h : Img m (b, w) (words f n))
    (hw : 8 * n ≤ w) {i : Nat} (hi : i < n) :
    Mem.loadInt m (b + BitVec.ofNat 64 (8 * i)) 8 = some ((f i).toNat : Int) := by
  rw [loadInt_of_bytes _ _ _ (fun j => wb f (8 * i + j)) (fun j hj => by
    rw [add_ofNat_ofNat]; exact img_words_byte h (by omega) (by omega)), ofBytes_wb]

/-- A byte of a store at offset `o` of `b`, read at offset `j`. -/
theorem store_byte_off (m : DataMem) (b : BitVec 64) (o k j : Nat) (v : Int) (hk : k ≤ 8) (hj : j < 2 ^ 63)
    (ho : o < 2 ^ 63) :
    (Mem.storeInt m (b + BitVec.ofNat 64 o) k v)[b + BitVec.ofNat 64 j]? =
      if o ≤ j ∧ j < o + k then some ((Int.toBytes k v)[j - o]!) else m[b + BitVec.ofNat 64 j]? := by
  rw [getElem?_storeInt _ _ _ _ _ (by omega), offset_shift _ _ _ (by omega),
    show b + BitVec.ofNat 64 j - b = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  by_cases h1 : o ≤ j
  · rw [show (j + (2 ^ 64 - o)) % 2 ^ 64 = j - o by omega]
    by_cases h2 : j < o + k
    · rw [if_pos (by omega), if_pos ⟨h1, h2⟩]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [show (j + (2 ^ 64 - o)) % 2 ^ 64 = j + (2 ^ 64 - o) by omega, if_neg (by omega), if_neg (by omega)]

/-- A store of word `i` into a word image. -/
theorem img_store_word {m : DataMem} {b : BitVec 64} {f : Nat → BitVec 64} {n : Nat}
    (h : Img m (b, 8 * n) (words f n)) (hn : 8 * n < 2 ^ 63) {i : Nat} (hi : i < n) (x : BitVec 64) :
    Img (Mem.storeInt m (b + BitVec.ofNat 64 (8 * i)) 8 x.toInt) (b, 8 * n) (words (upd f i x) n) := by
  intro j hj
  rw [store_byte_off _ _ _ _ _ _ (by decide) (by omega) (by omega), words_getD _ n j hj]
  have e := congrFun (wb_store f i x) j
  try simp only at e
  split
  · rename_i hc; rw [if_pos hc] at e; rw [e]; rfl
  · rename_i hc; rw [if_neg hc] at e; rw [img_words_byte h hj hj, e]; rfl

/-- `EMPTYSET` from word `j`, `k` words. -/
theorem img_ezMem {b : BitVec 64} {n : Nat} (hn : 8 * n < 2 ^ 63) :
    ∀ (k j : Nat) (mem : DataMem) (f : Nat → BitVec 64), j + k ≤ n → Img mem (b, 8 * n) (words f n) →
      Img (ezMem mem b j k) (b, 8 * n) (words (fun i => if j ≤ i ∧ i < j + k then 0 else f i) n) := by
  intro k
  induction k with
  | zero =>
    intro j mem f _ h
    rw [ezMem_zero]
    have e : (fun i => if j ≤ i ∧ i < j + 0 then (0 : BitVec 64) else f i) = f := by
      funext i; rw [if_neg (by omega)]
    rw [e]; exact h
  | succ k ih =>
    intro j mem f hjk h
    rw [ezMem_succ]
    have h1 := img_store_word h hn (i := j) (by omega) 0#64
    have := ih (j + 1) _ _ (by omega) h1
    have e : (fun i => if j ≤ i ∧ i < j + (k + 1) then (0 : BitVec 64) else f i) =
        (fun i => if j + 1 ≤ i ∧ i < j + 1 + k then 0 else upd f j 0#64 i) := by
      funext i
      simp only [upd]
      by_cases hij : i = j
      · subst hij; rw [if_pos (by omega), if_neg (by omega), if_pos rfl]; rfl
      · by_cases h2 : j + 1 ≤ i ∧ i < j + 1 + k
        · rw [if_pos (by omega), if_pos h2]
        · rw [if_neg (by omega), if_neg h2, if_neg hij]
    rw [e]; exact this

/-! ## The model's cut arrays -/

theorem intBytes_wrap32 (v : Int) : intBytes (NautyVerified.RefineCore.wrap32 v) = intBytes v := by
  unfold intBytes NautyVerified.RefineCore.wrap32
  congr 2
  dsimp only
  split <;> omega

theorem ints_cutI (f : Nat → Int) (n : Nat) : ints (NautyVerified.RefineCore.cutI n f) n = ints f n := by
  unfold ints
  show List.flatten (List.map _ _) = List.flatten (List.map _ _)
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [NautyVerified.RefineCore.cutI, if_pos hi, intBytes_wrap32]

theorem words_cutW (f : Nat → BitVec 64) (n : Nat) : words (NautyVerified.RefineCore.cutW n f) n = words f n := by
  unfold words
  show List.flatten (List.map _ _) = List.flatten (List.map _ _)
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [NautyVerified.RefineCore.cutW, if_pos hi]

theorem normI_eq_cutI (f : Nat → Int) (n : Nat) : normI f n = NautyVerified.RefineCore.cutI n f := rfl

theorem wrapI_eq_wrap32 (x : Int) : wrapI x = NautyVerified.RefineCore.wrap32 x := rfl

theorem cutW_eq (f : Nat → BitVec 64) (n : Nat) : cutW f n = NautyVerified.RefineCore.cutW n f := rfl

end NautyVerified.Hybrid.RcAsm
