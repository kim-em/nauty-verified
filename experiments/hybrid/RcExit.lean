import RcLoop

/-!
# The exit: `.Lend` (238) to `ret` with the model's final contents

`rc_final`: from the main loop's invariant for the model's final loop state `sf` (with
`0 ≤ *numcells`), the routine returns with `CLEANUP(MASH(longcode, *numcells))` and a memory
that holds the written regions of `RefineCore.encode` (`holds_written`: the images of the new
contents, and the entry bytes everywhere else). The scratch reads zero (`scratch_zero_byte`),
the return slot its entry bytes (`slot_restore`), the graph its entry bytes (never written).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words mash)
set_option linter.deprecated false

/-! ## Images and views -/

/-- An image, read at an address inside its shape. -/
theorem img_at {m : DataMem} {x : BitVec 64 × Nat} {bs : List Nat} (h : Img m x bs) {a : BitVec 64}
    (ha : Inside x.1 x.2 a) : m[a]? = some (UInt8.ofNat (bs.getD (a - x.1).toNat 0)) := by
  have := h _ ha
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show x.1 + (a - x.1) = a by bv_omega] at this

/-- A memory holds the written regions when it holds the images of the new contents and
    reads `orig` outside every region. -/
theorem holds_written {u : DataMem} {R : List Region} {outs : List (List Nat)} {orig : BitVec 64 → Option UInt8}
    (hp : R.Pairwise Apart) (hl : outs.length = R.length)
    (himg : ∀ k (hk : k < R.length) (ho : k < outs.length), Img u (R[k].1, R[k].2.1) outs[k])
    (hout : ∀ a, (∀ r ∈ R, ¬ Inside r.1 r.2.1 a) → u[a]? = orig a) :
    Holds u (view (written R outs) orig) := by
  intro a
  by_cases h : ∃ k, ∃ hk : k < R.length, Inside R[k].1 R[k].2.1 a
  · obtain ⟨k, hk, hin⟩ := h
    have hkW : k < (written R outs).length := by simp [written]; omega
    have e : (written R outs)[k] = (R[k].1, R[k].2.1, fun j => UInt8.ofNat (outs[k].getD j 0)) := by
      simp [written]
    rw [view_inside (written_apart _ _ hp) hkW (by rw [e]; exact hin), e]
    exact img_at (himg k hk (by omega)) hin
  · rw [view_outside]
    · refine hout a fun r hr hin => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      exact h ⟨k, hk, hin⟩
    · intro r hr hin
      obtain ⟨r', hr', e1, e2⟩ := mem_written hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
      exact h ⟨k, hk, by rw [← e1, ← e2]; exact hin⟩

/-- The entry bytes of a region the memory holds, as an image of `regionBytes`. -/
theorem img_region {m : DataMem} {R : List Region} {d} (hm : Holds m (view R d)) (hp : R.Pairwise Apart)
    {k : Nat} (hk : k < R.length) (hL : R[k].2.1 ≤ 2 ^ 64) : Img m (R[k].1, R[k].2.1) (regionBytes R[k]) := by
  intro j hj
  rw [hm, view_inside hp hk (inside_ofNat _ _ _ hj hL), regionBytes_getD' _ hj]
  rw [show R[k].1 + BitVec.ofNat 64 j - R[k].1 = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  simp

/-! ## The zeroed scratch -/

/-- `n` word stores of zero from `A + 88`. -/
def zf (m : DataMem) (A : BitVec 64) : Nat → DataMem
  | 0 => m
  | k + 1 => Mem.storeInt (zf m A k) (A + BitVec.ofNat 64 (88 + 8 * k)) 8 0

theorem scratchZero_zf (m : DataMem) (A : BitVec 64) : scratchZero m A = zf m A 41 := by
  unfold scratchZero zCMem zBMem zAMem
  rfl

theorem toBytes8_zero (i : Nat) (hi : i < 8) : (Int.toBytes 8 0)[i]! = 0 := by
  rw [toBytes8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem zf_byte (m : DataMem) (A : BitVec 64) :
    ∀ k t, t < 8 * k → k ≤ 41 → (zf m A k)[A + BitVec.ofNat 64 (88 + t)]? = some 0 := by
  intro k
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht hk
    rw [zf, getElem?_storeInt _ _ _ _ _ (by decide)]
    have e : (A + BitVec.ofNat 64 (88 + t) - (A + BitVec.ofNat 64 (88 + 8 * k))).toNat =
        (88 + t + (2 ^ 64 - (88 + 8 * k))) % 2 ^ 64 := by
      rw [show A + BitVec.ofNat 64 (88 + t) - (A + BitVec.ofNat 64 (88 + 8 * k)) =
        BitVec.ofNat 64 (88 + t) - BitVec.ofNat 64 (88 + 8 * k) by bv_omega, BitVec.toNat_sub,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 88 + t < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 88 + 8 * k < 2 ^ 64 by omega)]
      omega
    rw [e]
    by_cases h : 8 * k ≤ t
    · rw [if_pos (by omega), toBytes8_zero _ (by omega)]
    · rw [if_neg (by omega)]; exact ih t (by omega) (by omega)

/-- The scratch reads zero after `scratchZero`. -/
theorem scratch_zero_byte (m : DataMem) (A : BitVec 64) (j : Nat) (hj : j < 328) :
    (scratchZero m A)[A + 88#64 + BitVec.ofNat 64 j]? = some 0 := by
  rw [add_ofNat_ofNat, scratchZero_zf]
  exact zf_byte m A 41 j (by omega) (by omega)

/-! ## The return slot -/

theorem ofBytes_nonneg : ∀ bs : List UInt8, 0 ≤ Int.ofBytes bs
  | [] => by simp [Int.ofBytes]
  | b :: bs => by
    have := ofBytes_nonneg bs
    simp only [Int.ofBytes, List.foldr_cons] at this ⊢
    omega

theorem ofBytes_byte : ∀ (bs : List UInt8) (k : Nat), k < bs.length →
    Int.ofBytes bs / 256 ^ k % 256 = ((bs[k]!).toNat : Int)
  | [], k, h => by simp at h
  | b :: bs, 0, _ => by
    have := b.toNat_lt
    simp only [Int.ofBytes, List.foldr_cons, Int.pow_zero, Int.ediv_one, List.getElem!_cons_zero]
    omega
  | b :: bs, k + 1, h => by
    have ih := ofBytes_byte bs k (by simpa using h)
    have hb := b.toNat_lt
    have h0 := ofBytes_nonneg bs
    simp only [Int.ofBytes, List.foldr_cons, List.getElem!_cons_succ] at ih h0 ⊢
    rw [show (256 : Int) ^ (k + 1) = 256 * 256 ^ k by rw [Int.pow_succ, Int.mul_comm]]
    rw [show ∀ x : Int, x / (256 * 256 ^ k) = x / 256 / 256 ^ k from fun x => by rw [Int.ediv_ediv]; simp]
    rw [show (List.foldr (fun b acc => acc * 256 + (b.toNat : Int)) 0 bs * 256 + (b.toNat : Int)) / 256 =
      List.foldr (fun b acc => acc * 256 + (b.toNat : Int)) 0 bs by omega]
    exact ih

/-- A store of the word a load just read puts the same bytes back. -/
theorem slot_restore {m m' : DataMem} {a : BitVec 64} {x : BitVec 64}
    (h : Mem.loadInt m a 8 = some (x.toNat : Int)) (j : Nat) (hj : j < 8) :
    (Mem.storeInt m' a 8 x.toInt)[a + BitVec.ofNat 64 j]? = m[a + BitVec.ofNat 64 j]? := by
  have hmap := (mapped_iff m a 8).mp (by rw [h]; rfl)
  have hf : ∀ i < 8, m[a + BitVec.ofNat 64 i]? = some ((m[a + BitVec.ofNat 64 i]?).getD 0) := by
    intro i hi
    have := hmap i hi
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at this
    cases e : m[a + BitVec.ofNat 64 i]? with
    | none => rw [e] at this; cases this
    | some v => rfl
  have hl := loadInt_of_bytes m a 8 _ hf
  rw [h] at hl
  simp only [Option.some.injEq] at hl
  rw [getElem?_storeInt _ _ _ _ _ (by decide),
    show a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), if_pos hj, store8_byte _ _ hj, hf j hj]
  congr 1
  have hb := ofBytes_byte ((List.range 8).map fun i => (m[a + BitVec.ofNat 64 i]?).getD 0) j (by simp; omega)
  rw [← hl] at hb
  have e : ((List.range 8).map fun i => (m[a + BitVec.ofNat 64 i]?).getD 0)[j]! = (m[a + BitVec.ofNat 64 j]?).getD 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
  rw [e] at hb
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', wordByte]
  have : ((x.toNat / 256 ^ j % 256 : Nat) : Int) = ((m[a + BitVec.ofNat 64 j]?.getD 0).toNat : Int) := by
    rw [← hb, Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]; rfl
  have hlt := (m[a + BitVec.ofNat 64 j]?.getD 0).toNat_lt
  omega

end NautyVerified.Hybrid.RcAsm
