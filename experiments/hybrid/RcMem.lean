import RcStep

/-!
# Memory facts for `refine_core`

Stores keep every mapped address mapped (`mapped_store`); loads and stores apart from an
8-byte store (`load_store_apart`, `mapped_store`); a load of the bytes just stored
(`load_store_self`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

private theorem mapM_isSome (xs : List (Option UInt8)) :
    (xs.mapM id).isSome ↔ ∀ x ∈ xs, x.isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> cases e : xs.mapM id <;> simp_all [List.mapM_cons]

theorem mapped_iff (m : DataMem) (a : BitVec 64) (n : Nat) :
    (Mem.loadInt m a n).isSome ↔ ∀ j < n, a + .ofNat 64 j ∈ m := by
  unfold Mem.loadInt Mem.loadBytes
  rw [Option.isSome_map, mapM_isSome]
  simp [Std.ExtHashMap.get?_eq_getElem?]

/-- A store keeps every mapped load mapped. -/
theorem mapped_store {m : DataMem} {a : BitVec 64} {n : Nat} (h : (Mem.loadInt m a n).isSome)
    (b : BitVec 64) (k : Nat) (v : Int) : (Mem.loadInt (Mem.storeInt m b k v) a n).isSome := by
  apply (mapped_iff ..).mpr
  intro j hj
  apply Std.ExtHashMap.mem_union_of_left
  exact (mapped_iff ..).mp h j hj

/-- An 8-byte store reads back as the stored word. -/
theorem load_store_self (m : DataMem) (a x : BitVec 64) :
    Mem.loadInt (Mem.storeInt m a 8 x.toInt) a 8 = some (x.toNat : Int) := by
  rw [loadInt_of_bytes _ _ _ (fun j => (Int.toBytes 8 x.toInt)[j]!)]
  · have hl : (List.range 8).map (fun j => (Int.toBytes 8 x.toInt)[j]!) = Int.toBytes 8 x.toInt := by
      apply List.ext_getElem
      · simp [Int.toBytes_length]
      · intro i h1 h2
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [hl, ofBytes_toBytes]
    simp only [Option.some.injEq]
    show x.toInt % 2 ^ 64 = x.toNat
    rw [BitVec.toInt_eq_toNat_cond]
    have := x.isLt
    split <;> omega
  · intro j hj
    rw [getElem?_storeInt _ _ _ _ _ (by decide)]
    have : (a + BitVec.ofNat 64 j - a).toNat = j := by
      rw [show a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [this, if_pos hj]

/-- A load that misses a `k`-byte store. -/
theorem load_store_apart (m : DataMem) (a b : BitVec 64) (v : Int) (k n : Nat) (hk : k ≤ 2 ^ 64)
    (h : ∀ j < n, k ≤ (b + BitVec.ofNat 64 j - a).toNat) :
    Mem.loadInt (Mem.storeInt m a k v) b n = Mem.loadInt m b n := by
  apply loadInt_congr
  intro j hj
  rw [getElem?_storeInt _ _ _ _ _ hk, if_neg (by have := h j hj; omega)]

/-- `load_store_apart` for a constant offset pair from one base: the load at `A + o`
    (`n` bytes) misses the store at `A + p` (`k` bytes). -/
theorem load_store_off (m : DataMem) (A : BitVec 64) (o p : Nat) (v : Int) (k n : Nat)
    (h : o + n ≤ p ∨ p + k ≤ o) (hp : p + k < 2 ^ 63) (ho : o + n < 2 ^ 63) :
    Mem.loadInt (Mem.storeInt m (A + BitVec.ofNat 64 p) k v) (A + BitVec.ofNat 64 o) n =
      Mem.loadInt m (A + BitVec.ofNat 64 o) n := by
  apply load_store_apart _ _ _ _ _ _ (by omega)
  intro j hj
  have : A + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (A + BitVec.ofNat 64 p) =
      BitVec.ofNat 64 (o + j + (2 ^ 64 - p)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [this, BitVec.toNat_ofNat]
  omega

/-- A mapped load maps every load inside it. -/
theorem mapped_sub {m : DataMem} {A : BitVec 64} {lo N : Nat} (h : (Mem.loadInt m (A + BitVec.ofNat 64 lo) N).isSome)
    (x : BitVec 64) (k : Nat) (hx : lo ≤ x.toNat ∧ x.toNat + k ≤ lo + N) (hN : lo + N < 2 ^ 64) :
    (Mem.loadInt m (A + x) k).isSome := by
  apply (mapped_iff ..).mpr
  intro j hj
  have := (mapped_iff ..).mp h (x.toNat - lo + j) (by omega)
  have e : A + BitVec.ofNat 64 lo + BitVec.ofNat 64 (x.toNat - lo + j) = A + x + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    rw [Nat.mod_eq_of_lt (show lo < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x.toNat - lo + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
    omega
  rwa [e] at this

/-- A load through stores into the scratch of a mapped block `[A + lo, A + lo + N)`. -/
macro "kmapped " h:term : tactic =>
  `(tactic| ((repeat apply mapped_store) <;> exact mapped_sub $h _ _ (by decide) (by decide)))

end NautyVerified.Hybrid.RcAsm

namespace NautyVerified.Hybrid.RcAsm

/-- `load_store_off` with the offsets as bit vectors (as `kstep` leaves them). -/
theorem load_store_off' (m : DataMem) (A x y : BitVec 64) (v : Int) (k n : Nat)
    (h : x.toNat + n ≤ y.toNat ∨ y.toNat + k ≤ x.toNat) (hy : y.toNat + k < 2 ^ 63) (hx : x.toNat + n < 2 ^ 63) :
    Mem.loadInt (Mem.storeInt m (A + y) k v) (A + x) n = Mem.loadInt m (A + x) n := by
  have e1 := load_store_off m A x.toNat y.toNat v k n h hy hx
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using e1

/-- A load from the struct's fields `[A, A + 88)` misses a store into the scratch. -/
theorem load_store_hi (m : DataMem) (A o y : BitVec 64) (v : Int) (k n : Nat) (hk : o.toNat + n ≤ 88)
    (hy : 88 ≤ y.toNat ∧ y.toNat + k ≤ 416) :
    Mem.loadInt (Mem.storeInt m (A + y) k v) (A + o) n = Mem.loadInt m (A + o) n :=
  load_store_off' m A o y v k n (by omega) (by omega) (by omega)

end NautyVerified.Hybrid.RcAsm
