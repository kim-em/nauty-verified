import Kraken.Mem

/-!
# Native memory as a view of regions

A `Region` is a base address, a byte length and the bytes it holds. `view rs d`
is the memory that holds the bytes of the first region of `rs` containing an
address and `d` elsewhere. Region membership is modular (`(a - b).toNat < L`), so
no region needs to avoid wrapping around `2^64`. A store inside one region of a
pairwise separated list changes only that region's bytes, and a load inside one
region reads its bytes.
-/

namespace NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false

abbrev Region := BitVec 64 × Nat × (Nat → UInt8)

/-- `a` lies in the `L` bytes from `b`. -/
def Inside (b : BitVec 64) (L : Nat) (a : BitVec 64) : Prop := (a - b).toNat < L

instance (b : BitVec 64) (L : Nat) (a : BitVec 64) : Decidable (Inside b L a) :=
  inferInstanceAs (Decidable ((a - b).toNat < L))

def view : List Region → (BitVec 64 → Option UInt8) → BitVec 64 → Option UInt8
  | [], d, a => d a
  | (b, L, f) :: rs, d, a => if (a - b).toNat < L then some (f (a - b).toNat) else view rs d a

/-- Two regions share no address. -/
def Apart (r₁ r₂ : Region) : Prop := ∀ a, Inside r₁.1 r₁.2.1 a → ¬ Inside r₂.1 r₂.2.1 a

/-- A memory realizes a view. -/
def Holds (m : DataMem) (v : BitVec 64 → Option UInt8) : Prop := ∀ a, m[a]? = v a

theorem view_outside {rs : List Region} {d a} (h : ∀ r ∈ rs, ¬ Inside r.1 r.2.1 a) :
    view rs d a = d a := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨b, L, f⟩ := r
    have h0 := h _ List.mem_cons_self
    simp only [Inside] at h0
    simp only [view, h0, ↓reduceIte]
    exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem view_inside {rs : List Region} (hp : rs.Pairwise Apart) {k : Nat} (hk : k < rs.length)
    {d a} (ha : Inside rs[k].1 rs[k].2.1 a) :
    view rs d a = some (rs[k].2.2 (a - rs[k].1).toNat) := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨b, L, f⟩ := r
    rw [List.pairwise_cons] at hp
    cases k with
    | zero =>
      simp only [Inside, List.getElem_cons_zero] at ha
      simp only [view, List.getElem_cons_zero, if_pos ha]
    | succ k =>
      have hk' : k < rs.length := by simpa using hk
      have hn : ¬ (a - b).toNat < L := fun h =>
        hp.1 _ (List.getElem_mem hk') a h (by simpa using ha)
      simp only [view, hn, ↓reduceIte, List.getElem_cons_succ]
      exact ih hp.2 hk' (by simpa using ha)

/-- Replacing the bytes of one region, keeping its base and length. -/
theorem view_set_outside {rs : List Region} {k : Nat} (hk : k < rs.length) (f : Nat → UInt8)
    {d a} (ha : ¬ Inside rs[k].1 rs[k].2.1 a) :
    view (rs.set k (rs[k].1, rs[k].2.1, f)) d a = view rs d a := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨b, L, g⟩ := r
    cases k with
    | zero =>
      simp only [Inside, List.getElem_cons_zero] at ha
      simp only [List.getElem_cons_zero, List.set_cons_zero, view, if_neg ha]
    | succ k =>
      have hk' : k < rs.length := by simpa using hk
      simp only [List.set_cons_succ, view]
      split
      · rfl
      · exact ih hk' (by simpa using ha)

theorem view_set_inside {rs : List Region} (hp : rs.Pairwise Apart) {k : Nat} (hk : k < rs.length)
    (f : Nat → UInt8) {d a} (ha : Inside rs[k].1 rs[k].2.1 a) :
    view (rs.set k (rs[k].1, rs[k].2.1, f)) d a = some (f (a - rs[k].1).toNat) := by
  have hp' : (rs.set k (rs[k].1, rs[k].2.1, f)).Pairwise Apart := by
    rw [List.pairwise_iff_getElem] at hp ⊢
    intro i j hi hj hij
    simp only [List.length_set] at hi hj
    have := hp i j hi hj hij
    simp only [List.getElem_set]
    split <;> split <;> subst_vars <;> simp_all [Apart]
  have := view_inside hp' (k := k) (by simpa using hk) (d := d) (a := a) (by simpa using ha)
  simpa using this

/-! ## Stores and loads -/

theorem getElem?_storeInt (m : DataMem) (addr : BitVec 64) (n : Nat) (v : Int) (k : BitVec 64)
    (hn : n ≤ 2 ^ 64) :
    (Mem.storeInt m addr n v)[k]? =
      if (k - addr).toNat < n then some ((Int.toBytes n v)[(k - addr).toNat]!) else m[k]? := by
  unfold Mem.storeInt Mem.storeBytes
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by
    rw [Int.toBytes_length]; exact hn)]
  split
  · rename_i h
    have h' : (k - addr).toNat < (Int.toBytes n v).length := by rw [Int.toBytes_length]; exact h
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some,
      Option.some_or]
  · rename_i h
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)]
    simp

theorem sub_add_ofNat (a b : BitVec 64) (o : Nat) :
    a - (b + BitVec.ofNat 64 o) = (a - b) - BitVec.ofNat 64 o := by
  bv_omega

/-- The offset of `a` from `b + o`, given the offset `j` of `a` from `b`. -/
theorem offset_shift (a b : BitVec 64) (o : Nat) (ho : o < 2 ^ 64) :
    (a - (b + BitVec.ofNat 64 o)).toNat = ((a - b).toNat + (2 ^ 64 - o)) % 2 ^ 64 := by
  rw [sub_add_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  omega

/-- A store of `n` bytes at offset `o` of region `k` replaces those bytes of the region. -/
theorem holds_store {m : DataMem} {rs : List Region} {d} (hm : Holds m (view rs d))
    (hp : rs.Pairwise Apart) {k : Nat} (hk : k < rs.length) {o n : Nat}
    (hon : o + n ≤ rs[k].2.1) (hL : rs[k].2.1 < 2 ^ 64) (v : Int) :
    Holds (Mem.storeInt m (rs[k].1 + BitVec.ofNat 64 o) n v)
      (view (rs.set k (rs[k].1, rs[k].2.1, fun j =>
        if o ≤ j ∧ j < o + n then (Int.toBytes n v)[j - o]! else rs[k].2.2 j)) d) := by
  intro a
  rw [getElem?_storeInt _ _ _ _ _ (by omega), offset_shift _ _ _ (by omega)]
  by_cases hin : Inside rs[k].1 rs[k].2.1 a
  · rw [view_set_inside hp hk _ hin]
    have hj := hin
    simp only [Inside] at hj
    by_cases hr : o ≤ (a - rs[k].1).toNat ∧ (a - rs[k].1).toNat < o + n
    · have e : ((a - rs[k].1).toNat + (2 ^ 64 - o)) % 2 ^ 64 = (a - rs[k].1).toNat - o := by
        omega
      rw [e, if_pos (show _ < n by omega), if_pos hr]
    · have e : ¬ ((a - rs[k].1).toNat + (2 ^ 64 - o)) % 2 ^ 64 < n := by omega
      rw [if_neg e, if_neg hr, hm a, view_inside hp hk hin]
  · rw [view_set_outside hk _ hin]
    have hj := hin
    simp only [Inside] at hj
    have hlt := (a - rs[k].1).isLt
    have e : ¬ ((a - rs[k].1).toNat + (2 ^ 64 - o)) % 2 ^ 64 < n := by omega
    rw [if_neg e, hm a]

theorem loadInt_of_bytes (m : DataMem) (a : BitVec 64) (n : Nat) (f : Nat → UInt8)
    (h : ∀ j < n, m[a + BitVec.ofNat 64 j]? = some (f j)) :
    Mem.loadInt m a n = some (Int.ofBytes ((List.range n).map f)) := by
  unfold Mem.loadInt Mem.loadBytes
  have : ((List.range n).map fun i => m.get? (a + BitVec.ofNat 64 i)) =
      ((List.range n).map f).map some := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simpa using h j (List.mem_range.mp hj)
  rw [this]
  have key : ∀ l : List UInt8, (l.map some).mapM id = some l := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [List.mapM_cons, ih]
  rw [key]
  rfl

theorem loadInt_congr (m m' : DataMem) (a : BitVec 64) (n : Nat)
    (h : ∀ j < n, m[a + BitVec.ofNat 64 j]? = m'[a + BitVec.ofNat 64 j]?) :
    Mem.loadInt m a n = Mem.loadInt m' a n := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro j hj
  simpa using h j (List.mem_range.mp hj)

/-- A load of `n` bytes at offset `o` of region `k` reads its bytes. -/
theorem load_region {m : DataMem} {rs : List Region} {d} (hm : Holds m (view rs d))
    (hp : rs.Pairwise Apart) {k : Nat} (hk : k < rs.length) {o n : Nat}
    (hon : o + n ≤ rs[k].2.1) (hL : rs[k].2.1 < 2 ^ 64) :
    Mem.loadInt m (rs[k].1 + BitVec.ofNat 64 o) n =
      some (Int.ofBytes ((List.range n).map fun j => rs[k].2.2 (o + j))) := by
  apply loadInt_of_bytes
  intro j hj
  rw [hm, view_inside hp hk]
  · congr
    rw [show rs[k].1 + BitVec.ofNat 64 o + BitVec.ofNat 64 j - rs[k].1 = BitVec.ofNat 64 (o + j) by
      rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [Inside]
    rw [show rs[k].1 + BitVec.ofNat 64 o + BitVec.ofNat 64 j - rs[k].1 = BitVec.ofNat 64 (o + j) by
      rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A load outside every region reads the default. -/
theorem load_outside {m : DataMem} {rs : List Region} {d : DataMem} (hm : Holds m (view rs (d[·]?)))
    {a : BitVec 64} {n : Nat} (h : ∀ j < n, ∀ r ∈ rs, ¬ Inside r.1 r.2.1 (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m a n = Mem.loadInt d a n := by
  apply loadInt_congr
  intro j hj
  rw [hm, view_outside (h j hj)]

/-- Regions with the same base and length that agree on their bytes. -/
def Same (r r' : Region) : Prop := r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ ∀ j < r.2.1, r.2.2 j = r'.2.2 j

def AllSame : List Region → List Region → Prop
  | [], [] => True
  | r :: rs, r' :: rs' => Same r r' ∧ AllSame rs rs'
  | _, _ => False

/-- Views agree when the regions have the same bases and lengths and agree on their bytes. -/
theorem view_congr : ∀ (rs rs' : List Region) (d : BitVec 64 → Option UInt8),
    AllSame rs rs' → ∀ a, view rs d a = view rs' d a
  | [], [], _, _, _ => rfl
  | (b, L, f) :: rs, (b', L', f') :: rs', d, ⟨⟨hb, hL, hf⟩, h⟩, a => by
    simp only at hb hL hf
    subst hb hL
    simp only [view]
    split
    · rename_i h'; rw [hf _ h']
    · exact view_congr rs rs' d h a

end NautyVerified.Hybrid.CellsAsm
