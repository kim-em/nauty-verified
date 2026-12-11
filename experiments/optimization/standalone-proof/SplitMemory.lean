import SplitMachine

namespace NautyVerified.Standalone

open Std

/-- The accessed bytes are disjoint, including in the presence of address wrapping. -/
def ByteDisjoint (a : BitVec 64) (m : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ i < m, ∀ j < n, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

theorem load_store_other (μ : DataMem) (a b : BitVec 64) (m n : Nat) (v : Int)
    (sep : ByteDisjoint a m b n) :
    Mem.loadInt (Mem.storeInt μ b n v) a m = Mem.loadInt μ a m := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have ni : a + BitVec.ofNat 64 i ∉ (Int.toBytes n v).At b := by
    rw [mem_At_iff]
    rintro ⟨j, hj, e⟩
    exact sep i (List.mem_range.mp hi) j (by simpa [Int.toBytes_length] using hj) e
  simp only [Mem.storeInt, Mem.storeBytes, ExtHashMap.union_eq, ExtHashMap.get?_eq_getElem?,
    ExtHashMap.getElem?_union_of_not_mem_right ni]

theorem load_store_same (μ : DataMem) (a : BitVec 64) (n : Nat) (v : Int) (hn : n ≤ 2^64)
    (hv : 0 ≤ v) (hfit : v < (2 : Int)^(8*n)) :
    Mem.loadInt (Mem.storeInt μ a n v) a n = some v := by
  unfold Mem.loadInt Mem.loadBytes
  have hm : (List.range n).map (fun i => (Mem.storeInt μ a n v).get? (a + BitVec.ofNat 64 i)) =
      (Int.toBytes n v).map some := by
    apply List.ext_getElem
    · simp [Int.toBytes_length]
    · intro i hi hj
      have ilt : i < n := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, Mem.storeInt, Mem.storeBytes, ExtHashMap.union_eq]
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_union]
      have h := get?_At_idx (Int.toBytes n v) a i (by omega) (by simpa [Int.toBytes_length])
      rw [ExtHashMap.get?_eq_getElem?, List.getElem?_eq_getElem (by simpa [Int.toBytes_length] using ilt)] at h
      rw [h]
      rfl
  rw [hm]
  have hm' (xs : List UInt8) : (xs.map some).mapM (m := Option) id = some xs := by
    induction xs <;> simp_all
  rw [hm']
  simp [ofBytes_toBytes, Int.take, Int.emod_eq_of_lt hv hfit]

def labelSlot (base : BitVec 64) (i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 i * 4#64

def LabelsAt (mem : DataMem) (base : BitVec 64) (lab : Array Nat) : Prop :=
  ∀ i < lab.size, Mem.loadInt mem (labelSlot base i) 4 = some (lab[i]! : Int)

def OutsideLabels (base : BitVec 64) (size : Nat) (addr : BitVec 64) (width : Nat) : Prop :=
  ∀ i < size, ByteDisjoint addr width (labelSlot base i) 4

private theorem storeLabel (mem : DataMem) (base : BitVec 64) (lab : Array Nat) (i v : Nat)
    (h : LabelsAt mem base lab) (hi : i < lab.size) (hv : v < 2^32)
    (sep : ∀ j < lab.size, j ≠ i → ByteDisjoint (labelSlot base j) 4 (labelSlot base i) 4) :
    LabelsAt (Mem.storeInt mem (labelSlot base i) 4 (v : Int)) base (lab.set! i v) := by
  intro j hj
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj
  by_cases eq : i = j
  · subst j
    rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega)]
    simp [Array.set!_eq_setIfInBounds, getElem!_def, hi]
  · rw [load_store_other _ _ _ _ _ _ (sep j hj (Ne.symm eq)), h j hj]
    simp [Array.set!_eq_setIfInBounds, getElem!_def, hi, hj, eq, Ne.symm eq]

theorem swapLabels (mem : DataMem) (base : BitVec 64) (lab : Array Nat) (i j : Nat)
    (h : LabelsAt mem base lab) (hi : i < lab.size) (hj : j < lab.size)
    (hvi : lab[i]! < 2^31) (hvj : lab[j]! < 2^31)
    (sep : ∀ k < lab.size, ∀ l < lab.size, k ≠ l →
      ByteDisjoint (labelSlot base k) 4 (labelSlot base l) 4) :
    let a := labelSlot base i
    let b := labelSlot base j
    let x := BitVec.ofNat 32 lab[i]!
    let y := BitVec.ofNat 32 lab[j]!
    (∃ old, Mem.loadInt (Mem.storeInt mem a 4 y.toInt) b 4 = some old) ∧
    LabelsAt (swapMemory mem a b x y) base ((lab.set! i lab[j]!).set! j lab[i]!) ∧
    (∀ a w, OutsideLabels base lab.size a w →
      Mem.loadInt (swapMemory mem (labelSlot base i) (labelSlot base j) x y) a w =
      Mem.loadInt mem a w) := by
  have value (v : Nat) (hv : v < 2^31) : (BitVec.ofNat 32 v).toInt = (v : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have first := storeLabel mem base lab i lab[j]! h hi (by omega) (fun k hk ne => sep k hk i hi ne)
  have js : j < (lab.set! i lab[j]!).size := by
    simpa [Array.set!_eq_setIfInBounds] using hj
  have second := storeLabel _ base (lab.set! i lab[j]!) j lab[i]! first js (by omega) (by
    intro k hk ne
    exact sep k (by simpa [Array.set!_eq_setIfInBounds] using hk) j hj ne)
  dsimp only
  unfold swapMemory
  rw [value _ hvi, value _ hvj]
  constructor
  · exact ⟨_, first j js⟩
  constructor
  · change LabelsAt (Mem.storeInt (Mem.storeInt mem (labelSlot base i) 4 (lab[j]! : Int))
      (labelSlot base j) 4 (lab[i]! : Int)) base _
    exact second
  · intro a w apart
    change Mem.loadInt (Mem.storeInt (Mem.storeInt mem (labelSlot base i) 4 (lab[j]! : Int))
      (labelSlot base j) 4 (lab[i]! : Int)) a w = _
    rw [load_store_other _ _ _ _ _ _ (apart j hj), load_store_other _ _ _ _ _ _ (apart i hi)]

end NautyVerified.Standalone
