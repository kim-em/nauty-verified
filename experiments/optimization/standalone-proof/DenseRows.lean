import NontrivialReference

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

/-- The native word containing vertices 64*i through 64*i+63. -/
def denseRowWord (row i : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 (row >>> (64*i))).reverse

theorem denseRowWord_mem (s : VSet n) (v : Nat) :
    (denseRowWord s.toNat (v / 64)).getMsbD (v % 64) = s.mem v := by
  have b : v % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [denseRowWord, BitVec.getMsbD_reverse, BitVec.getLsbD_ofNat, b,
    decide_true, Bool.true_and, Nat.testBit_shiftRight]
  rw [show 64 * (v / 64) + v % 64 = v by omega, VSet.testBit_toNat]

/-- The word-pair list consumed by the machine uses the same encoding at
    every index, including the last partial word of either set. -/
theorem denseCountWords_index (row work k i : Nat) (hi : i < k) :
    (denseCountWords row work k)[i]? = some (denseRowWord row i, denseRowWord work i) := by
  induction k generalizing row work i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [denseCountWords, denseRowWord]
    | succ i =>
      rw [denseCountWords, List.getElem?_cons_succ, ih _ _ _ (by omega)]
      have next (v : Nat) : denseRowWord (v / 2^64) i = denseRowWord v (i+1) := by
        unfold denseRowWord
        rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add,
          show 64 + 64 * i = 64 * (i + 1) by omega]
      rw [next, next]

/-- A graph row stored in the native word order. -/
def DenseRowAt (mem : DataMem) (base : UInt64) (m : Nat) (row : VSet n) : Prop :=
  ∀ i < m, Mem.loadInt mem (base + UInt64.ofNat (8*i)).toBitVec 8 =
    some ((denseRowWord row.toNat i).toNat : Int)

private theorem pair_reads (mem : DataMem) (row work : UInt64)
    (pairs : List (BitVec 64 × BitVec 64))
    (reads : ∀ i a b, pairs[i]? = some (a,b) →
      Mem.loadInt mem (row + UInt64.ofNat (8*i)).toBitVec 8 = some (a.toNat : Int) ∧
      Mem.loadInt mem (work + UInt64.ofNat (8*i)).toBitVec 8 = some (b.toNat : Int)) :
    CountWordsAt mem row work pairs := by
  induction pairs generalizing row work with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨ra, rb⟩ := reads 0 a b rfl
    refine ⟨by simpa using ra, by simpa using rb, ih _ _ ?_⟩
    intro i a' b' h
    have next (p : UInt64) :
        p + UInt64.ofNat (8*(i+1)) = p + 8 + UInt64.ofNat (8*i) := by
      rw [show 8*(i+1) = 8 + 8*i by omega, UInt64.ofNat_add, UInt64.add_assoc]
      rfl
    simpa only [next] using reads (i+1) a' b' h

theorem countWords_of_rows (mem : DataMem) (rowPtr workPtr : UInt64) (m : Nat)
    (row work : VSet n) (r : DenseRowAt mem rowPtr m row) (w : DenseRowAt mem workPtr m work) :
    CountWordsAt mem rowPtr workPtr (denseCountWords row.toNat work.toNat m) := by
  apply pair_reads
  intro i a b h
  have bound : i < m := by
    apply Nat.lt_of_not_ge
    intro le
    have off : (denseCountWords row.toNat work.toNat m)[i]? = none :=
      List.getElem?_eq_none (by simpa only [denseCountWords_length] using le)
    rw [off] at h
    contradiction
  rw [denseCountWords_index _ _ _ _ bound] at h
  cases h
  exact ⟨r i bound, w i bound⟩

end NautyVerified.Standalone
