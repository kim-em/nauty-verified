import NautyVerified.Proofs.RefineCore.Model

/-!
# Encoding the cut contents

Storing an array cut through bytes stores the same bytes: `ints (cutI n f) n = ints f n`
and `words (cutW m f) m = words f m`. With `Cut.lean` (decoding the encoding gives the cut
contents) this makes "the regions of memory are `encode P s`" survive the cuts of
`RefineCore.trivial` and `RefineCore.nontrivial`.
-/

namespace NautyVerified.RefineCore

open NautyVerified.RefineCells (intBytes ints words)

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem wrap32_emod (v : Int) : wrap32 v % 2 ^ 32 = v % 2 ^ 32 := by
  simp only [wrap32]
  have h0 : 0 ≤ v % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h1 : v % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  split
  · exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)
  · rw [Int.sub_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_self, Int.sub_zero,
      Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem intBytes_wrap32 (v : Int) : intBytes (wrap32 v) = intBytes v := by
  simp only [intBytes, wrap32_emod]

theorem ints_cutI (n : Nat) (f : Nat → Int) : ints (cutI n f) n = ints f n := by
  simp only [ints]
  refine flatMap_congr' fun i hi => ?_
  have : i < n := List.mem_range.mp hi
  simp only [cutI, if_pos this, intBytes_wrap32]

theorem words_cutW (m : Nat) (f : Nat → BitVec 64) : words (cutW m f) m = words f m := by
  simp only [words]
  refine flatMap_congr' fun k hk => ?_
  have : k < m := List.mem_range.mp hk
  simp only [cutW, if_pos this]

/-- Pointwise versions: arrays agreeing below their length store the same bytes. -/
theorem ints_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) : ints f n = ints g n := by
  simp only [ints]
  exact flatMap_congr' fun i hi => by rw [h i (List.mem_range.mp hi)]

theorem words_congr {m : Nat} {f g : Nat → BitVec 64} (h : ∀ k < m, f k = g k) :
    words f m = words g m := by
  simp only [words]
  exact flatMap_congr' fun k hk => by rw [h k (List.mem_range.mp hk)]

end NautyVerified.RefineCore
