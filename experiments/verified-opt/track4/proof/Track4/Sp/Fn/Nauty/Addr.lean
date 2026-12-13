import Track4.Sp.Fn.Nauty.Seg1

/-!
# `nauty()`: the addresses of chunk 25's directives, cheaply

`decide` on `A k` re-evaluates the layout (several seconds per address). `A_eq` reduces
`A k` to a prefix sum of the literal list `szs` of the directives' sizes (proved equal to
`chunk025_sizes` once), which `decide` evaluates quickly; `aval` proves address equations.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sparse
open Track4.Dense (sizedLayout_size sizedLayout_size')

set_option maxRecDepth 100000

/-- The sizes of chunk 25's 1040 directives (labels 0). -/
def szs : List Nat := [2, 2, 2, 2, 1, 3, 1, 4, 8, 5, 5, 8, 5, 7, 7, 8, 4, 4, 8, 3, 6, 4, 5, 3, 3, 5, 5, 3, 5, 4, 7, 7, 7, 4, 7, 7, 7, 3, 6, 0, 7, 0, 8, 6, 8, 6, 8, 6, 6, 6, 7, 6, 2, 3, 3, 6, 3, 6, 4, 7, 9, 6, 3, 8, 4, 2, 3, 6, 3, 9, 5, 7, 9, 9, 9, 11, 11, 8, 3, 6, 6, 4, 3, 3, 5, 5, 1, 6, 1, 5, 1, 3, 2, 6, 5, 2, 4, 4, 2, 2, 7, 3, 0, 7, 7, 3, 6, 0, 3, 6, 0, 7, 3, 2, 3, 3, 5, 5, 6, 1, 6, 1, 3, 2, 2, 5, 2, 4, 0, 4, 1, 1, 2, 2, 2, 2, 1, 3, 0, 9, 7, 4, 2, 1, 5, 1, 5, 2, 5, 2, 2, 2, 5, 4, 0, 7, 3, 2, 3, 6, 0, 8, 6, 0, 5, 5, 5, 7, 5, 5, 5, 8, 0, 5, 3, 5, 6, 7, 5, 7, 3, 2, 6, 6, 5, 5, 2, 0, 6, 7, 4, 2, 2, 3, 2, 3, 6, 0, 8, 7, 5, 7, 3, 6, 0, 5, 7, 3, 2, 3, 6, 0, 8, 7, 5, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 7, 5, 7, 3, 6, 0, 7, 7, 4, 3, 2, 3, 6, 0, 8, 7, 5, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 7, 5, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 7, 5, 7, 3, 6, 0, 4, 3, 7, 3, 3, 2, 3, 6, 0, 4, 7, 5, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 4, 7, 5, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 7, 5, 7, 3, 6, 0, 4, 6, 2, 7, 3, 2, 2, 0, 3, 3, 4, 5, 5, 5, 5, 5, 5, 3, 2, 0, 11, 4, 6, 0, 4, 5, 7, 3, 6, 4, 7, 4, 6, 4, 6, 6, 4, 6, 6, 2, 6, 0, 4, 6, 2, 2, 6, 0, 4, 6, 4, 3, 8, 7, 4, 7, 4, 7, 4, 7, 4, 7, 4, 7, 4, 2, 6, 6, 2, 6, 0, 4, 6, 6, 3, 2, 2, 6, 0, 7, 4, 3, 5, 2, 6, 2, 6, 4, 3, 3, 4, 6, 4, 3, 6, 3, 8, 2, 8, 3, 8, 4, 6, 0, 4, 4, 5, 4, 4, 3, 2, 3, 3, 4, 2, 2, 4, 8, 7, 3, 3, 2, 3, 4, 8, 3, 2, 4, 8, 0, 7, 7, 6, 3, 4, 4, 3, 2, 3, 2, 5, 5, 5, 5, 5, 0, 6, 6, 0, 7, 8, 11, 11, 3, 6, 4, 5, 5, 2, 3, 2, 3, 5, 1, 3, 2, 6, 5, 2, 4, 4, 2, 6, 8, 7, 7, 6, 0, 3, 6, 0, 6, 2, 6, 0, 3, 6, 4, 7, 3, 6, 3, 8, 8, 3, 3, 3, 4, 5, 4, 0, 4, 4, 4, 4, 3, 2, 3, 3, 4, 2, 0, 3, 3, 8, 3, 3, 2, 3, 4, 3, 2, 4, 0, 7, 7, 4, 7, 4, 7, 3, 4, 8, 4, 8, 4, 5, 5, 3, 2, 3, 2, 4, 5, 4, 0, 10, 2, 10, 4, 6, 4, 1, 2, 4, 2, 0, 5, 3, 5, 3, 8, 6, 4, 3, 7, 7, 3, 7, 10, 10, 11, 11, 5, 3, 6, 7, 3, 6, 6, 2, 6, 7, 6, 7, 7, 7, 6, 7, 3, 6, 7, 3, 4, 3, 4, 6, 4, 3, 6, 3, 2, 3, 4, 9, 0, 5, 5, 4, 3, 2, 3, 3, 4, 2, 2, 3, 8, 4, 3, 3, 2, 4, 3, 4, 3, 2, 4, 4, 0, 6, 2, 8, 11, 5, 3, 7, 3, 4, 0, 7, 6, 0, 7, 3, 2, 3, 3, 5, 5, 6, 1, 6, 1, 3, 6, 2, 5, 2, 4, 0, 6, 2, 6, 5, 5, 5, 10, 6, 5, 5, 3, 0, 7, 2, 5, 2, 9, 4, 5, 1, 1, 2, 2, 2, 2, 5, 7, 0, 4, 5, 7, 0, 3, 3, 6, 2, 6, 2, 6, 2, 5, 5, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 5, 7, 0, 7, 5, 8, 0, 6, 2, 2, 3, 3, 3, 4, 2, 7, 0, 6, 0, 4, 3, 2, 0, 3, 3, 2, 4, 2, 0, 3, 0, 7, 3, 6, 3, 6, 7, 4, 3, 6, 4, 3, 6, 3, 2, 2, 4, 3, 0, 7, 4, 4, 3, 2, 3, 3, 4, 6, 5, 4, 5, 6, 0, 7, 3, 5, 1, 0, 7, 5, 5, 7, 0, 5, 7, 0, 7, 5, 0, 6, 5, 0, 3, 2, 0, 5, 4, 4, 3, 2, 5, 9, 0, 3, 3, 6, 2, 5, 5, 0, 7, 7, 7, 5, 6, 0, 3, 5, 5, 5, 7, 5, 10, 0, 5, 7, 3, 2, 2, 0, 5, 5, 3, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 5, 0, 7, 3, 4, 5, 3, 2, 3, 2, 5, 5, 4, 5, 4, 5, 5, 0, 10, 3, 6, 7, 0, 2, 3, 2, 5, 3, 3, 2, 2, 3, 2, 5, 0, 2, 4, 4, 2, 2, 0, 3, 3, 6, 2, 3, 8, 2, 7, 0, 7, 7, 5, 0, 3, 2, 0, 4, 7, 4, 3, 2, 5, 0, 2, 5, 0, 5, 5, 5, 9, 7, 4, 1, 1, 2, 2, 2, 2, 5, 0, 3, 2, 9, 0, 3, 4, 4, 3, 2, 5, 0, 5, 5, 0, 5, 5, 5, 7, 5, 5, 5, 7, 5, 5, 5, 5, 0, 5, 7, 5, 0, 5, 7, 5, 10, 5]

theorem szs_eq : chunk025_sizes = szs := by decide +kernel

theorem szs_length : szs.length = 1040 := by decide

theorem sizes_get (i : Nat) (hi : i < 1040) :
    (letI := chunk025_layout; Kraken.Layout.size (p := chunk025) i) = szs[i]! := by
  have hl : chunk025_expected.length = 1040 := by
    have := congrArg List.length szs_eq; simpa [chunk025_sizes, szs_length] using this
  refine (sizedLayout_size' (start := 0x403df0) (ds := chunk025_expected) (p := chunk025)
    (sz := chunk025_sizes) rfl rfl chunk025_sizeOk i (by omega)).trans ?_
  rw [← szs_eq]
  simp [chunk025_sizes, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show i < chunk025_expected.length by omega)]

theorem chunk025_len : chunk025.length = 1040 := by
  have := congrArg List.length szs_eq
  simpa [chunk025_sizes, szs_length, chunk025] using this

theorem prog_sizes : ((letI := chunk025_layout; chunk025.toExecutable).program.map (·.size)) = szs := by
  apply List.ext_getElem
  · simp [Kraken.Layout.apply, chunk025_len, szs_length]
  · intro i h1 h2
    simp only [Kraken.Layout.apply, List.getElem_map, List.getElem_mapIdx]
    rw [szs_length] at h2
    rw [sizes_get i h2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

theorem A_eq (k : Nat) : A k = 0x403df0 + Int64.ofNat ((szs.take k).sum) := by
  show (letI := chunk025_layout; chunk025.toExecutable).addrOf k = _
  rw [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore, List.map_take, prog_sizes]
  rfl

/-- Prove an equation between addresses of chunk 25 (`A k` with literal `k`) and literals. -/
macro "aval" : tactic => `(tactic| (simp only [A_eq, address_size, Track4.Sp.IO.rip_addr]; decide))

end Track4.Sp.Fn.NautyBody
