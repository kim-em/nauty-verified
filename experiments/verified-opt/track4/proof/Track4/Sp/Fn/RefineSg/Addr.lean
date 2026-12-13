import Track4.Sp.Fn.RefineSg.Prog
import Track4.Dense.Layout

/-!
# `refine_sg`: the addresses of chunk 60's directives, cheaply

`decide` on `sgA k` re-evaluates the layout. `sgA_eq` reduces `sgA k` to a prefix sum of the
literal list `szs` of the directives' sizes (proved equal to `chunk060_sizes` once); `sgaval`
proves address equations (the dense `Fn/Nauty/Addr.lean` pattern).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Track4.Sparse

/-- `chunk060`'s directive addresses (its well-formed layout). -/
noncomputable abbrev sgA (k : Nat) : Int64 :=
  (letI := chunk060_WF; chunk060.toExecutable.addrOf k)

set_option maxRecDepth 100000

/-- The sizes of chunk 60's 1555 directives (labels 0). -/
def szs : List Nat := [2, 3, 3, 2, 3, 2, 2, 3, 1, 1, 7, 4, 8, 5, 5, 4, 7, 5, 4, 5, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 3, 2, 3, 6, 0, 8, 5, 7, 5, 5, 3, 7, 6, 0, 7, 7, 3, 2, 3, 6, 0, 5, 5, 7, 5, 5, 3, 7, 6, 6, 8, 0, 7, 7, 3, 2, 3, 6, 0, 5, 5, 7, 5, 7, 3, 6, 6, 8, 5, 0, 5, 2, 5, 5, 5, 8, 3, 3, 4, 5, 2, 7, 0, 7, 4, 4, 0, 2, 3, 3, 5, 2, 2, 2, 5, 5, 5, 2, 6, 7, 8, 2, 7, 3, 2, 2, 0, 3, 3, 2, 2, 0, 3, 4, 4, 2, 3, 2, 4, 0, 5, 3, 2, 4, 5, 2, 2, 2, 2, 0, 5, 2, 4, 6, 5, 6, 7, 3, 5, 3, 4, 6, 7, 8, 2, 3, 3, 3, 2, 6, 2, 3, 2, 8, 3, 4, 3, 5, 8, 2, 7, 3, 3, 4, 3, 5, 8, 5, 8, 3, 6, 3, 3, 3, 5, 8, 3, 2, 0, 3, 0, 8, 6, 0, 5, 3, 4, 4, 8, 4, 3, 2, 5, 4, 4, 4, 7, 3, 6, 5, 3, 3, 2, 0, 4, 3, 4, 3, 2, 0, 4, 3, 2, 3, 2, 5, 3, 5, 2, 6, 3, 5, 2, 0, 3, 6, 3, 6, 4, 3, 4, 3, 4, 3, 3, 5, 3, 3, 3, 0, 5, 4, 4, 5, 6, 0, 4, 4, 3, 3, 4, 3, 2, 3, 4, 3, 3, 4, 3, 4, 3, 3, 2, 3, 2, 0, 7, 5, 5, 5, 5, 0, 5, 5, 3, 3, 5, 6, 5, 5, 2, 3, 6, 0, 3, 3, 3, 3, 1, 0, 7, 6, 7, 3, 5, 3, 8, 4, 6, 4, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 6, 4, 4, 3, 8, 4, 6, 3, 2, 4, 4, 3, 8, 4, 6, 3, 2, 4, 4, 3, 8, 4, 6, 3, 2, 4, 4, 3, 8, 4, 6, 0, 5, 5, 5, 4, 8, 3, 2, 4, 8, 3, 3, 8, 3, 3, 4, 5, 6, 3, 5, 5, 7, 4, 3, 6, 8, 4, 6, 0, 7, 5, 3, 7, 7, 5, 7, 8, 6, 0, 5, 5, 4, 4, 5, 4, 3, 6, 5, 3, 5, 4, 4, 2, 5, 0, 4, 0, 4, 3, 2, 0, 3, 4, 8, 3, 2, 3, 4, 4, 2, 5, 4, 4, 4, 4, 5, 0, 4, 4, 7, 5, 2, 5, 3, 2, 0, 5, 0, 6, 5, 5, 6, 5, 5, 6, 3, 5, 5, 4, 6, 6, 0, 9, 5, 3, 3, 4, 0, 5, 5, 5, 4, 5, 7, 8, 3, 4, 4, 6, 4, 3, 5, 3, 4, 3, 4, 6, 4, 2, 2, 0, 4, 4, 6, 0, 4, 2, 3, 3, 2, 5, 3, 5, 3, 5, 5, 6, 3, 5, 2, 10, 0, 3, 6, 2, 6, 4, 5, 4, 5, 3, 4, 3, 3, 5, 3, 2, 3, 0, 4, 3, 5, 2, 0, 4, 2, 3, 3, 3, 2, 2, 3, 4, 4, 3, 4, 3, 3, 4, 3, 4, 3, 3, 3, 5, 2, 0, 5, 5, 5, 6, 3, 5, 6, 3, 5, 5, 3, 6, 5, 2, 3, 7, 4, 0, 4, 8, 2, 6, 4, 7, 4, 0, 5, 5, 3, 3, 5, 5, 5, 3, 4, 4, 4, 3, 2, 6, 3, 3, 6, 2, 8, 3, 3, 4, 2, 3, 3, 8, 3, 6, 3, 5, 3, 2, 7, 0, 6, 5, 4, 6, 3, 5, 0, 5, 0, 6, 5, 0, 5, 4, 2, 2, 6, 0, 10, 5, 4, 6, 3, 3, 4, 4, 3, 4, 3, 2, 0, 8, 2, 7, 1, 1, 2, 2, 2, 2, 1, 9, 0, 3, 3, 4, 3, 4, 2, 5, 8, 0, 3, 6, 4, 3, 4, 4, 3, 3, 5, 0, 3, 8, 3, 5, 3, 3, 3, 8, 4, 3, 5, 0, 3, 0, 5, 5, 5, 3, 8, 2, 2, 3, 8, 3, 3, 3, 4, 5, 7, 3, 5, 5, 7, 0, 3, 7, 4, 6, 0, 7, 4, 8, 4, 6, 0, 4, 5, 5, 4, 4, 5, 6, 5, 3, 6, 7, 5, 3, 7, 7, 5, 7, 4, 4, 8, 2, 9, 0, 3, 5, 4, 3, 2, 3, 4, 4, 2, 4, 3, 3, 4, 0, 4, 3, 2, 5, 4, 3, 5, 5, 3, 6, 6, 0, 7, 7, 9, 5, 10, 0, 5, 5, 3, 5, 4, 7, 3, 3, 5, 4, 6, 3, 0, 4, 3, 5, 2, 0, 4, 4, 3, 5, 2, 3, 4, 3, 5, 2, 0, 3, 4, 4, 4, 5, 6, 3, 2, 3, 0, 7, 4, 5, 5, 4, 3, 6, 0, 3, 2, 8, 5, 4, 5, 3, 8, 0, 4, 4, 4, 4, 3, 3, 2, 4, 3, 2, 6, 2, 6, 5, 3, 3, 2, 2, 5, 7, 4, 4, 0, 2, 2, 5, 7, 3, 4, 0, 5, 5, 2, 5, 2, 6, 5, 5, 5, 5, 3, 4, 3, 4, 3, 2, 2, 8, 2, 3, 3, 3, 8, 4, 3, 3, 2, 3, 3, 2, 6, 0, 6, 5, 4, 6, 5, 6, 0, 2, 8, 2, 3, 3, 3, 8, 4, 2, 2, 3, 0, 7, 2, 4, 5, 5, 3, 3, 5, 0, 3, 6, 3, 4, 3, 3, 5, 3, 0, 3, 4, 4, 3, 2, 5, 0, 5, 3, 2, 5, 4, 5, 7, 5, 3, 5, 6, 5, 2, 3, 5, 5, 3, 8, 3, 5, 5, 8, 5, 3, 3, 3, 2, 4, 2, 3, 3, 3, 4, 6, 5, 6, 3, 6, 0, 5, 3, 5, 5, 5, 8, 1, 0, 5, 4, 3, 3, 5, 7, 3, 2, 3, 2, 2, 3, 3, 4, 2, 8, 4, 3, 4, 5, 3, 3, 3, 8, 3, 3, 7, 3, 2, 5, 5, 0, 3, 4, 4, 3, 2, 0, 5, 2, 3, 2, 0, 3, 2, 2, 3, 8, 6, 4, 4, 2, 5, 4, 0, 4, 3, 6, 5, 5, 5, 4, 6, 0, 5, 8, 3, 3, 2, 4, 3, 3, 8, 3, 3, 6, 5, 4, 8, 2, 2, 3, 8, 3, 2, 3, 4, 3, 3, 5, 0, 7, 4, 5, 0, 5, 2, 5, 5, 5, 5, 0, 5, 3, 5, 5, 5, 5, 0, 2, 5, 6, 3, 5, 5, 3, 6, 5, 5, 0, 7, 3, 2, 7, 4, 2, 5, 5, 5, 0, 5, 6, 7, 5, 0, 7, 3, 2, 7, 4, 2, 5, 5, 5, 0, 5, 5, 7, 5, 0, 7, 3, 2, 7, 4, 2, 5, 5, 5, 0, 5, 6, 7, 5, 0, 5, 5, 10, 3, 3, 2, 3, 3, 4, 4, 3, 3, 4, 3, 2, 5, 0, 5, 7, 5, 5, 0, 3, 8, 3, 3, 3, 5, 0, 7, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 0, 7, 5, 5, 5, 5, 0, 5, 5, 5, 5, 0, 5, 5, 5, 5, 0, 5, 5, 5, 0, 5, 5, 0, 3, 6, 4, 3, 4, 3, 3, 3, 5, 0, 3, 3, 4, 3, 4, 3, 5, 0, 5, 5, 6, 3, 5, 6, 3, 5, 5, 3, 6, 4, 2, 3, 7, 7, 3, 0, 3, 8, 2, 6, 4, 7, 7, 3, 0, 5, 5, 3, 3, 3, 5, 5, 5, 4, 3, 3, 6, 2, 2, 3, 2, 3, 3, 3, 3, 3, 8, 4, 3, 3, 2, 3, 4, 3, 3, 3, 5, 0, 3, 5, 0, 2, 2, 4, 3, 3, 3, 3, 8, 4, 3, 5, 0, 5, 5, 4, 0, 3, 3, 5, 2, 4, 3, 4, 5, 5, 5, 5, 2, 5, 2, 3, 5, 2, 2, 3, 3, 3, 3, 5, 5, 4, 8, 4, 3, 4, 6, 5, 8, 4, 6, 0, 7, 4, 3, 5, 0, 5, 3, 3, 4, 5, 6, 3, 5, 5, 5, 3, 3, 3, 2, 3, 4, 5, 3, 4, 3, 8, 4, 5, 3, 3, 3, 2, 8, 4, 4, 2, 5, 2, 0, 5, 3, 3, 4, 4, 2, 0, 5, 2, 4, 2, 0, 3, 3, 3, 4, 8, 6, 5, 4, 4, 2, 4, 3, 0, 4, 4, 6, 3, 6, 0, 3, 3, 2, 4, 3, 3, 8, 3, 3, 2, 5, 3, 5, 7, 4, 3, 6, 5, 3, 2, 3, 8, 3, 2, 3, 4, 3, 3, 3, 5, 0, 5, 7, 3, 5, 0, 4, 3, 5, 4, 0, 3, 5, 0, 4, 6, 4, 4, 5, 1, 0, 2, 6, 3, 7, 4, 2, 3, 5, 0, 3, 4, 4, 3, 2, 5, 0, 5, 5, 0, 5, 7, 3, 5, 5, 2, 5, 1]

theorem szs_eq : chunk060_sizes = szs := by decide +kernel

theorem szs_length : szs.length = 1555 := by decide

theorem sizes_get (i : Nat) (hi : i < 1555) :
    (letI := chunk060_layout; Kraken.Layout.size (p := chunk060) i) = szs[i]! := by
  have hl : chunk060_expected.length = 1555 := by
    have := congrArg List.length szs_eq; simpa [chunk060_sizes, szs_length] using this
  refine (Track4.Dense.sizedLayout_size' (start := 0x40aa40) (ds := chunk060_expected) (p := chunk060)
    (sz := chunk060_sizes) rfl rfl chunk060_sizeOk i (by omega)).trans ?_
  rw [← szs_eq]
  simp [chunk060_sizes, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show i < chunk060_expected.length by omega)]

theorem chunk060_len : chunk060.length = 1555 := by
  have := congrArg List.length szs_eq
  simpa [chunk060_sizes, szs_length, chunk060] using this

theorem prog_sizes :
    ((letI := chunk060_layout; chunk060.toExecutable).program.map (·.size)) = szs := by
  apply List.ext_getElem
  · simp [Kraken.Layout.apply, chunk060_len, szs_length]
  · intro i h1 h2
    simp only [Kraken.Layout.apply, List.getElem_map, List.getElem_mapIdx]
    rw [szs_length] at h2
    rw [sizes_get i h2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

theorem sgA_eq (k : Nat) : sgA k = 0x40aa40 + Int64.ofNat ((szs.take k).sum) := by
  unfold sgA
  rw [chunk060_exe]
  show (letI := chunk060_layout; chunk060.toExecutable).addrOf k = _
  rw [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore, List.map_take, prog_sizes]
  rfl

/-- Prove an equation between addresses of chunk 60 (`sgA k` with literal `k`) and literals. -/
macro "sgaval" : tactic => `(tactic| (simp only [sgA_eq]; decide))

end Track4.Sp.Fn.RefineSg
