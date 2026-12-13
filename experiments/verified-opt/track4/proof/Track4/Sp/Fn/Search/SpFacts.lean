import Track4.Sp.Fn.Search.SInv
import HexGraphIso.Nauty.SmallCell.Count

/-!
# Small facts the sparse search's call sites need (spSearchB; shared with `othernode0`)

* `sp_lab_perm`: a `lab` of size `n` hitting every `v < n` is a permutation of `range n`
  (`maketargetcell_sg`'s and `refine_sg`'s `labv.toList.Perm (List.range n)`), from `SInv`'s or
  `PartOk`'s `labSize`/`labSurj`;
* `sp_bcount_lt`: a nontrivial cell (`∃ x < n, level < ptn[x]!`, the dense pre) gives
  `bcount ptn level n < n` (the sparse `maketargetcell` pre).
-/

namespace Track4.Sp.NautyState

theorem sp_lab_perm {n : Nat} {lab : Array Nat} (hs : lab.size = n)
    (hsurj : ∀ v < n, ∃ i < n, lab[i]! = v) : lab.toList.Perm (List.range n) := by
  have hsub : List.range n ⊆ lab.toList := by
    intro v hv
    obtain ⟨i, hi, e⟩ := hsurj v (List.mem_range.1 hv)
    have hi' : i < lab.size := by omega
    rw [Array.mem_toList_iff, ← e, getElem!_pos lab i hi']
    exact Array.getElem_mem hi'
  exact (Hex.GraphIso.Nauty.perm_of_nodup_subset (List.range n) lab.toList List.nodup_range
    hsub (by simp [hs])).symm

theorem sp_bcount_lt {n level : Nat} {ptn : Array Nat} (hx : ∃ x < n, level < ptn[x]!) :
    Hex.GraphIso.Nauty.bcount ptn level n < n := by
  obtain ⟨x, hxn, hlx⟩ := hx
  have hle := Hex.GraphIso.Nauty.bcount_le ptn level n
  refine Nat.lt_of_le_of_ne hle fun he => ?_
  unfold Hex.GraphIso.Nauty.bcount at he
  have he' : List.countP (fun q => decide (ptn[q]! ≤ level)) (List.range n) = (List.range n).length := by
    rw [List.length_range]; exact he
  rw [List.countP_eq_length] at he'
  have := he' x (List.mem_range.2 hxn)
  simp at this
  omega

end Track4.Sp.NautyState
