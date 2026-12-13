import Track4.Fn.T3Targetcell.PureRows

/-!
# Side facts for the Kraken proof of `t3_targetcell`

* `nnt_le`: `2 nnt ≤ n` (the cached first vertices `workperm[nnt .. 2nnt-1]` fit in `workperm`);
* `rinv_bucket_le`: at every `R` head the counts are `≤ nnt - 1` (so `< 2^31`);
* `rinv_wp_lt`, `rinv_wp2_lt`: the starts and the cached vertices are `< n`;
* `xor_and_eq`: the asm's `t ^ (t & g)` (W5) is `t & ~g`.
The window bounds `lo ≤ hi < m` are in `Pure.wRange_spec`.
-/

namespace Track3.Targetcell.Pure

open Hex.GraphIso.Nauty (VSet Ctx cells)
open NautyVerified.Spec (SetRep cellEnd_spec)
open NautyVerified.Spec.Bestcell

local notation "hce" => Hex.GraphIso.Nauty.cellEnd

/-- From `c`, the nontrivial cells number at most `(n - c) / 2` (track 1's `starts_len2`). -/
theorem starts_len2 {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) :
    ∀ F c, n - c ≤ F → 2 * (startsOf (cells.go ptn level n (n - c) c)).length ≤ n - c := by
  intro F
  induction F with
  | zero =>
    intro c hd
    rw [starts_end _ _ (by omega)]
    simp
  | succ F ih =>
    intro c hd
    by_cases hc : c < n
    · rw [starts_step hs hlast hc]
      have sp := cellEnd_spec hs hc hlast
      have hr := ih (hce ptn level c + 1) (by omega)
      by_cases hp : level < ptn[c]!
      · have hne := cellEnd_ne hs hlast hc hp
        rw [ite_eq_left hp, List.length_append, List.length_singleton]
        omega
      · rw [ite_eq_right hp, List.nil_append]
        omega
    · rw [starts_end _ _ (by omega)]
      simp

theorem nnt_le {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n) (hlast : ptn[n - 1]! ≤ level) :
    2 * (startsOf (cells.go ptn level n (n - 0) 0)).length ≤ n := by
  have := starts_len2 hs hlast n 0 (by omega)
  omega

theorem xor_and_eq (t g : BitVec 64) : t ^^^ (t &&& g) = t &&& ~~~g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases t.getLsbD i <;> cases g.getLsbD i <;> rfl

section
variable {P : Par} {n level : Nat} {labv ptnv : Array Nat} (H : PHyp P n level labv ptnv)
  (grows : Array (VSet n)) (hM : n ≤ 64 * P.m)
  (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m grows[v]!)
include H hM hg

theorem rinv_bucket_le {nnt v2 : Nat} {s : St} (hv : 1 ≤ v2) (hv2 : v2 ≤ nnt)
    (hI : RInv (level := level) (labv := labv) (ptnv := ptnv) grows nnt v2 s) :
    ∀ x < nnt, 0 ≤ s.bucket x ∧ s.bucket x ≤ (nnt : Int) - 1 := by
  intro x hx
  rw [hI.bk x hx]
  have := rows_bound ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray
    nnt v2 hv x
  split at this <;> omega

theorem rinv_wp_lt {nnt v2 : Nat} {s : St} (hnnt : (startsOf (cells.go ptnv level n (n - 0) 0)).length = nnt)
    (hI : RInv (level := level) (labv := labv) (ptnv := ptnv) grows nnt v2 s) :
    ∀ i < nnt, 0 ≤ s.workperm i ∧ s.workperm i < n ∧ 0 ≤ s.workperm (nnt + i) ∧
      s.workperm (nnt + i) < n := by
  intro i hi
  have hS := (S_get H grows hM hg (i := i) (by omega)).1
  rw [hI.wp i hi, hI.wp2 i hi]
  have := H.labSmall _ hS
  omega

end

end Track3.Targetcell.Pure
