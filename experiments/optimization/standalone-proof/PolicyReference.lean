import HexGraphIso.Nauty.Search.State

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

/-- The pre-target callback returns the skip sentinel, the first-path hint,
or the ordinary no-hint sentinel. -/
def policyHint (first : Bool) (level : Nat) (st : SearchState n κ) : Int :=
  if first || st.compCanon >= 0 then -1
  else if st.eqlevFirst == level then st.firsttc[level]!
  else -2

def policyState (first : Bool) (level code : Nat) (st : SearchState n κ) : SearchState n κ :=
  if first then recordFirst level code st else compareCodes level code st

theorem policyHint_target_guard (first : Bool) (level numcells : Nat) (st : SearchState n κ)
    (hn : numcells ≤ n) (hintRange : st.firsttc[level]! ≠ -2) :
    (policyHint first level st != -2 && numcells != n) =
      (if first then numcells != n
       else numcells < n && (st.eqlevFirst == level || st.compCanon >= 0)) := by
  have cells : (numcells != n) = decide (numcells < n) := by
    by_cases h : numcells = n
    · simp [h]
    · simp [h, show numcells < n by omega]
  cases first
  · by_cases cmp : 0 ≤ st.compCanon
    · simp [policyHint, cmp, cells]
    · by_cases eq : st.eqlevFirst = level
      · simp [policyHint, cmp, eq, hintRange, cells]
      · simp [policyHint, cmp, eq]
  · simp [policyHint]

theorem policyHint_target_value (first : Bool) (level : Nat) (st : SearchState n κ)
    (choose : first = true ∨ st.eqlevFirst = level ∨ 0 ≤ st.compCanon) :
    policyHint first level st =
      (if !first && st.compCanon < 0 then st.firsttc[level]! else -1) := by
  cases first
  · by_cases cmp : 0 ≤ st.compCanon
    · simp [policyHint, cmp, show ¬st.compCanon < 0 by omega]
    · have eq : st.eqlevFirst = level := by simpa [cmp] using choose
      simp [policyHint, cmp, eq, show st.compCanon < 0 by omega]
  · simp [policyHint]


/-- The callback's skip/continue test determines whether the actual source
`chooseTarget` returns a target-cell result. -/
theorem policyHint_chooseTarget (first : Bool) (ctx : Ctx n) (tcLevel level numcells : Nat)
    (st : Search n) (cells : numcells ≤ n) (hintRange : st.firsttc[level]! ≠ -2) :
    let result := chooseTarget first ctx tcLevel level numcells st
    (result.1, result.2.1, result.2.2.1) =
      if policyHint first level st != -2 && numcells != n then
        let (pos, cell, count) := maketargetcell ctx st.lab st.ptn level tcLevel (policyHint first level st)
        (Int.ofNat pos, cell, count)
      else (-1, VSet.empty, 0) := by
  dsimp only
  rw [policyHint_target_guard first level numcells st cells hintRange]
  cases first
  · by_cases heq : st.eqlevFirst = level <;>
      by_cases hcomp : 0 ≤ st.compCanon <;> by_cases hcell : numcells < n <;>
      simp [chooseTarget, policyHint, heq, hcomp, hcell,
        show st.compCanon < 0 ↔ ¬0 ≤ st.compCanon by omega] <;> split <;> exact ⟨rfl, rfl, rfl⟩
  · by_cases hcell : numcells = n <;> simp [chooseTarget, policyHint, hcell]

end NautyVerified.Standalone
