import Track4.Sp.Fn.RefineSg.DistCDefs

/-!
# `CellSeg`: pure facts

`MInv`: the three-way insertion's invariant at `j` (after the first run ended at `u`), kept by
`minStep` (`minv_step`); `cw_eq`/`cw_lt`: the C's comparisons with `NAUTY_INFINITY` agree with
the model's with `n + 2`. `cell_split`: `splitCounts level first true s` as the first run, the
insertion fold and `finish`.
-/

namespace Track4.Sp.Fn.RefineSg

open Hex.GraphIso.Nauty (VSet mash cleanup IsCell)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitCounts DistanceState)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep minima_eq splitCounts_split)

set_option linter.unusedSimpArgs false

theorem cw_eq {n w v : Nat} (hn : n < 2 ^ 30) (hv : v ≤ n) : (v = cw n w) ↔ (v = w) := by
  unfold cw; split <;> omega

theorem cw_lt {n w v : Nat} (hn : n < 2 ^ 30) (hv : v ≤ n) (hw : w ≤ n + 2) :
    (v < cw n w) ↔ (v < w) := by
  unfold cw; split <;> omega

theorem cw_small {n w : Nat} (hn : n < 2 ^ 30) (hw : w ≤ n + 2) : cw n w < 2 ^ 31 := by
  unfold cw; split <;> omega

theorem cw_of_le {n w : Nat} (hw : w ≤ n) : cw n w = w := by
  unfold cw; split <;> omega

/-- The insertion's invariant at `j` (it started at `u`; `lab0` is the `lab` it started from):
bounds on `(w1, v2, w2, v3)`, `lab` a size-`n` array of vertices, untouched from `j` on. -/
structure MInv (n : Nat) (hits lab0 : Array Nat) (first u j : Nat) (st : MinSt) : Prop where
  uj : u ≤ j
  v3j : st.2.2.2.1 ≤ j
  v23 : st.2.1 ≤ st.2.2.2.1
  fv2 : first + 1 ≤ st.2.1
  w1 : st.1 ≤ n
  w2 : st.2.2.1 ≤ n + 2
  after : u < j → st.2.2.1 ≤ n ∧ st.2.1 < st.2.2.2.1
  start : u = j → st.2.2.1 = n + 2
  size : st.2.2.2.2.size = n
  labLt : ∀ q < n, st.2.2.2.2[q]! < n
  out : ∀ q, j ≤ q → st.2.2.2.2[q]! = lab0[q]!

theorem set_lt {a : Array Nat} {n x v : Nat} (ha : ∀ q < n, a[q]! < n) (hv : v < n) :
    ∀ q < n, (a.set! x v)[q]! < n := by
  intro q hq
  by_cases h : x = q
  · subst h
    by_cases hs : x < a.size
    · rw [Array.getElem!_set!_self _ _ _ hs]; exact hv
    · rw [show a.set! x v = a by simp [Array.set!, Array.setIfInBounds, hs]]; exact ha _ hq
  · rw [Array.getElem!_set!_ne _ _ _ _ h]; exact ha q hq

theorem minv_step {n : Nat} {hits lab0 : Array Nat} {first u j : Nat} {st : MinSt}
    (h : MInv n hits lab0 first u j st) (hj : j < n) (hk : ∀ v < n, hits[v]! ≤ n)
    (hne : u = j → hits[lab0[j]!]! ≠ st.1) :
    MInv n hits lab0 first u (j + 1) (minStep hits first st j) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  obtain ⟨hb, h3, h23, h12, hw1, hw2, haft, hst, hsz, hlt, hl⟩ := h
  simp only at hb h3 h23 h12 hw1 hw2 haft hst hsz hlt hl hne
  have hlj : l[j]! = lab0[j]! := hl j (Nat.le_refl _)
  have hlv : ∀ q < n, l[q]! < n := hlt
  have hout : ∀ (a : Array Nat) (x y : Nat), x ≤ j → (∀ q, j + 1 ≤ q → a[q]! = lab0[q]!) →
      ∀ q, j + 1 ≤ q → (a.set! x y)[q]! = lab0[q]! := fun a x y hx ha q hq => by
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact ha q hq
  have hl1 : ∀ q, j + 1 ≤ q → l[q]! = lab0[q]! := fun q hq => hl q (by omega)
  have hkj : hits[l[j]!]! ≤ n := hk _ (hlv j hj)
  have hljn : l[j]! < n := hlv j hj
  unfold minStep
  simp only
  split
  · rename_i he
    have he' : hits[l[j]!]! = w1 := by simpa using he
    refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hw1, hw2,
      fun hbj => ?_, fun h => by omega, by simp [hsz], ?_, ?_⟩
    · by_cases hbj' : u = j
      · exact absurd (hlj ▸ he') (hne hbj')
      · have := haft (by omega); dsimp only; omega
    · exact set_lt (set_lt (set_lt hlv (hlv _ (by omega))) (set_lt hlv (hlv _ (by omega)) _
        (by omega))) hljn
    · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1))
  · split
    · rename_i _ he
      have he' : hits[l[j]!]! = w2 := by simpa using he
      refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, h12, hw1, hw2,
        fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by omega, by simp [hsz], ?_, ?_⟩
      · exact set_lt (set_lt hlv (hlv _ (by omega))) hljn
      · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1)
    · split
      · rename_i _ _ hlt'
        refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega,
          fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by omega, by simp [hsz], ?_, ?_⟩
        · exact set_lt (set_lt (set_lt hlv (hlv _ (by omega))) (set_lt hlv (hlv _ (by omega)) _
            (by omega))) hljn
        · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1))
      · split
        · rename_i _ _ _ hlt'
          refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hw1,
            by dsimp only; omega, fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩,
            fun h => by omega, by simp [hsz], ?_, ?_⟩
          · exact set_lt (set_lt hlv (hlv _ (by omega))) hljn
          · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1)
        · rename_i h1 h2 h3 h4
          have h1' : ¬ hits[l[j]!]! = w1 := by simpa using h1
          have h2' : ¬ hits[l[j]!]! = w2 := by simpa using h2
          have h3' : ¬ hits[l[j]!]! < w1 := h3
          have h4' : ¬ hits[l[j]!]! < w2 := h4
          refine ⟨by omega, by dsimp only; omega, h23, h12, hw1, hw2, fun hbj => ?_, fun h => by omega, hsz, hlv, hl1⟩
          by_cases hbj' : u = j
          · have := hst hbj'; omega
          · exact haft (by omega)

/-- The insertion's start. -/
theorem minv_init {n : Nat} {hits lab : Array Nat} {first u : Nat} (hfu : first + 1 ≤ u)
    (hsz : lab.size = n) (hlt : ∀ q < n, lab[q]! < n) (hw : hits[lab[first]!]! ≤ n) :
    MInv n hits lab first u u (hits[lab[first]!]!, u, n + 2, u, lab) :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hfu, hw, Nat.le_refl _,
    fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl, hsz, hlt, fun _ _ => rfl⟩

/-- The insertion fold, one more step. -/
theorem fold_succ (hits : Array Nat) (first u j : Nat) (st : MinSt) (hj : u ≤ j) :
    (List.range' u (j + 1 - u)).foldl (minStep hits first) st =
      minStep hits first ((List.range' u (j - u)).foldl (minStep hits first) st) j := by
  rw [show j + 1 - u = (j - u) + 1 by omega, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, show u + 1 * (j - u) = j by omega]

/-- `splitCounts` (distance pass) as the first run, the insertion fold, `finish`. -/
theorem cell_split {n : Nat} (level first u : Nat) (s : RefineSt n)
    (hu : Hex.GraphIso.Nauty.Sparse.CountSort.firstRun s.lab s.hits first (s.cellend[first]! + 1) = u) :
    splitCounts level first true s =
      if u == s.cellend[first]! + 1 then s.hash first
      else
        let M := (List.range' u (s.cellend[first]! + 1 - u)).foldl (minStep s.hits first)
          (s.hits[s.lab[first]!]!, u, n + 2, u, s.lab)
        Hex.GraphIso.Nauty.Sparse.CountSort.finish level first (s.cellend[first]! + 1) true (mstate s first M.2.2.2.2)
          M.1 M.2.1 M.2.2.1 M.2.2.2.1 := by
  rw [splitCounts_split, hu, minima_eq]

end Track4.Sp.Fn.RefineSg
