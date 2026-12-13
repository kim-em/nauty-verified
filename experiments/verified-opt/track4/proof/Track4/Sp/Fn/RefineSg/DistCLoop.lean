import Track4.Sp.Fn.RefineSg.DistCMinB
import Track4.Sp.Fn.RefineSg.DistCMinC
import Track4.Sp.Fn.RefineSg.DistCMinD
import Track4.Sp.Fn.RefineSg.DistCMinE

/-!
# `CellSeg`: the three-way insertion loop (291-310, 1274-1291)

`mn_step`: one step from the head (291) at `j`, through the five cases of `minStep`, the join
and the loop test (285-290): back at the head at `j + 1` or out (1292). `minv_fold`: the
insertion's invariant along the fold. `mn_loop`: from the head at `u` (the first run's end) to
1292 with the whole fold `minima`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep)

/-- The insertion's state after the steps `u .. j - 1`. -/
abbrev mfold {n : Nat} (s : RefineSt n) (first u j : Nat) : MinSt :=
  (List.range' u (j - u)).foldl (minStep s.hits first) (s.hits[s.lab[first]!]!, u, n + 2, u, s.lab)

theorem mfold_self {n : Nat} (s : RefineSt n) (first u : Nat) :
    mfold s first u u = (s.hits[s.lab[first]!]!, u, n + 2, u, s.lab) := by
  simp [mfold]

theorem mfold_succ {n : Nat} (s : RefineSt n) (first u j : Nat) (hj : u ≤ j) :
    mfold s first u (j + 1) = minStep s.hits first (mfold s first u j) j :=
  fold_succ s.hits first u j _ hj

/-- The invariant along the fold. -/
theorem minv_fold {n : Nat} (s : RefineSt n) (first u : Nat) (hfu : first + 1 ≤ u)
    (hsz : s.lab.size = n) (hlt : ∀ q < n, s.lab[q]! < n) (hk : ∀ v < n, s.hits[v]! ≤ n)
    (hne : s.hits[s.lab[u]!]! ≠ s.hits[s.lab[first]!]!) :
    ∀ d, u + d ≤ n → MInv n s.hits s.lab first u (u + d) (mfold s first u (u + d))
  | 0, _ => by
    rw [Nat.add_zero, mfold_self]
    exact minv_init hfu hsz hlt (hk _ (hlt _ (by omega)))
  | d + 1, h => by
    have ih := minv_fold s first u hfu hsz hlt hk hne d (by omega)
    rw [show u + (d + 1) = u + d + 1 by omega, mfold_succ s first u (u + d) (by omega)]
    refine minv_step ih (by omega) hk fun he => ?_
    have hd : d = 0 := by omega
    subst hd
    rw [Nat.add_zero, mfold_self]
    exact hne

section
variable [WellFormedLayout refineSgProg]

/-- **One insertion step** from the head at `j`. -/
theorem mn_step (t : MachineData) (P : RP) (s : RefineSt P.n) (first u j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hH : MH t P s first j st V m) (hj : j < P.n)
    (hI : MInv P.n s.hits s.lab first u j st) (hk : ∀ v < P.n, s.hits[v]! ≤ P.n)
    (hfu : first < u) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 291 1555) ∧ P.level < s.ptn[j]! ∧
          MH t P s first (j + 1) (minStep s.hits first st j) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1292 1555) ∧ s.ptn[j]! ≤ P.level ∧
          M1292 t P s first (j + 1) (minStep s.hits first st j) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 291⟩ := by
  have hlj : st.2.2.2.2[j]! < P.n := hI.labLt j hj
  have hw : s.hits[st.2.2.2.2[j]!]! ≤ P.n := hk _ hlj
  have hv2j : st.2.1 ≤ j := Nat.le_trans hI.v23 hI.v3j
  have fin : ∀ (V' : BV) (m' : MachineData),
      MS t P s first j (minStep s.hits first st j) V' m' →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => ∃ V',
          (m'.pc = refineSgProg.toExecutable.addrOf (min 291 1555) ∧ P.level < s.ptn[j]! ∧
            MH t P s first (j + 1) (minStep s.hits first st j) V' m'.data) ∨
          (m'.pc = refineSgProg.toExecutable.addrOf (min 1292 1555) ∧ s.ptn[j]! ≤ P.level ∧
            M1292 t P s first (j + 1) (minStep s.hits first st j) V' m'.data))
        ⟨m', refineSgProg.toExecutable.addrOf 285⟩ := fun V' m' hS => by
    refine eventually_trans _ _ _ _ (mn_285 t P s first j _ V' m' hF hS hj) ?_
    rintro ⟨m2, pc2⟩ h
    exact .done _ ⟨V', h⟩
  refine eventually_trans _ _ _ _ (mn_291 t P s first j st V m hF hH hj hlj hw hI.w1) ?_
  rintro ⟨m1, pc1⟩ ⟨V1, hJ, ⟨hpc, he⟩ | ⟨hpc, hne⟩⟩
  · obtain rfl : pc1 = _ := hpc
    refine eventually_trans _ _ _ _ (mn_299 t P s first j st V1 m1 hF hJ hj hI.v3j hI.v23 hI.size
      hI.labLt he) ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hS⟩
    obtain rfl : pc2 = _ := hpc2
    exact fin V2 m2 hS
  · obtain rfl : pc1 = _ := hpc
    refine eventually_trans _ _ _ _ (mn_269 t P s first j st V1 m1 hF hJ hw hI.w2) ?_
    rintro ⟨m2, pc2⟩ ⟨hJ2, ⟨hpc2, he2⟩ | ⟨hpc2, hne2⟩⟩
    · obtain rfl : pc2 = _ := hpc2
      refine eventually_trans _ _ _ _ (mn_1284 t P s first j st V1 m2 hF hJ2 hj hI.v3j hI.size
        hI.labLt hne he2) ?_
      rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hS⟩
      obtain rfl : pc3 = _ := hpc3
      exact fin V3 m3 hS
    · obtain rfl : pc2 = _ := hpc2
      refine eventually_trans _ _ _ _ (mn_272 t P s first j st V1 m2 hF hJ2 hw hI.w1) ?_
      rintro ⟨m3, pc3⟩ ⟨hJ3, ⟨hpc3, hl1⟩ | ⟨hpc3, hl1⟩⟩
      · obtain rfl : pc3 = _ := hpc3
        refine eventually_trans _ _ _ _ (mn_1274 t P s first j st V1 m3 hF hJ3 hw hI.w2) ?_
        rintro ⟨m4, pc4⟩ ⟨hJ4, ⟨hpc4, hl2⟩ | ⟨hpc4, hl2⟩⟩
        · obtain rfl : pc4 = _ := hpc4
          refine fin V1 m4 ?_
          rw [minStep_eq5 s.hits first st j hne hne2 hl1 hl2]
          exact hJ4.toMS
        · obtain rfl : pc4 = _ := hpc4
          refine eventually_trans _ _ _ _ (mn_1277 t P s first j st V1 m4 hF hJ4 hj hv2j hI.size
            hI.labLt hw hne hne2 hl1 hl2) ?_
          rintro ⟨m5, pc5⟩ ⟨hpc5, V5, hS⟩
          obtain rfl : pc5 = _ := hpc5
          exact fin V5 m5 hS
      · obtain rfl : pc3 = _ := hpc3
        refine eventually_trans _ _ _ _ (mn_274 t P s first j st V1 m3 hF hJ3 hj hv2j
          (Nat.lt_of_lt_of_le hfu hI.uj) hI.size hI.labLt hI.w1 hne hne2 hl1) ?_
        rintro ⟨m4, pc4⟩ ⟨hpc4, V4, hS⟩
        obtain rfl : pc4 = _ := hpc4
        exact fin V4 m4 hS

/-- **The insertion loop**, from the head at `j` (started at `u`), by induction on `last - j`. -/
theorem mn_loop (t : MachineData) (P : RP) (s : RefineSt P.n) (first u last : Nat)
    (hF : Fixed t P) (hl : last ≤ P.n)
    (hin : ∀ q, first ≤ q → q + 1 < last → P.level < s.ptn[q]!)
    (hend : s.ptn[last - 1]! ≤ P.level)
    (hsz : s.lab.size = P.n) (hlab : ∀ q < P.n, s.lab[q]! < P.n)
    (hk : ∀ v < P.n, s.hits[v]! ≤ P.n) (hfu : first < u)
    (hne : s.hits[s.lab[u]!]! ≠ s.hits[s.lab[first]!]!) :
    ∀ (k j : Nat) (V : BV) (m : MachineData), last - j ≤ k → u ≤ j → j < last →
      MH t P s first j (mfold s first u j) V m →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1292 1555) ∧ ∃ V',
          M1292 t P s first last (mfold s first u last) V' m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 291⟩ := by
  intro k
  induction k with
  | zero => intro j V m hk' h1 h2; omega
  | succ k ih =>
    intro j V m hk' h1 h2 hH
    have hI : MInv P.n s.hits s.lab first u j (mfold s first u j) := by
      have := minv_fold s first u hfu hsz hlab hk hne (j - u) (by omega)
      rwa [show u + (j - u) = j by omega] at this
    refine eventually_trans _ _ _ _ (mn_step t P s first u j _ V m hF hH (by omega) hI hk hfu) ?_
    rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, hp, hH1⟩ | ⟨hpc, hp, hM⟩⟩
    · obtain rfl : pc1 = _ := hpc
      rw [← mfold_succ s first u j h1] at hH1
      have hjl : j + 1 < last := by
        rcases Nat.lt_or_ge (j + 1) last with h | h
        · exact h
        · rw [show last - 1 = j by omega] at hend
          omega
      exact ih (j + 1) V1 m1 (by omega) (by omega) hjl hH1
    · obtain rfl : pc1 = _ := hpc
      rw [← mfold_succ s first u j h1] at hM
      have hjl : j + 1 = last := by
        rcases Nat.lt_or_ge (j + 1) last with h | h
        · exact absurd hp (Nat.not_le.2 (hin j (by omega) h))
        · omega
      rw [hjl] at hM
      exact .done _ ⟨rfl, V1, hM⟩

end

end Track4.Sp.Fn.RefineSg
