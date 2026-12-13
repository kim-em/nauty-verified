import Track4.Sp.Fn.RefineSg.NtLR3
import Track4.Sp.Fn.RefineSg.NtLR4
import Track4.Sp.Fn.RefineSg.NtLCell

/-!
# `refine_sg`'s cell loop, `NtRunSeg` assembled (525 → 674 | 614)

`nr_rloop`: the first run from its head (552), by induction on `last - v`; either the run is the
whole cell (to the join 674, `firstRun = last`) or it ends at `u` and the insertion starts at `u`
(591). `nr_step`: one insertion step through the five cases of `minStep`; `nr_mloop`: the
insertion loop to 614 with the whole fold (`nlMin`). `ntRunSeg : NtRunSeg`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep firstRun_spec)

/-- The insertion's state after the steps `u .. j - 1`. -/
abbrev nrfold {n : Nat} (b : RefineSt n) (first u j : Nat) : MinSt :=
  (List.range' u (j - u)).foldl (minStep b.hits first) (b.hits[b.lab[first]!]!, u, n + 2, u, b.lab)

theorem nrfold_self {n : Nat} (b : RefineSt n) (first u : Nat) :
    nrfold b first u u = (b.hits[b.lab[first]!]!, u, n + 2, u, b.lab) := by
  simp [nrfold]

theorem nrfold_succ {n : Nat} (b : RefineSt n) (first u j : Nat) (hj : u ≤ j) :
    nrfold b first u (j + 1) = minStep b.hits first (nrfold b first u j) j :=
  fold_succ b.hits first u j _ hj

theorem nr_minv {n : Nat} {b : RefineSt n} {first u last : Nat} (hfu : first + 1 ≤ u)
    (hsz : b.lab.size = n) (hlt : ∀ q < n, b.lab[q]! < n) (hln : last ≤ n)
    (hk : ∀ q, first ≤ q → q < last → b.hits[b.lab[q]!]! ≤ n)
    (hne : b.hits[b.lab[u]!]! ≠ b.hits[b.lab[first]!]!) (j : Nat) (h1 : u ≤ j) (h2 : j ≤ last) :
    MInv n b.hits b.lab first u j (nrfold b first u j) := by
  have := nl_minv_fold hfu hsz hlt hln hk (fun _ => hne) (j - u) (by omega)
  rwa [show u + (j - u) = j by omega] at this

/-- The first run's exits. -/
def NrOut (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first last : Nat) (A : Nat → Int64) (m' : MachineState) : Prop :=
  ∃ V',
    (m'.pc = A 674 ∧
      Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits first last = last ∧
      NlE t P T i (b.hash first) V' m'.data) ∨
    (m'.pc = A 591 ∧ ∃ u,
      Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits first last = u ∧
      first + 1 ≤ u ∧ u < last ∧ b.hits[b.lab[u]!]! ≠ b.hits[b.lab[first]!]! ∧
      NH t P T i b first u (b.hits[b.lab[first]!]!, u, P.n + 2, u, b.lab) V' m'.data)

section
variable [WellFormedLayout refineSgProg]

theorem nr_rloop (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first last : Nat) (hF : Fixed t P) (hl : last ≤ P.n)
    (hin : ∀ q, first ≤ q → q + 1 < last → P.level < b.ptn[q]!)
    (hend : b.ptn[last - 1]! ≤ P.level)
    (hlab : ∀ q < P.n, b.lab[q]! < P.n)
    (hk : ∀ q, first ≤ q → q < last → b.hits[b.lab[q]!]! ≤ P.n) :
    ∀ (k v : Nat) (V : BV) (m : MachineData), last - v ≤ k → first + 1 ≤ v → v < last →
      (∀ q, first + 1 ≤ q → q < v → b.hits[b.lab[q]!]! = b.hits[b.lab[first]!]!) →
      R552 t P T i b first v V m →
      Eventually (step1 refineSgProg.toExecutable)
        (NrOut t P T i b first last fun j => refineSgProg.toExecutable.addrOf (min j 1555))
        ⟨m, refineSgProg.toExecutable.addrOf 552⟩ := by
  intro k
  induction k with
  | zero => intro v V m hk' h1 h2; omega
  | succ k ih =>
    intro v V m hk' h1 h2 heq hR
    have hvn : v < P.n := by omega
    refine eventually_trans _ _ _ _ (nr_552 t P T i b first v V m hF hR hvn (hlab _ hvn)
      (hk v (by omega) h2) (hk first (Nat.le_refl _) (by omega))) ?_
    rintro ⟨m1, pc1⟩ ⟨hR1, ⟨hpc, he⟩ | ⟨hpc, hne⟩⟩
    · obtain rfl : pc1 = _ := hpc
      refine eventually_trans _ _ _ _ (nr_548 t P T i b first v V m1 hF hR1 hvn) ?_
      rintro ⟨m2, pc2⟩ (⟨hpc2, hp, hE⟩ | ⟨hpc2, hp, hR2⟩)
      · obtain rfl : pc2 = _ := hpc2
        have hvl : v + 1 = last := by
          rcases Nat.lt_or_ge (v + 1) last with hc | hc
          · exact absurd hp (Nat.not_le.2 (hin v (by omega) hc))
          · omega
        refine .done _ ⟨V, Or.inl ⟨rfl, ?_, hE⟩⟩
        refine firstRun_spec b.lab b.hits (u := last) (by omega) (Nat.le_refl _)
          (fun q hq1 hq2 => ?_) (Or.inl rfl)
        rcases Nat.lt_or_ge q v with h | h
        · exact heq q hq1 h
        · rw [show q = v by omega]; exact he
      · obtain rfl : pc2 = _ := hpc2
        have hvl : v + 1 < last := by
          rcases Nat.lt_or_ge (v + 1) last with hc | hc
          · exact hc
          · rw [show last - 1 = v by omega] at hend
            omega
        exact ih (v + 1) V m2 (by omega) (by omega) hvl (fun q hq1 hq2 => by
          rcases Nat.lt_or_ge q v with h | h
          · exact heq q hq1 h
          · rw [show q = v by omega]; exact he) hR2
    · obtain rfl : pc1 = _ := hpc
      refine eventually_trans _ _ _ _ (nr_558 t P T i b first v V m1 hF hR1 hvn (by omega)) ?_
      rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hH⟩
      obtain rfl : pc2 = _ := hpc2
      exact .done _ ⟨V2, Or.inr ⟨rfl, v,
        firstRun_spec b.lab b.hits (by omega) (by omega) heq (Or.inr hne), h1, h2, hne, hH⟩⟩

/-- **One insertion step** from the head at `j`. -/
theorem nr_step (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first u j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hH : NH t P T i b first j st V m) (hj : j < P.n)
    (hI : MInv P.n b.hits b.lab first u j st) (hkj : b.hits[b.lab[j]!]! ≤ P.n)
    (hfu : first < u) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 591 1555) ∧ P.level < b.ptn[j]! ∧
          NH t P T i b first (j + 1) (minStep b.hits first st j) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 614 1555) ∧ b.ptn[j]! ≤ P.level ∧
          NlM614 t P T i b first (j + 1) (minStep b.hits first st j) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 591⟩ := by
  have hlj : st.2.2.2.2[j]! < P.n := hI.labLt j hj
  have hw : b.hits[st.2.2.2.2[j]!]! ≤ P.n := by rw [hI.out j (Nat.le_refl _)]; exact hkj
  have hv2j : st.2.1 ≤ j := Nat.le_trans hI.v23 hI.v3j
  have fin : ∀ (V' : BV) (m' : MachineData),
      NS t P T i b first j (minStep b.hits first st j) V' m' →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => ∃ V',
          (m'.pc = refineSgProg.toExecutable.addrOf (min 591 1555) ∧ P.level < b.ptn[j]! ∧
            NH t P T i b first (j + 1) (minStep b.hits first st j) V' m'.data) ∨
          (m'.pc = refineSgProg.toExecutable.addrOf (min 614 1555) ∧ b.ptn[j]! ≤ P.level ∧
            NlM614 t P T i b first (j + 1) (minStep b.hits first st j) V' m'.data))
        ⟨m', refineSgProg.toExecutable.addrOf 586⟩ := fun V' m' hS => by
    refine eventually_trans _ _ _ _ (nr_586 t P T i b first j _ V' m' hF hS hj) ?_
    rintro ⟨m2, pc2⟩ h
    exact .done _ ⟨V', h⟩
  refine eventually_trans _ _ _ _ (nr_591 t P T i b first j st V m hF hH hj hlj hw hI.w1) ?_
  rintro ⟨m1, pc1⟩ ⟨hJ, ⟨hpc, he⟩ | ⟨hpc, hne⟩⟩
  · obtain rfl : pc1 = _ := hpc
    exact nr_599 t P T i b first j st V m1 hF hJ hj hI.v3j hI.v23 hI.size hI.labLt he
  · obtain rfl : pc1 = _ := hpc
    refine eventually_trans _ _ _ _ (nr_569 t P T i b first j st V m1 hF hJ hw hI.w2) ?_
    rintro ⟨m2, pc2⟩ ⟨hJ2, ⟨hpc2, he2⟩ | ⟨hpc2, hne2⟩⟩
    · obtain rfl : pc2 = _ := hpc2
      refine eventually_trans _ _ _ _ (nr_717 t P T i b first j st V m2 hF hJ2 hj hI.v3j hI.size
        hI.labLt hne he2) ?_
      rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hS⟩
      obtain rfl : pc3 = _ := hpc3
      exact fin V3 m3 hS
    · obtain rfl : pc2 = _ := hpc2
      refine eventually_trans _ _ _ _ (nr_572 t P T i b first j st V m2 hF hJ2 hw hI.w1) ?_
      rintro ⟨m3, pc3⟩ ⟨hJ3, ⟨hpc3, hl1⟩ | ⟨hpc3, hl1⟩⟩
      · obtain rfl : pc3 = _ := hpc3
        refine eventually_trans _ _ _ _ (nr_726 t P T i b first j st V m3 hF hJ3 hw hI.w2) ?_
        rintro ⟨m4, pc4⟩ ⟨hJ4, ⟨hpc4, hl2⟩ | ⟨hpc4, hl2⟩⟩
        · obtain rfl : pc4 = _ := hpc4
          refine fin V m4 ?_
          rw [nr_minStep_eq5 b.hits first st j hne hne2 hl1 hl2]
          exact hJ4.toNS
        · obtain rfl : pc4 = _ := hpc4
          refine eventually_trans _ _ _ _ (nr_729 t P T i b first j st V m4 hF hJ4 hj hv2j hI.size
            hI.labLt hw hne hne2 hl1 hl2) ?_
          rintro ⟨m5, pc5⟩ ⟨hpc5, V5, hS⟩
          obtain rfl : pc5 = _ := hpc5
          exact fin V5 m5 hS
      · obtain rfl : pc3 = _ := hpc3
        refine eventually_trans _ _ _ _ (nr_574 t P T i b first j st V m3 hF hJ3 hj hv2j
          (Nat.lt_of_lt_of_le hfu hI.uj) hI.size hI.labLt hw hI.w1 hne hne2 hl1) ?_
        rintro ⟨m4, pc4⟩ ⟨hpc4, V4, hS⟩
        obtain rfl : pc4 = _ := hpc4
        exact fin V4 m4 hS

/-- **The insertion loop**, from the head at `j` (started at `u`), by induction on `last - j`. -/
theorem nr_mloop (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first u last : Nat) (hF : Fixed t P) (hl : last ≤ P.n)
    (hin : ∀ q, first ≤ q → q + 1 < last → P.level < b.ptn[q]!)
    (hend : b.ptn[last - 1]! ≤ P.level)
    (hsz : b.lab.size = P.n) (hlab : ∀ q < P.n, b.lab[q]! < P.n)
    (hk : ∀ q, first ≤ q → q < last → b.hits[b.lab[q]!]! ≤ P.n) (hfu : first < u)
    (hne : b.hits[b.lab[u]!]! ≠ b.hits[b.lab[first]!]!) :
    ∀ (k j : Nat) (V : BV) (m : MachineData), last - j ≤ k → u ≤ j → j < last →
      NH t P T i b first j (nrfold b first u j) V m →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 614 1555) ∧ ∃ V',
          NlM614 t P T i b first last (nrfold b first u last) V' m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 591⟩ := by
  intro k
  induction k with
  | zero => intro j V m hk' h1 h2; omega
  | succ k ih =>
    intro j V m hk' h1 h2 hH
    have hI : MInv P.n b.hits b.lab first u j (nrfold b first u j) :=
      nr_minv (by omega) hsz hlab hl hk hne j h1 (by omega)
    refine eventually_trans _ _ _ _ (nr_step t P T i b first u j _ V m hF hH (by omega) hI
      (hk j (by omega) h2) hfu) ?_
    rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, hp, hH1⟩ | ⟨hpc, hp, hM⟩⟩
    · obtain rfl : pc1 = _ := hpc
      rw [← nrfold_succ b first u j h1] at hH1
      have hjl : j + 1 < last := by
        rcases Nat.lt_or_ge (j + 1) last with h | h
        · exact h
        · rw [show last - 1 = j by omega] at hend
          omega
      exact ih (j + 1) V1 m1 (by omega) (by omega) hjl hH1
    · obtain rfl : pc1 = _ := hpc
      rw [← nrfold_succ b first u j h1] at hM
      have hjl : j + 1 = last := by
        rcases Nat.lt_or_ge (j + 1) last with h | h
        · exact absurd hp (Nat.not_le.2 (hin j (by omega) h))
        · omega
      rw [hjl] at hM
      exact .done _ ⟨rfl, V1, hM⟩

end

/-- **`NtRunSeg`**: `MASH(first)`, the first run, and the three-way insertion. -/
theorem ntRunSeg : NtRunSeg := by
  intro _ t P T i b V m hF hH hp
  have hlab := nl_lab_lt hp.valid
  have hsz := nl_lab_sz hp.valid
  have hen := hp.en
  have hlt := hp.lt
  have hin : ∀ q, T[i]! ≤ q → q + 1 < b.cellend[T[i]!]! + 1 → P.level < b.ptn[q]! :=
    fun q h1 h2 => hp.cell.2.2.1 q h1 (by omega)
  have hend : b.ptn[b.cellend[T[i]!]! + 1 - 1]! ≤ P.level := by
    have := hp.cell.2.2.2
    rwa [show T[i]! + (b.cellend[T[i]!]! + 1 - T[i]!) - 1 = b.cellend[T[i]!]! + 1 - 1 by omega]
      at this
  have hk : ∀ q, T[i]! ≤ q → q < b.cellend[T[i]!]! + 1 → b.hits[b.lab[q]!]! ≤ P.n :=
    fun q h1 h2 => hp.hk q h1 (by omega)
  refine eventually_trans _ _ _ _ (nr_525 t P T i b V m hF hH hp) ?_
  rintro ⟨m1, pc1⟩ ⟨hpc, V1, hR⟩
  obtain rfl : pc1 = _ := hpc
  refine eventually_trans _ _ _ _ (nr_rloop t P T i b T[i]! (b.cellend[T[i]!]! + 1) hF
    (by omega) hin hend hlab hk _ (T[i]! + 1) V1 m1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
    (fun q h1 h2 => absurd h2 (by omega)) hR) ?_
  rintro ⟨m2, pc2⟩ ⟨V2, ⟨hpc2, hfr, hE⟩ | ⟨hpc2, u, hu, h1, h2, hne, hH2⟩⟩
  · obtain rfl : pc2 = _ := hpc2
    exact .done _ ⟨V2, Or.inl ⟨rfl, hfr, hE⟩⟩
  · obtain rfl : pc2 = _ := hpc2
    have hH2' : NH t P T i b T[i]! u (nrfold b T[i]! u u) V2 m2 := by
      rw [nrfold_self]; exact hH2
    refine eventually_trans _ _ _ _ (nr_mloop t P T i b T[i]! u (b.cellend[T[i]!]! + 1) hF
      (by omega) hin hend hsz hlab hk (by omega) hne _ u V2 m2 (Nat.le_refl _) (Nat.le_refl _) h2
      hH2') ?_
    rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hM⟩
    obtain rfl : pc3 = _ := hpc3
    exact .done _ ⟨V3, Or.inr ⟨rfl, u, hu, by omega, hM⟩⟩

end Track4.Sp.Fn.RefineSg
