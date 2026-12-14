import Track4.Sp.Fn.RefineSg.DistCRunB

/-!
# `CellSeg`: the first run, assembled (238 → 226 / 291)

`fr_loop`: from the run's head (255), by induction on `last - v2`; `fr_run`: from 238. The cell
`[first, last)` is given by its `ptn` (`hin`, `hend`). Either the run is the whole cell
(`firstRun = last`, back to 226 with `v1 := last`) or it ends at `u` with a different key and the
insertion starts at `u` (291).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (firstRun_spec)

/-- The first run's exits. -/
def FROut (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat)
    (A : Nat → Int64) (m' : MachineState) : Prop :=
  ∃ V',
    (m'.pc = A 226 ∧
      Hex.GraphIso.Nauty.Sparse.CountSort.firstRun s.lab s.hits first last = last ∧
      DM t P (s.hash first) V' m'.data ∧
      m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last) ∨
    (m'.pc = A 291 ∧ ∃ u,
      Hex.GraphIso.Nauty.Sparse.CountSort.firstRun s.lab s.hits first last = u ∧
      first + 1 ≤ u ∧ u < last ∧ s.hits[s.lab[u]!]! ≠ s.hits[s.lab[first]!]! ∧
      MH t P s first u (s.hits[s.lab[first]!]!, u, P.n + 2, u, s.lab) V' m'.data)

section
variable [WellFormedLayout refineSgProg]

theorem fr_loop (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat)
    (hF : Fixed t P) (hl : last ≤ P.n)
    (hin : ∀ q, first ≤ q → q + 1 < last → P.level < s.ptn[q]!)
    (hend : s.ptn[last - 1]! ≤ P.level)
    (hlab : ∀ q < P.n, s.lab[q]! < P.n) (hhits : ∀ v < P.n, s.hits[v]! ≤ P.n) :
    ∀ (k v2 : Nat) (V : BV) (m : MachineData), last - v2 ≤ k → first + 1 ≤ v2 → v2 < last →
      (∀ q, first + 1 ≤ q → q < v2 → s.hits[s.lab[q]!]! = s.hits[s.lab[first]!]!) →
      R255 t P s first v2 V m →
      Eventually (step1 refineSgProg.toExecutable)
        (FROut t P s first last fun j => refineSgProg.toExecutable.addrOf (min j 1555))
        ⟨m, refineSgProg.toExecutable.addrOf 255⟩ := by
  intro k
  induction k with
  | zero => intro v2 V m hk h1 h2; omega
  | succ k ih =>
    intro v2 V m hk h1 h2 heq hR
    have hv2n : v2 < P.n := by omega
    have hfn : first < P.n := by omega
    refine eventually_trans _ _ _ _ (fr_255 t P s first v2 V m hF hR hv2n (hlab _ hv2n)
      (hhits _ (hlab _ hv2n)) (hhits _ (hlab _ hfn))) ?_
    rintro ⟨m1, pc1⟩ ⟨hR1, ⟨hpc, he⟩ | ⟨hpc, hne⟩⟩
    · obtain rfl : pc1 = _ := hpc
      refine eventually_trans _ _ _ _ (fr_249 t P s first v2 V m1 hF hR1 hv2n) ?_
      rintro ⟨m2, pc2⟩ (⟨hpc2, hp, hD2, h13⟩ | ⟨hpc2, hp, hR2⟩)
      · obtain rfl : pc2 = _ := hpc2
        have hvl : v2 + 1 = last := by
          rcases Nat.lt_or_ge (v2 + 1) last with hc | hc
          · exact absurd hp (Nat.not_le.2 (hin v2 (by omega) hc))
          · omega
        refine .done _ ⟨V, Or.inl ⟨rfl, ?_, hD2, by rw [h13, hvl]⟩⟩
        refine firstRun_spec s.lab s.hits (u := last) (by omega) (Nat.le_refl _) (fun q hq1 hq2 => ?_)
          (Or.inl rfl)
        rcases Nat.lt_or_ge q v2 with h | h
        · exact heq q hq1 h
        · rw [show q = v2 by omega]; exact he
      · obtain rfl : pc2 = _ := hpc2
        have hvl : v2 + 1 < last := by
          rcases Nat.lt_or_ge (v2 + 1) last with hc | hc
          · exact hc
          · rw [show last - 1 = v2 by omega] at hend
            omega
        exact ih (v2 + 1) V m2 (by omega) (by omega) hvl (fun q hq1 hq2 => by
          rcases Nat.lt_or_ge q v2 with h | h
          · exact heq q hq1 h
          · rw [show q = v2 by omega]; exact he) hR2
    · obtain rfl : pc1 = _ := hpc
      refine eventually_trans _ _ _ _ (fr_259 t P s first v2 V m1 hF hR1 hv2n (by omega)
        (hin (v2 - 1) (by omega) (by omega))) ?_
      rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hH⟩
      obtain rfl : pc2 = _ := hpc2
      exact .done _ ⟨V2, Or.inr ⟨rfl, v2,
        firstRun_spec s.lab s.hits (by omega) (by omega) heq (Or.inr hne), h1, h2, hne, hH⟩⟩

/-- **The first run** from 238. -/
theorem fr_run (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hC : C238 t P s first V m) (hl : last ≤ P.n)
    (hfl : first + 1 < last)
    (hin : ∀ q, first ≤ q → q + 1 < last → P.level < s.ptn[q]!)
    (hend : s.ptn[last - 1]! ≤ P.level)
    (hlab : ∀ q < P.n, s.lab[q]! < P.n) (hhits : ∀ v < P.n, s.hits[v]! ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (FROut t P s first last fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨m, refineSgProg.toExecutable.addrOf 238⟩ := by
  refine eventually_trans _ _ _ _ (fr_238 t P s first V m hF hC (hlab _ (by omega))) ?_
  rintro ⟨m1, pc1⟩ ⟨hpc, V1, hR⟩
  obtain rfl : pc1 = _ := hpc
  exact fr_loop t P s first last hF hl hin hend hlab hhits _ (first + 1) V1 m1 (Nat.le_refl _)
    (Nat.le_refl _) hfl (fun q h1 h2 => absurd h2 (by omega)) hR

end

end Track4.Sp.Fn.RefineSg
