import Track4.Fn.T3Refine.Init

/-!
# D15-IU: one nonsingleton cell of the list build, from `.Linit_ns` back to `.Linit`

`ini_cellStep`: at `.Linit_ns` (`kInitScan`) with `rax = cell1`, `level < ptn[cell1]`: the scan
(`ini_ns`), the cellend store and the link (`ini_cellE`), back at `.Linit` (`kInit`) with
`rax = cell2 + 1` and the count of one step of `buildE`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3Prog]

theorem ini_cellStep (t : MachineData) (P : TP) (hP : Fx P) (s : St) (fr : SF → Int)
    (d : MachineData) (k cell1 prev : Nat) (ha : At t P s fr d) (hm : MapT P d)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) (hc1 : cell1 < P.n)
    (hp : prev < P.n) (hpt : (P.level : Int) < s.ptn cell1)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 cell1)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 prev) (h8 : d.regs.r8.toBitVec = P.pnc) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kInit ∧
      ∃ cell2 prev' count' fr', cell1 < cell2 ∧ cell2 < P.n ∧ prev' < P.n ∧
        buildE P.par s.ptn (k + 1) cell1 prev s.count = buildE P.par s.ptn k (cell2 + 1) prev' count' ∧
        At t P { s with count := count' } fr' st.data ∧ MapT P st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (cell2 + 1) ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 prev' ∧ st.data.regs.r8.toBitVec = P.pnc)
      ⟨d, tA kInitScan⟩ := by
  refine eventually_trans _ _ _ _ (ini_ns t P s fr hP hpI hlast cell1 d hc1 hpt ha hm hax) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, hr2, hme2, hro2, hdf2⟩
  obtain rfl : pc2 = tA kInitCell := hpc
  simp only at hr2 hme2 hro2 hdf2
  obtain ⟨hs1, hs2, hs3, -⟩ :=
    cellEnd_spec s.ptn P.level P.n hlast (P.n - cell1) cell1 hc1 (Nat.le_refl _)
  generalize hc2 : cellEnd s.ptn (↑P.level) (P.n - cell1) cell1 = cell2 at hr2 hs1 hs2 hs3
  have hne : cell2 ≠ cell1 := by rintro rfl; omega
  have ha2 : At t P s fr d2 := ha.ini_congr (by rw [hr2]) hdf2 hro2 hme2
  have hm2 : MapT P d2 := hm.congr (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])
  refine eventually_weaken _ _ _ _ ?_ (ini_cellE t P s fr d2 cell1 cell2 prev hP ha2 hm2 hc1 hs2 hs1
    hne hp (by rw [hr2]; exact hax) (by rw [hr2]) (by rw [hr2]; exact hdx) (by rw [hr2]; exact h8))
  rintro ⟨d3, pc3⟩ ⟨hpc, hax3, h83, hm3, hcase⟩
  refine ⟨hpc, ?_⟩
  rcases hcase with ⟨hne', hn0, fr3, ha3, hdx3⟩ | ⟨hne', h0, fr3, ha3, hdx3⟩
  · refine ⟨cell2, cell1, _, fr3, by omega, hs2, hc1, ?_, ha3, hm3, hax3, hdx3, h83⟩
    rw [buildE]; simp only [TP.par_n, TP.par_level, hc2, if_pos hc1]; rw [if_pos hne', if_pos hn0]
  · refine ⟨cell2, prev, _, fr3, by omega, hs2, hp, ?_, ha3, hm3, hax3, hdx3, h83⟩
    rw [buildE]; simp only [TP.par_n, TP.par_level, hc2, if_pos hc1]
    rw [if_pos hne', if_neg (by omega)]

end Track3.Refine
