import Track4.Sp.Fn.RefineSg.TrivLRL

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: after the partition (883 -> 954)

`tl_883`: from the write-back's entry `TLR0` to the loop bottom `TLH` of `cellT` (the reverse
write-back `tl_883r`, then the split bookkeeping `tl_900g`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem tl_883 [WellFormedLayout refineSgProg] (t : MachineData) (P : RP) (L : Array Nat) (q : Nat)
    (u : RefineSt P.n) (first : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hCF : TLF P u first) (hqn : (cellT P.level 1 first u).queue.size ≤ P.n)
    (hR : TLR0 t P L q u first V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 954 1555) ∧
        ∃ V', TLH t P L q (cellT P.level 1 first u) V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 883⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tl_pz_bounds hCF
  have hen := hCF.en
  have hpos := hR.pos
  obtain ⟨r1, r2, r3⟩ := tl_ra_inv (tlpz u first).2.1 (tlpz u first).2.2 (tlpz u first).1
    u.cellstart h1 h2 h4 hCF.css (tlpz u first).2.2.size (Nat.le_refl _) (by omega)
  rw [tl_cell_eq] at hqn ⊢
  refine eventually_trans _ _ _ _ (tl_883r t P L q u first V s hF hCF hR) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, V1, hQ⟩
  simp only at hpc1; subst hpc1
  exact tl_900g t P L q (midSt 1 first u) first (tlpz u first).2.1 (tlpz u first).2.2.size V1 s1 hF
    hQ r2 r3 hCF.ptns h5 (by omega) hpos hqn

end Track4.Sp.Fn.RefineSg
