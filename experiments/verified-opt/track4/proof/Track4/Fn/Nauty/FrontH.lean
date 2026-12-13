import Track4.Fn.Nauty.FrontG
import Track4.Fn.Nauty.BackRoot
import Track4.Fn.Harness.MainPure

/-!
# `nauty()`'s contract

`dense_nauty_spec`: from the root node's contracts (`NodesAt dispatchDepth G S 1` for every
location record `S`), `nauty()` meets `nautyContract`. `front_call` reaches the root node's call;
the node's contract runs it; `bk_top` runs from its return to `nauty()`'s.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Fn.NautyBody

open Track4.NautyState Track4.NautyTop Track4.Dense Track4.Search
open Track4.IO (OutState)
open Track4.Dispatch (dispatchDepth)

/-- The root's canonical labelling is a permutation of `0 .. n-1`. -/
theorem fh_canonlab {n k : Nat} (G : Hex.GraphIso.Colored n k) (hn0 : 0 < n)
    (hmax : n ≤ NautyVerified.Statement.maxN) :
    (∀ i < n, (Track4.Fn.Harness.DN.rootRes G).2.canonlab[i]! < n) ∧
    (∀ u < n, ∃ i < n, (Track4.Fn.Harness.DN.rootRes G).2.canonlab[i]! = u) := by
  have hfin := Track4.Fn.Harness.MainPure.finish_rootRes G hn0 hmax
  have hcl : (Track4.Fn.Harness.DN.rootRes G).2.canonlab =
      (Hex.GraphIso.Nauty.runColoredTraced G).result.canonlab :=
    congrArg (fun T => T.result.canonlab) hfin
  rw [hcl]
  refine ⟨fun i hi => Hex.GraphIso.Nauty.cellsReach_lt (Hex.GraphIso.Nauty.canonlab_cellsReach G) i hi,
    fun u hu => ?_⟩
  have hsz : (Hex.GraphIso.Nauty.runColoredTraced G).result.canonlab.size = n :=
    Hex.GraphIso.Nauty.canonlab_size G
  have hp := Hex.GraphIso.Nauty.canonlab_perm_range G
  have hmem : u ∈ (Hex.GraphIso.Nauty.runColoredTraced G).result.canonlab.toList :=
    (List.Perm.mem_iff hp).2 (List.mem_range.2 hu)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hmem
  rw [Array.length_toList] at hi
  refine ⟨i, by omega, ?_⟩
  rw [getElem!_pos _ i hi]
  simpa using he

set_option maxHeartbeats 4000000 in
/-- **`nauty()` meets its contract**, given the root node's contracts. -/
theorem dense_nauty_spec {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp po sb pc ws : BitVec 64) (capD M : Nat) (outf : Int)
    (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64)
    (hN : ∀ S, NodesAt dispatchDepth G S 1) :
    nautyContract G g gw pl pp po sb pc ws capD M outf O R ra := by
  intro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hT, hro, hr1, hn0, hnM, hM, hc, hg,
    hpl, hpp, hpo, hpc0, hpc, hws⟩
  have h1 := front_call G os t ra g gw pl pp po sb pc ws capD M outf O R hm hal hdf hrdi hrsi hrdx
    hrcx hr8 hr9 ⟨hT, hro, hr1⟩ hn0 hnM hM hc hg hpp hpo hpc0 hpc hws
  refine eventually_trans _ _ _ _ h1 fun σ ⟨hx, hpc1, ho, p0, p1, p2, p3, p4, p5, p6, p7, p8, fv,
    fr, hpre, hbf, hsp, hrbp⟩ => ?_
  obtain ⟨⟨d, pc1⟩, os1, ex1⟩ := σ
  simp only at hx hpc1 ho hpre hsp hrbp
  subst hx hpc1 os1
  have h2 := hN (frontS g gw pl pp po sb pc ws capD M n p1 p2 p3 p4 p5 p6 p7 p8) true (rootSt G)
    (rootCells G) [] O _ (A 599) os d hpre
  refine eventually_trans _ _ _ _ h2 fun σ ⟨hx2, hpc2, hstd, ⟨chain', _, _, _, hret⟩, hrax, hunw,
    hT2⟩ => ?_
  obtain ⟨⟨e, pc2⟩, os2, ex2⟩ := σ
  simp only at hx2 hpc2 hstd hret hrax hunw hT2
  subst hx2 hpc2
  obtain ⟨hesp, hedf, hsv, hem⟩ := hret
  obtain ⟨kk, hkk, hraxk⟩ := bk_kk _ _ hrax hunw
  have hmax : n ≤ NautyVerified.Statement.maxN := by
    show n ≤ 65536; omega
  obtain ⟨hcl, hcls⟩ := fh_canonlab G hn0 hmax
  rw [hsp] at hem
  have h3 := bk_top e os2 t ra (frontS g gw pl pp po sb pc ws capD M n p1 p2 p3 p4 p5 p6 p7 p8)
    (ctxOf G) _ _ chain' _ fv outf fr _ R t.regs.rsp.toBitVec kk hem
    (by rw [hesp, hsp]; bv_omega) hedf (by rw [hsv.2.1]; exact hrbp) hraxk hkk hbf rfl hal
    (by omega) hpc hcl hcls hT2
  refine eventually_weaken _ _ _ _ (fun σ ⟨hx, hpc3, ho3, hret3, hT3⟩ =>
    ⟨hx, hpc3, by rw [ho3]; exact hstd, ?_, hT3⟩) h3
  rw [ho3]
  exact hret3

end Track4.Fn.NautyBody
