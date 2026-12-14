import Track4.Sp.Fn.Nauty.FrontG
import Track4.Sp.Fn.Nauty.BackRoot
import NautyVerified.Spec.SparseFirstStore

/-!
# `nauty()`'s contract

`sparse_nauty_spec`: from the root node's contracts (`NodesAt dispatchDepth G S 1` for every
location record `S`) and the sparse dispatch bundle, `nauty()` meets `nautyContract`.
`front_call` reaches the root node's call; the node's contract runs it; `bk_top` runs from its
return to `nauty()`'s. `fh_store`: the root node installs the canonical store
(`Sparse.Store`), whence `updatecan_sg`'s `LabOk` and `Fits` (in `bk_top`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search
open Track4.Sp.IO (OutState)
open Track4.Sp.Dispatch (dispatchDepth)
open Track4.SparseDispatch (SparseDispatchBundle)

/-- **The root node installs the canonical store**: `nauty()`'s first-path call at level 1 from
the initial state (`sparseNodeOk_root`) is the renamed image of HexGraphIso's run from the
blank store with identity orbits (`Generic.node_sound` at `sparseInfPolicy`), which does not
run out of fuel (`sparseNodeOk_noFuel`), so `sparse_first_store` applies; the renaming
(`twG`) keeps `canong`, `canonlab` and `samerows`. -/
theorem fh_store {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (hn0 : 0 < n)
    (hn : n < 2 ^ 30) :
    Hex.GraphIso.Nauty.Sparse.Store (ctxOf G)
      (hexNode true (ctxOf G) 1 (rootCells G) (rootSt G)).2 := by
  have hinf : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega
  have h0 := NautyVerified.Spec.SearchInf.sparseNodeOk_root G hn0
  have hne := NautyVerified.Spec.SearchInf.sparseNodeOk_noFuel hn0 hinf h0 100 (by omega)
  obtain ⟨t, st₂, heq, hl, hok, hinv, hfirst, -⟩ := h0
  obtain ⟨horb, hag⟩ := hfirst rfl
  obtain ⟨-, himp⟩ := Hex.GraphIso.Nauty.Generic.node_sound
    (NautyVerified.Spec.SearchInf.sparseInfPolicy (G := G) (tcLevel := 100)
      (B := NautyVerified.Spec.SearchInf.nautyInfinity) hn0 hinf)
    true (n + 3 - 1) 1 (rootCells G) st₂ ⟨hl, hok⟩
  obtain ⟨-, hfirstP⟩ := himp hinv
  obtain ⟨t', heqr, -, -⟩ := hfirstP rfl t horb hag
  have hb : st₂.canong.toRows =
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G.graph).blank :=
    (congrArg (fun s => s.canong.toRows) heq).symm
  have e : hexNode true (ctxOf G) 1 (rootCells G) (rootSt G) =
      Hex.GraphIso.Nauty.Generic.node true (.ofGraph G.graph : Hex.GraphIso.Nauty.Sparse.Graph n)
        NautyVerified.Spec.SearchInf.nautyInfinity 100 (n + 3 - 1) 1 (rootCells G)
        (NautyVerified.Spec.SearchInf.twG (NautyVerified.Spec.SearchInf.phi (n + 2)
          NautyVerified.Spec.SearchInf.nautyInfinity) t st₂) := by
    rw [← heq]
  rw [heq, heqr] at hne
  rw [e, heqr]
  exact (NautyVerified.Spec.SearchInf.sparse_first_store hn0 hl hok horb hb hne).congr rfl rfl rfl

set_option maxHeartbeats 4000000 in
/-- **`nauty()` meets its contract**, given the sparse dispatch bundle and the root node's
contracts. -/
theorem sparse_nauty_spec {UA : Prop} (hDB : SparseDispatchBundle UA) {n k : Nat}
    (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po sb pc ws : BitVec 64) (capD M : Nat) (outf : Int)
    (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64)
    (hN : ∀ S, NodesAt dispatchDepth G S 1) :
    nautyContract G sg L pl pp po sb pc ws capD M outf O R ra := by
  intro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hT, hro, hr1, hn0, hnM, hM, hc,
    hpl4, hpl, hpp, hpo, hpc0, hpc, hws⟩
  have h1 := front_call hDB G os t ra sg L pl pp po sb pc ws capD M outf O R hm hal hdf hrdi hrsi
    hrdx hrcx hr8 hr9 ⟨hT, hro, hr1⟩ hn0 hnM hM hc hpp hpo hpc0 hpc hws ⟨hpl4, hpl⟩
  refine eventually_trans _ _ _ _ h1 fun σ ⟨hx, hpc1, ho, p0, p1, p2, p3, p4, p5, p6, p7, p8, cl,
    fv, fr, hpre, hbf, hsp, hrbp⟩ => ?_
  obtain ⟨⟨d, pc1⟩, os1, ex1⟩ := σ
  simp only at hx hpc1 ho hpre hsp hrbp
  subst hx hpc1 os1
  have h2 := hN (frontS sg L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8) true (rootSt G)
    (rootCells G) [] O _ (A 599) os d hpre
  refine eventually_trans _ _ _ _ h2 fun σ ⟨hx2, hpc2, hstd, ⟨chain', _, _, _, hret⟩, hrax, hunw,
    hT2⟩ => ?_
  obtain ⟨⟨e, pc2⟩, os2, ex2⟩ := σ
  simp only at hx2 hpc2 hstd hret hrax hunw hT2
  subst hx2 hpc2
  obtain ⟨hesp, hedf, hsv, hem⟩ := hret
  obtain ⟨kk, hkk, hraxk⟩ := bk_kk _ _ hrax hunw
  have hn30 : n < 2 ^ 30 := by omega
  rw [hsp] at hem
  have h3 := bk_top hDB e os2 t ra (frontS sg L pl pp po sb pc cl ws capD M n p1 p2 p3 p4 p5 p6 p7 p8)
    (ctxOf G) _ _ chain' _ fv outf fr _ R t.regs.rsp.toBitVec kk hem
    (by rw [hesp, hsp]; bv_omega) hedf (by rw [hsv.2.1]; exact hrbp) hraxk hkk hbf rfl hal
    (by omega) (fh_store G hn0 hn30) hT2
  refine eventually_weaken _ _ _ _ (fun σ ⟨hx, hpc3, ho3, hret3, hT3⟩ =>
    ⟨hx, hpc3, by rw [ho3]; exact hstd, ?_, hT3⟩) h3
  rw [ho3]
  exact hret3

end Track4.Sp.Fn.NautyBody
