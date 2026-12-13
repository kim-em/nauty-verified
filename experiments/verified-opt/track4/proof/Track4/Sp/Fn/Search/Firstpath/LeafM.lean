import Track4.Sp.Fn.Search.Firstpath.LeafL
import Track4.Sp.Fn.Search.Firstpath.Body

/-!
# `firstpathnode0`'s leaf path: the leaf obligation

`leaf_obl : LeafObl dR G S level`: from `AtTgt` at index 383 (`numcells == n`), `leaf_run` to
285 and the epilogue `epi_proc`; the statics become `firstterminal level`'s (`lv_ft`), the node
returns `.unwind (level - 1) false` and emits nothing (`hexNode_leaf`, `emWords_leaf`).
`bssOf`'s `getcanon = 1`, `userlevelproc = 0` and `usercanonproc = 0` discharge the leaf path's
unreached branches and calls.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (OutState)

set_option maxHeartbeats 4000000 in
/-- **The leaf obligation** of `body_first`. -/
theorem leaf_obl (dR : Nat) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc) (level : Nat) :
    LeafObl dR G S level := by
  intro E st nc chain0 O R s os Gp hD hD' _ hrdi _ hrdx h1 hln hnok _ hncv hA hT hNK
  obtain ⟨b, chain, nd, hnd, hok, htk, hB, hsv, -, -, hv08, -, -, -, -, hrsp, hdf, -, hr13, -,
    hrbx, hrbp, hr12, hrcx⟩ := hA
  have hD136 : 136 ≤ E.D := by rw [hD]; simp only [nodeStack, nodeK]; omega
  have hlen : level ≤ chain.length := by
    have := (List.getElem?_eq_some_iff.1 hnd).1; omega
  have hm0 := body_ns hB
  obtain ⟨hsi, hSok, fr, frs, hm1⟩ := NautyStatics.openLV hm0
  have eY : ∀ (L H F O : Mem 64 → Prop), (L ⋆ (H ⋆ (F ⋆ O))) = (F ⋆ ((L ⋆ H) ⋆ O)) := by
    intro L H F O; ac_rfl
  rw [eY] at hm1
  have hrun := leaf_run E.a b s S _ _ _ _ _ _ _ _ _ level hln hSok.nlt hSok.n0 h1 rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hrsp (hrbx.trans hrdx) hrbp hr12 hrcx (by rw [hr13]; exact hrdi) hv08 hm1
  obtain ⟨e1, -, -, -, -, hft⟩ := loop_bridge G hSok.n0 hSok.nlt hnok
  have hvP : (vP (ctxOf G) level nc st).1 = n := e1.symm.trans hncv
  unfold NodeK at hNK
  rw [hexNode_leaf (ctxOf G) level nc st hln hvP,
    emWords_leaf (ctxOf G) level nc st h1 hln hvP] at hNK
  refine run020 hrun hT ?_
  rintro ⟨t, pc⟩ ⟨hpc, rsp1, df1, rax1, hm2⟩ hT1
  simp only at hpc rsp1 df1 rax1 hm2 hT1
  subst hpc
  have hm3 : t.dmem =⋆ LV S n (ftB (bssOf S n (ctOf (ctxOf G) level nc st).2.2.2 false
      (chainHead chain) fr) level) (ftT (statsOf (ctOf (ctxOf G) level nc st).2.2.2 true frs) level)
      (arrInt (ctOf (ctxOf G) level nc st).2.2.2.lab)
      (lcp (arrInt (ctOf (ctxOf G) level nc st).2.2.2.lab)
        (arrInt (ctOf (ctxOf G) level nc st).2.2.2.firstlab) n)
      (lcp (arrInt (ctOf (ctxOf G) level nc st).2.2.2.lab)
        (arrInt (ctOf (ctxOf G) level nc st).2.2.2.canonlab) n)
      (ftFC (arrInt (ctOf (ctxOf G) level nc st).2.2.2.firstcode) level)
      (ftCC (arrInt (ctOf (ctxOf G) level nc st).2.2.2.firstcode)
        (arrInt (ctOf (ctxOf G) level nc st).2.2.2.canoncode) level)
      (upd (intsZ (ctOf (ctxOf G) level nc st).2.2.2.firsttc) (level + 1) (-1))
      (LOth S (ctxOf G) (ctOf (ctxOf G) level nc st).2.2.2 chain ⋆
        ((Heap ⋆ (OutState os.out O ⋆ R)) ⋆ ((frameR E.a).At b ⋆ Outer E))) := by
    rw [eY]
    unfold LV at hm2 ⊢
    rw [lcp_full, lcp_full]
    exact hm2
  have hm4 := NautyStatics.closeLV (sinv_ft hsi hln hSok.nlt) hSok (lv_ft hsi hln hm3)
  have hB1 : Body E b (NautyStatics S (ctxOf G)
      (Hex.GraphIso.Nauty.firstterminal level (ctP (ctxOf G) level nc st).2.2.2) false false chain ⋆
      (Heap ⋆ (OutState os.out O ⋆ R))) t := by
    rw [← NautyStatics_same hft]; exact ns_body hm4
  refine epi_proc E b _ t os Gp hD136 hD' (by rw [rsp1]; exact hrsp) hsv (by rw [df1]; exact hdf)
    hB1 hT1 fun s1 hRet hrax hT2 => ?_
  refine hNK os s1 chain rfl hlen hok htk ?_ ?_ ?_ hT2
  · simpa [exitValue, decimalLines] using hRet
  · rw [hrax, rax1]
    simp only [exitValue, BitVec.ofInt_natCast]
  · intro tg sh e
    cases e
    omega

/-- **`firstpathnode0`'s body with no leaf premise**: `body_first_at` with `leaf_obl`. -/
theorem body_first_full {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k)
    (S : SLoc) :
    ∀ level, level ≤ n → NodesAt dR G S (level + 1) →
      ∀ st nc chain O R ra, nodeSpec dR G true S st level nc chain O R ra :=
  body_first_at dR hdR hDB G S fun level _ => leaf_obl dR G S level

end Track4.Sp.Search.Firstpath
