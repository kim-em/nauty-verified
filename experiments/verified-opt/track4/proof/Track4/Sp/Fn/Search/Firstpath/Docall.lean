import Track4.Sp.Fn.Search.Firstpath.Area

/-!
# A node's `doref` call (shared by `firstpathnode0` and `othernode0`)

`doref_call`: at `doref`'s entry (return-address cell `r`), with the statics `NautyStatics … st`,
the twelve pushed area cells at `r + 8`, the reservation, the three locals `*numcells` (`pnc`,
holding `nc`), `qinvar` (`pq`) and `code` (`pcode`), the heap and a frame `W`, the call returns
with the statics at `{st with lab, ptn, active}` of HexGraphIso's `refine ctx level st.lab st.ptn
st.active nc` (`rs`), `*numcells = rs.numcells`, `qinvar = 0`, `code = rs.longcode`, the area
96 owned bytes again. It does not mention either node's frame. The refinement procedure is the
dispatch bundle's `refine_sg` (`S.refineFn`, `Dispatch.refineFn_contract`), at depth `dR`
(`= refineSgD`, `hD.dR_eq`). Sparse: `refine_sg` also needs `SRefinePre` (`hspre`).
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.RefineC Track4.Sp.Search.Firstpath
open Hex.GraphIso.Nauty (VSet)

/-- The state after a node's refinement (with `st` already counting the node). -/
abbrev refSt {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Search n :=
  let rs := Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc
  { st with lab := rs.lab, ptn := rs.ptn, active := rs.active }

set_option maxHeartbeats 4000000 in
/-- **A node's `doref` call.** -/
theorem doref_call {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hD : Dispatch.DispatchBundle UA dR dR) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (level nc : Nat)
    (pnc pq pcode : BitVec 64) (vs : Nat → Int) (W : Mem 64 → Prop) (ra : Int64)
    (os : OS) (t : MachineData) (G : Proc → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec + 8) vs 12 ⋆ (Reserve (176 + dR) t.regs.rsp.toBitVec ⋆
        (cell 4 pnc nc ⋆ (Owned 4 pq ⋆ (Owned 4 pcode ⋆ (Heap ⋆ W))))))))
    (h0 : BitVec.ofInt 64 (vs 0) = BitVec.ofInt 64 (ptr S.pWP))
    (h1 : BitVec.ofInt 64 (vs 1) = BitVec.ofInt 64 (ptr S.pA))
    (h2 : BitVec.ofInt 64 (vs 2) = pcode)
    (h3 : BitVec.ofInt 64 (vs 3) = BitVec.ofInt 64 S.refineFn)
    (h4 : BitVec.ofInt 64 (vs 4) = BitVec.ofInt 64 0)
    (h9 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ vs 9 = c.toInt)
    (h10 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs 10 = c.toInt)
    (hrdi : t.regs.rdi.toBitVec = S.g) (hrsi : t.regs.rsi.toBitVec = S.lab)
    (hrdx : t.regs.rdx.toBitVec = S.ptn)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr8 : t.regs.r8.toBitVec = pnc) (hr9 : t.regs.r9.toBitVec = pq) (hT : Tabs t)
    (hl1 : 1 ≤ level) (hln : level ≤ n) (hnc : nc ≤ n) (hsi : SInv (refSt ctx level nc st))
    (hspre : SRefinePre n level st.lab st.ptn st.active nc)
    (hk : ∀ os' s, os' = os → s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → s.df = false →
      SavedRegs t s → Tabs s →
      (s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve (176 + dR) t.regs.rsp.toBitVec ⋆
        (Owned 96 (t.regs.rsp.toBitVec + 8) ⋆ (NautyStatics S ctx (refSt ctx level nc st) pre nsp
          chain ⋆ (cell 4 pnc (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active
            nc).numcells ⋆ (cell 4 pq 0 ⋆ (cell 4 pcode (Track4.Sp.Hx.refine ctx level
              st.lab st.ptn st.active nc).longcode ⋆ (Heap ⋆ W)))))))) →
      Eventually (Proc.step sparseImage) G ⟨⟨s, ra⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨t, Fn.sparseDoref⟩, os, none⟩ := by
  obtain rfl := hD.dR_eq
  generalize hr : t.regs.rsp.toBitVec = r at hm hal hk
  -- the statics, cut
  have hm1 : t.dmem =⋆ RetCell ra r ⋆ (Reserve (176 + refineSgD) r ⋆ (CellsAt 8 (r + 8) vs 12 ⋆
      (NautyStatics S ctx st pre nsp chain ⋆ (cell 4 pnc nc ⋆ (Owned 4 pq ⋆ (Owned 4 pcode ⋆
        (Heap ⋆ W))))))) := fp_conv (by ac_rfl) hm
  obtain ⟨hsi0, hok, hm2⟩ := statics_ref (R := RetCell ra r ⋆ (Reserve (176 + refineSgD) r ⋆
    (CellsAt 8 (r + 8) vs 12 ⋆ (cell 4 pnc nc ⋆ (Owned 4 pq ⋆ (Owned 4 pcode ⋆ (Heap ⋆ W)))))))
    (fp_conv (by ac_rfl) hm1)
  have hm3 : t.dmem =⋆ CellsAt 8 (r + 8) vs 12 ⋆ (RetCell ra r ⋆ (Reserve (176 + refineSgD) r ⋆
      (RefV S ctx st.lab st.ptn st.active ⋆ (RefQ S ctx st pre nsp chain ⋆ (cell 4 pnc nc ⋆
        (Owned 4 pq ⋆ (Owned 4 pcode ⋆ (Heap ⋆ W)))))))) := fp_conv (by ac_rfl) hm2
  have hm4 := area_dargs (pcnt := S.pWP) (pact := S.pA) (M := S.M) (n := n) hm3 h0 h1 h2 h4 h9 h10
  have hpre : RefinePre n S.M level st.lab st.ptn nc := by
    have hp := hsi0.partOk hok.nlt hl1
    exact ⟨hok.n0, hok.nlt, hok.nM, hok.M1, hok.Mlt, by have := hok.nlt; omega, hp.labSize,
      hp.labSmall, hp.ptnSize, hp.ptnSmall, hp.ptnLast, hnc⟩
  have hT0 := hT
  obtain ⟨-, -, hsb, -⟩ := hT0
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_doref_spec ctx S.g S.gl S.M S.lab S.ptn level pnc
    pq S.pWP S.pA pcode st.lab st.ptn st.active nc S.capD (ptr S.ws) (vs 3) (vs 5) (vs 6)
    (fun R' ra' => Dispatch.refineFn_contract hD S (vs 3) h3 ctx level pnc S.pWP S.pA pcode st.lab
      st.ptn st.active nc S.capD (ptr S.ws) R' ra')
    (Owned 8 (r + 96) ⋆ (RefQ S ctx st pre nsp chain ⋆ W)) ra))
    ⟨⟨⟨by show t.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; exact hal, hdf, ?_⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hsb, hpre, hspre, hok.labB⟩, hT⟩ ?_
  · rw [hr]
    refine fp_conv ?_ hm4
    unfold RefV RefineMemS
    ac_rfl
  rintro os' s ⟨⟨rfl, hrsp, hdf', hsv, hm5⟩, hT'⟩
  rw [hr] at hrsp hm5
  refine hk os' s rfl hrsp hdf' hsv hT' ?_
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc :=
    ⟨_, rfl⟩
  simp only [refSt] at hsi ⊢
  rw [← hrs] at hm5 hsi ⊢
  have hm7 := dargs_owned (r := r) (F := Owned 8 r ⋆ (Reserve (176 + refineSgD) r ⋆
    (RefV S ctx rs.lab rs.ptn rs.active ⋆ (RefQ S ctx st pre nsp chain ⋆ (cell 4 pnc rs.numcells ⋆
      (cell 4 pq 0 ⋆ (cell 4 pcode rs.longcode ⋆ (Heap ⋆ W))))))))
    (fp_conv (by unfold RefV RefineMemS; ac_rfl) hm5)
  have hm8 : s.dmem =⋆ RefV S ctx rs.lab rs.ptn rs.active ⋆ (RefQ S ctx st pre nsp chain ⋆
      (Owned 8 r ⋆ (Reserve (176 + refineSgD) r ⋆ (Owned 96 (r + 8) ⋆ (cell 4 pnc rs.numcells ⋆
        (cell 4 pq 0 ⋆ (cell 4 pcode rs.longcode ⋆ (Heap ⋆ W)))))))) := fp_conv (by ac_rfl) hm7
  exact fp_conv (by ac_rfl) (statics_unref _ _ _ hsi hok hm8)

end Track4.Sp.Search
