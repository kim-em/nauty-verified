import Track4.Fn.Search.Othernode.ChildA
import Track4.Fn.Search.Othernode.InternalQ
import Track4.Fn.Search.Firstpath.BkCall

/-!
# `othernode0`: the child's `breakout` call in the process (index 320 to 330)

* `SweepOkOff₀.pos'`: the cursor is in the target cell, a cell of `lab` from `tc`.
* `OAtBk`: after `breakout` (index 330): the statics at `brokenSt level tc tv st`, `rsp = E.a - 16`
  (the pad and the pushed `m` on the stack).
* `obk_proc`: `OAtL` (320) to `OAtBk` (330), through `dense_breakout_spec`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv statics_bk BkQ stackInt_of_cell' owned_cut')
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep)

/-- The current vertex of an off-path sweep is in the target cell, a cell of `lab` from `tc`. -/
theorem SweepOkOff₀.pos' {n k : Nat} {G : Hex.GraphIso.Colored n k} {level nc tc tv : Nat}
    {cell : VSet n} {st : Search n}
    (h : NautyVerified.Spec.SearchInf.SweepOkOff₀ G level nc tc cell (some tv) st) :
    tv < n ∧ tc < n ∧ ∃ j, tc ≤ j ∧ j < n ∧ st.lab[j]! = tv := by
  obtain ⟨t, st₀, rfl, -, -, htarget, hcur, -⟩ := h
  have hm := hcur tv rfl
  obtain ⟨len, hcell, hmem⟩ := htarget
  obtain ⟨-, h2, h3⟩ := hcell (Hex.GraphIso.Nauty.mem_ne_empty hm)
  obtain ⟨o, ho, hlo⟩ := Hex.GraphIso.Nauty.mem_segN_iff.1 (hmem tv hm)
  exact ⟨Hex.GraphIso.Nauty.VSet.mem_lt hm, by omega, tc + o, by omega, by omega, hlo⟩

section targets
set_option maxRecDepth 100000

/-- The return address of the child's `call breakout` (index 329). -/
noncomputable abbrev obret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 330)

set_option maxHeartbeats 0 in
theorem obret_target : obret + 15013 = Fn.denseBreakout := by
  rw [Fn.denseBreakout, ← chunk035_addrOf' 0 (by decide)]
  decide +kernel

end targets

/-- After the child's `breakout` (index 330). -/
def OAtBk (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (pre : Bool)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx (brokenSt level tc.toNat tv st) pre false chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = nc ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧ b .tc = tc ∧
    b .tcThis = nd.1.toInt ∧ (∃ w, b .v08 = lo4 (tv1 : Int) w) ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧ 0 ≤ tc ∧ tc < n ∧
    s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16 ∧ s.df = false ∧
    s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r14 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1)) ∧
    s.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (tv : Int))

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The child's `breakout`** (index 320 to 330). -/
theorem obk_proc (E : Env) {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : SLoc) (pre : Bool)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) (os : OS) (Gp : Proc → Prop)
    (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hl : level + 1 < 2 ^ 31)
    (hsw : NautyVerified.Spec.SearchInf.SweepOkOff₀ G level nc tc.toNat cl (some tv) st)
    (hA : OAtL E S (ctxOf G) pre chain0 level nc Z tc tv1 cl st tv s) (hT : Tabs s)
    (hk : ∀ s1, OAtBk E S (ctxOf G) pre chain0 level nc Z tc tv1 cl st tv s1 → Tabs s1 →
      Eventually (Proc.step denseImage) Gp ⟨⟨s1, obret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp
      ⟨⟨s, chunk019.toExecutable.addrOf 320⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn', hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hA
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  have hm0 : s.dmem =⋆ NautyStatics S (ctxOf G) st pre false chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))) :=
    fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  refine run019 (oseg_bk0 s S (ctxOf G) st pre false chain _ hm0) hT ?_
  rintro ⟨s0, pc0⟩ ⟨hpc0, v, hv, hs0⟩ hT0
  simp only at hpc0 hs0 hT0
  subst hpc0 hs0
  refine run019 (oseg_bk1 E b _ S (ctxOf G) st pre false chain (Heap ⋆ Z) hED hED' hrsp hB) hT0 ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hr91, hrbx1, hrbp1, h121, h131,
    h141, h151, hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hr81 hr91 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step denseImage) Gp (⟨⟨t1, obret + 15013⟩, os, none⟩ : Proc)
  rw [obret_target]
  have hm2 : t1.dmem =⋆ NautyStatics S (ctxOf G) st pre false chain ⋆
      (RetCell obret (E.a - BitVec.ofNat 64 24) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆
      (cell 8 (E.a - BitVec.ofNat 64 16) v.toBitVec.toInt ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 16 64 ⋆ (Heap ⋆ Z))))))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨hsi, hS, ws, hws, hm3, hback⟩ := statics_bk hm2
  have hnl := hS.nlt
  have hMl := hS.Mlt
  have hM1 := hS.M1
  have hnM := hS.nM
  obtain ⟨htvn, htcn, hj⟩ := SweepOkOff₀.pos' hsw
  have hF : t1.dmem =⋆ RetCell obret t1.regs.rsp.toBitVec ⋆ (Reserve 64 t1.regs.rsp.toBitVec ⋆
      Fn.Breakout.BRest t1.regs.rsp.toBitVec (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆
        (Low E 16 64 ⋆ (BkQ S (ctxOf G) st pre false chain ⋆ (Heap ⋆ Z))))) n S.M S.lab S.ptn S.pA
        st.lab st.ptn ws) := by
    unfold Fn.Breakout.BRest
    rw [hrsp1, show E.a - BitVec.ofNat 64 24 + 8 = E.a - BitVec.ofNat 64 16 by bv_omega]
    have h : t1.dmem =⋆ RetCell obret (E.a - BitVec.ofNat 64 24) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆
        (cell 8 (E.a - BitVec.ofNat 64 16) v.toBitVec.toInt ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
        (CellsAt 8 S.pA (words ws) S.M ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆
        (Low E 16 64 ⋆ (BkQ S (ctxOf G) st pre false chain ⋆ (Heap ⋆ Z)))))))))) :=
      fp_conv (by ac_rfl) hm3
    exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun _ h => stackInt_of_cell' (by rw [hv, BitVec.ofInt_natCast]) h) (fun _ h => h) h) h) h
  have hbrom := hT1.2.1
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_breakout_spec n S.M S.lab S.ptn S.pA st.lab st.ptn ws
      (level + 1) tc.toNat tv _ _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, ?_, ?_, ?_, ?_, ?_, hr91, hsi.labSize, hsi.ptnSize, hsi.labSmall,
      hj, by omega, hl, hM1, by omega, hnM, by have := hS.pAlt; omega, hbrom.1, hbrom.2⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrdi1, hr14, hlab]
  · rw [hrsi1, hrbp, hptn]
  · rw [hrdx1, hr12, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · have e : BitVec.ofInt 32 tc = BitVec.ofNat 32 tc.toNat := by
      have h1 : BitVec.ofInt 32 tc = BitVec.ofInt 32 ((tc.toNat : Nat) : Int) := by
        rw [Int.toNat_of_nonneg htc0]
      rw [h1]; exact BitVec.ofInt_natCast _ _
    rw [hrcx1, hbtc, e]
  · rw [hr81, hr15, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      BitVec.ofInt_natCast]
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, hm4⟩, hrep2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hsiB : SInv (brokenSt level tc.toNat tv st) :=
    SInv.brokenSt hS.n0
      (by unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega) (ctxOf G) 100 hsi hsw
  rw [hrsp1] at hm4
  unfold Fn.Breakout.BRest at hm4
  rw [show E.a - BitVec.ofNat 64 24 + 8 = E.a - BitVec.ofNat 64 16 by bv_omega] at hm4
  have hm5 := hback level tc.toNat tv _ (Owned 8 (E.a - BitVec.ofNat 64 24) ⋆
    (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆ (StackInt (E.a - BitVec.ofNat 64 16) S.M ⋆
    (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 16 64 ⋆ (Heap ⋆ Z)))))))
    s2.dmem hsiB hrep2 (fp_conv (by ac_rfl) hm4)
  have hB2 : OBody E b (NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv st) pre false chain ⋆
      (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _)
    rw [obody_call E 16 64 (by omega) hED',
      owned_cut' 8 8 (E.a - BitVec.ofNat 64 16) (E.a - BitVec.ofNat 64 8) rfl
        (by rw [show E.a - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = E.a - BitVec.ofNat 64 8 by bv_omega])
        (by decide)]
    have h6 := fp_conv (Y := StackInt (E.a - BitVec.ofNat 64 16) S.M ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 16 64 ⋆
      (NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv st) pre false chain ⋆ (Heap ⋆ Z))))))))
      (by ac_rfl) hm5
    have h7 := sep_mono (fun _ h => (let ⟨_, _, hc⟩ := h; owned_of_cell hc)) (fun _ h => h) h6
    exact fp_conv (by ac_rfl) h7
  refine hk s2 ⟨b, chain, nd, tw, hnd, hok, htake, hB2, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep,
    hnd2, htc0, htcn', by rw [hrsp2, hrsp1]; bv_omega, hdf2, by rw [s13, h131]; exact hr13,
    by rw [s14, h141]; exact hr14, by rw [sbp, hrbp1]; exact hrbp, by rw [sbx, hrbx1]; exact hrbx,
    by rw [s12, h121]; exact hr12, by rw [s15, h151]; exact hr15⟩ hT2

end P

end Track4.Search.Othernode
