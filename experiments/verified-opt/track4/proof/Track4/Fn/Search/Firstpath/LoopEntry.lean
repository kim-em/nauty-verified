import Track4.Fn.Search.Firstpath.Cheap
import Track4.Fn.T3Cheapautom.Spec

/-!
# `firstpathnode0`: to the child loop (index 295 or 120 to 120)

`loop_entry`: off the leaf path, the `cheapautom` call through `Track3.Cheapautom.t3_cheapautom_spec` when
`level ≤ noncheaplevel` (`seg_ch1`, `seg_ch2`), so that at `L4031a3` (index 120, `AtLoop`) the
statics hold `cheapCheck true level` of `chooseTarget true`'s state.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep)

/-- The state at the child loop: `cheapCheck true level` of `chooseTarget true`'s state. -/
abbrev st6 {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n) : Search n :=
  Hex.GraphIso.Nauty.cheapCheck true level (ctOf ctx level nc st).2.2.2

/-- At `L4031a3` (index 120), off the leaf path. -/
def AtLoop (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx (st6 ctx level nc st) pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    Saved E b ∧
    b .nc = ncvOf ctx level nc st ∧ b .tcThis = nd.1.toInt ∧ b .v08 = ((2 * level : Nat) : Int) ∧
    b .tc = (ctOf ctx level nc st).1 ∧ b .kill = 0 ∧ b .tcsz = (ctOf ctx level nc st).2.2.1 ∧
    SetRep tw S.M (ctOf ctx level nc st).2.1 ∧ nd.2.2 = words tw ∧
    -1 ≤ (ctOf ctx level nc st).1 ∧ (ctOf ctx level nc st).1 < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r13 = E.t.regs.rdi ∧ s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 level ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 (4 * level)

section T
set_option maxRecDepth 100000

/-- The `cheapautom` slot's value is `t3_cheapautom` (track 3, dense iteration 10). -/
theorem cheap_target :
    Int64.ofBitVec (BitVec.ofInt 64 cheapautomA) = Int64.ofInt 0x40a880 := rfl

end T

set_option maxHeartbeats 4000000 in
/-- **To the child loop** (index `tgtIdx` to 120), off the leaf path. -/
theorem loop_entry (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrsi : E.t.regs.rsi.toBitVec = S.ptn) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hn : ncvOf ctx level nc st ≠ n)
    (hA : AtTgt E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', AtLoop E S ctx st pre nsp chain0 level nc Z s' → Tabs s' →
      Eventually (Proc.step denseImage) G
        ⟨⟨s', (letI := chunk020_layout; chunk020.toExecutable.addrOf 120)⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf (tgtIdx ctx level nc st))⟩,
        os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hbtc', hne, htc1, htc2, hrsp,
    hdf, hr15, hr13, hr14, hrbx, hrbp, hr12, hrcx⟩ := hA
  obtain ⟨hkill, htcsz, tw, hrep, hnd2⟩ := hne hn
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain ⋆
        (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hS.nlt
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  rw [show tgtIdx ctx level nc st = (if level ≤ (ctOf ctx level nc st).2.2.2.noncheaplevel then 295
    else 120) from ite_cond_eq_false _ _ (eq_false hn)]
  by_cases hc : level ≤ (ctOf ctx level nc st).2.2.2.noncheaplevel
  · rw [ite_cond_eq_true _ _ (eq_true hc)]
    refine run020 (seg_ch1 E b s S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain (Heap ⋆ Z) hED hED'
      hrsp hB) hT ?_
    rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hrbx1, hrbp1, h121, h131, h141, h151,
      hdf1, hm1⟩ hT1
    simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
    subst hpc1
    rw [cheap_target]
    obtain ⟨hsi, hOk2, h'⟩ := statics_ref (fp_conv (by ac_rfl) hm1 :
      t1.dmem =⋆ NautyStatics S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain ⋆
        (RetCell (letI := chunk020_layout; chunk020.toExecutable.addrOf 300) (E.a - BitVec.ofNat 64 8) ⋆
          ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))))
    have hp := hsi.partOk hOk2.nlt hl1
    have hF : t1.dmem =⋆ RetCell (letI := chunk020_layout; chunk020.toExecutable.addrOf 300)
        t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
          (CellsAt 4 S.ptn (arrInt (ctOf ctx level nc st).2.2.2.ptn) n ⋆
            ((GraphAt S.g S.M S.gw ctx.g ⋆ (CellsAt 4 S.lab (arrInt (ctOf ctx level nc st).2.2.2.lab) n ⋆
              (Owned (4 * n) S.pWP ⋆ (RefineC.SetAt S.pA S.M (ctOf ctx level nc st).2.2.2.active ⋆
                (NaugraphAt S.capD (ptr S.ws) ⋆ NautilAt))))) ⋆
              (RefQ S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain ⋆
                ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
      rw [hrsp1, Reserve, Owned.zero, emp_sep]
      exact fp_conv (by unfold RefV; ac_rfl) h'
    refine ProcSpec.call (ProcSpec.tabs (Track3.Cheapautom.t3_cheapautom_spec (ctOf ctx level nc st).2.2.2.ptn
      level n S.ptn _ _)) ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, by rw [hrdi1, hr14]; exact hrsi,
        by rw [rcx_level hrsi1, hrbx, hrdx], hrdx1, by rw [hrcx1]; exact hrcx, hp.ptnSize,
        hp.ptnSmall, hp.ptnLast, by omega, by omega⟩, hT1⟩ ?_
    · show t1.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hrsp1]; simp only [Env.a]; bv_omega
    rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, -⟩, hrax2, hdm2⟩, hT2⟩
    obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
    have hB2 : Body E b (NautyStatics S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain ⋆ (Heap ⋆ Z)) s2 := by
      show s2.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _)
      rw [body_call E 0 0 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero,
        Owned.zero, emp_sep, emp_sep, hdm2]
      exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) hm1
    refine run020 (seg_ch2 E b s2 S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain level (Heap ⋆ Z)
      (Hex.GraphIso.Nauty.cheapautom (ctOf ctx level nc st).2.2.2.ptn level n)
      (by rw [hrsp2, hrsp1]; bv_omega) hrax2 (by rw [sbx, hrbx1, hrbx, hrdx]) (by omega) hB2) hT2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hrsp3, hdf3, hrbx3, hrbp3, h123, h133, h143, h153, hB3⟩ hT3
    simp only at hpc3 hrsp3 hdf3 hrbx3 hrbp3 h123 h133 h143 h153 hB3 hT3
    subst hpc3
    have heq : st6 ctx level nc st = (if !Hex.GraphIso.Nauty.cheapautom
        (ctOf ctx level nc st).2.2.2.ptn level n then
        { (ctOf ctx level nc st).2.2.2 with noncheaplevel := level + 1 }
        else (ctOf ctx level nc st).2.2.2) := by
      simp only [st6, Hex.GraphIso.Nauty.cheapCheck, Bool.not_true, Bool.false_or,
        decide_eq_true hc, Bool.true_and]
    refine hk s3 ⟨b, chain, nd, tw, hnd, hok, htake, by rw [heq]; exact hB3, hsv, hbnc, hbtc, hbv8,
      hbtc', hkill, htcsz, hrep, hnd2, htc1, htc2, hrsp3, by rw [hdf3, hdf2],
      by rw [h153, s15, h151]; exact hr15, by rw [h133, s13, h131]; exact hr13,
      by rw [h143, s14, h141]; exact hr14, by rw [hrbx3, sbx, hrbx1]; exact hrbx,
      by rw [hrbp3, sbp, hrbp1]; exact hrbp, by rw [h123, s12, h121]; exact hr12⟩ hT3
  · rw [ite_cond_eq_false _ _ (eq_false hc)]
    have heq : st6 ctx level nc st = (ctOf ctx level nc st).2.2.2 := by
      simp only [st6, Hex.GraphIso.Nauty.cheapCheck, Bool.not_true, Bool.false_or,
        decide_eq_false hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hk s ⟨b, chain, nd, tw, hnd, hok, htake, by rw [heq]; exact hB, hsv, hbnc, hbtc, hbv8,
      hbtc', hkill, htcsz, hrep, hnd2, htc1, htc2, hrsp, hdf, hr15, hr13, hr14, hrbx, hrbp, hr12⟩ hT

end Track4.Search.Firstpath
