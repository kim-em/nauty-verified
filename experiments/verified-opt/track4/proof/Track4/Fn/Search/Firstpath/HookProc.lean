import Track4.Fn.Search.Firstpath.ChooseProc
import Track4.Fn.Search.Firstpath.Kill

/-!
# `firstpathnode0`: from the target cell to the leaf, `cheapautom` or the child loop

`hook_proc` (index 89): `seg_hook` stores `firsttc[level]`, so the statics hold
`chooseTarget true`'s state (`ctOf`); at `numcells == n` it goes to the leaf path `L403590`
(index 383), else `seg_kill` goes to the `cheapautom` call (295) when
`level ≤ noncheaplevel`, else to the child loop `L4031a3` (120). `AtTgt` is the state there.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep)

/-- Where `hook_proc` goes: the leaf path (383), `cheapautom` (295) or the child loop (120). -/
abbrev tgtIdx {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc : Nat) (st : Search n) : Nat :=
  if ncvOf ctx level nc st = n then 383
  else if level ≤ (ctOf ctx level nc st).2.2.2.noncheaplevel then 295 else 120

/-- At the leaf path, the `cheapautom` call or the child loop: the statics hold
`chooseTarget true`'s state; off the leaf path the `kill` slot is `0`. -/
def AtTgt (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    Saved E b ∧
    b .nc = ncvOf ctx level nc st ∧ b .tcThis = nd.1.toInt ∧ b .v08 = ((2 * level : Nat) : Int) ∧
    b .tc = (ctOf ctx level nc st).1 ∧
    (ncvOf ctx level nc st ≠ n → b .kill = 0 ∧ b .tcsz = (ctOf ctx level nc st).2.2.1 ∧
      ∃ tw, SetRep tw S.M (ctOf ctx level nc st).2.1 ∧ nd.2.2 = words tw) ∧
    -1 ≤ (ctOf ctx level nc st).1 ∧ (ctOf ctx level nc st).1 < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r13 = E.t.regs.rdi ∧ s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 level ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 (4 * level) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n

set_option maxHeartbeats 4000000 in
/-- **`firsttc[level]`, the hooks, the leaf and kill tests** (index 89 to `tgtIdx`). -/
theorem hook_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hln : level ≤ n)
    (hncn : ncvOf ctx level nc st ≤ n)
    (hA : AtChoose E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', AtTgt E S ctx st pre nsp chain0 level nc Z s' → Tabs s' →
      Eventually (Proc.step denseImage) G
        ⟨⟨s', (letI := chunk020_layout; chunk020.toExecutable.addrOf (tgtIdx ctx level nc st))⟩,
          os, none⟩) :
    Eventually (Proc.step denseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 89)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, st4, ct, hct, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hbtc', hst4,
    hne, htc1, htc2, hrsp, hdf, hr15, hr13, hr14, hrbx, hrbp, -, hr9, hrcx⟩ := hA
  subst hct
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx st4 pre nsp chain ⋆
        (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hS.nlt
  refine run020 (seg_hook E b s S ctx st4 pre nsp chain level (ncvOf ctx level nc st)
    (ctOf ctx level nc st).1 (Heap ⋆ Z) hrsp hrbp (by omega) hr9 hrcx ⟨htc1, htc2⟩ hbnc hncn hB) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrbx1, hrbp1, hr121, hr131, hr141, hr151, hrcx1, hB1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hrcx1 hB1 hT1
  subst hpc1
  rw [hst4] at hB1
  by_cases hn : ncvOf ctx level nc st = n
  · rw [ite_cond_eq_true _ _ (eq_true hn)]
    rw [show tgtIdx ctx level nc st = 383 from ite_cond_eq_true _ _ (eq_true hn)] at hk
    exact hk s1 ⟨b, chain, nd, hnd, hok, htake, hB1, hsv, hbnc, hbtc, hbv8, hbtc',
      fun h => absurd hn h, htc1, htc2, hrsp1, by rw [hdf1, hdf], by rw [hr151]; exact hr15,
      by rw [hr131]; exact hr13, by rw [hr141]; exact hr14, by rw [hrbx1]; exact hrbx,
      by rw [hrbp1]; exact hrbp, hr121, hrcx1⟩ hT1
  · rw [ite_cond_eq_false _ _ (eq_false hn)]
    refine run020 (seg_kill E b s1 S ctx (ctOf ctx level nc st).2.2.2 pre nsp chain level (Heap ⋆ Z)
      hrsp1 (by rw [hrbx1, hrbx, hrdx]) (by omega) hB1) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hrbx2, hrbp2, hr122, hr132, hr142, hr152, hrcx2, hB2⟩ hT2
    simp only at hpc2 hrsp2 hdf2 hrbx2 hrbp2 hr122 hr132 hr142 hr152 hrcx2 hB2 hT2
    subst hpc2
    rw [show tgtIdx ctx level nc st =
      (if level ≤ (ctOf ctx level nc st).2.2.2.noncheaplevel then 295 else 120) from ite_cond_eq_false _ _ (eq_false hn)] at hk
    exact hk s2 ⟨setF b .kill 0, chain, nd, hnd, hok, htake, hB2, hsv.set _ (by decide),
      by rw [setF_ne _ _ (by decide)]; exact hbnc, by rw [setF_ne _ _ (by decide)]; exact hbtc,
      by rw [setF_ne _ _ (by decide)]; exact hbv8, by rw [setF_ne _ _ (by decide)]; exact hbtc',
      fun h => ⟨setF_self _ _ _, by rw [setF_ne _ _ (by decide)]; exact (hne h).1, (hne h).2⟩,
      htc1, htc2, hrsp2, by rw [hdf2, hdf1, hdf], by rw [hr152, hr151]; exact hr15,
      by rw [hr132, hr131]; exact hr13, by rw [hr142, hr141]; exact hr14,
      by rw [hrbx2, hrbx1]; exact hrbx, by rw [hrbp2, hrbp1]; exact hrbp,
      by rw [hr122]; exact hr121, by rw [hrcx2]; exact hrcx1⟩ hT2

end Track4.Search.Firstpath
