import Track4.Fn.Search.Othernode.BetterEntry
import Track4.Fn.Search.Othernode.BetterPure
import Track4.Fn.Search.Othernode.PruneProc

/-!
# `othernode0`: the better leaf from `L4023f2` (124) to the `usercanonproc` test (186)

`obetter_seg`: the `statsblk` stores (`oseg_b3`), `canonlab := lab` (`ocopy`), and the install's
scalar stores and `canoncode[level+1] := 0x7fff` (`oseg_b5`), closed into the statics of
`obetSt level sr st`. `obetter_proc`: the same, then `oseg_uc` (186 to 248; the
`usercanonproc` call at 0x402560 is not reached, bssOf usercanonproc = 0) and `oprune_proc`, in
the process, up to `othernode0`'s return with `leafExit (.better sr)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- 124 to 186: the better leaf's statistics, the copy and the install's stores. -/
theorem obetter_seg {n : Nat} (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (nsp : Bool) (chain : List TcNode) (level sr : Nat) (b : OP → Int)
    (Y : Mem 64 → Prop) (s : MachineData)
    (hl : level < 2 ^ 31) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hsr : b .sr = (sr : Int)) (hsrl : sr ≤ st.samerows)
    (hB : OBody E b (NautyStatics S ctx st false nsp chain ⋆ Y) s)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : s.regs.rdx.toBitVec = S.stats)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr12 : s.regs.r12.toBitVec = S.lab) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 186 ∧
      OBody E b (NautyStatics S ctx (obetSt level sr st) false nsp chain ⋆ Y) t.data ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 124⟩ := by
  have hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆
      (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
  have hi := (NautyStatics.open hm).1
  have hn : n < 2 ^ 31 := by have := (NautyStatics.open hm).2.1.nlt; omega
  refine oseg_b3 s S ctx st nsp chain _ level hln hrbx hrdx hr9 hm _ ?_
  intro s1 hm1 e1 e2 e3 e4 e5 e6 e7 e8 e9
  rw [if_neg (show ¬ n = 0 by omega)]
  obtain ⟨fr, K, hc, hclose⟩ := oinst_carve hm1
  refine ocopy _ S.lab S.pCL _ _ _ n hn (by omega) s1 (by rw [e6]; exact hr12)
    (by rw [e5]; exact hr9) rfl hc _ ?_
  intro s2 h2
  have hm2 := h2.mem
  unfold ArrCap at hm2
  have hm3 : s2.dmem =⋆ nautyR.At (bssOf S n (obcuSt level st) nsp (chainHead chain) fr) ⋆
      (CellsAt 2 S.pCC (arrInt (obcuSt level st).canoncode) (n + 2) ⋆ ((oframeR E.a).At b ⋆
        ((Owned (2 * (S.capCC - (n + 2))) (cellAddr 2 S.pCC (n + 2)) ⋆
          (CellsAt 4 S.lab (arrInt (obcuSt level st).lab) n ⋆
            CellsAt 4 S.pCL (arrInt (obcuSt level st).lab) n)) ⋆ (K ⋆ (Y ⋆ Outer E))))) :=
    fp_conv (by ac_rfl) hm2
  refine eventually_weaken _ _ _ _ ?_ (oseg_b5 E b s2 _ _ n S.pCC _ level hl hln
    (by rw [h2.rsp, e1]; exact hrsp) (by rw [h2.rbx, e3]; exact hrbx) rfl rfl hm3)
  rintro ⟨t, pc⟩ ⟨hpc, hmt, f1, f2, f3, f4, f5, f6, f7, f8⟩
  simp only at hpc hmt f1 f2 f3 f4 f5 f6 f7 f8
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := obet_fields st level sr
  have hcc : arrInt (obetSt level sr st).canoncode =
      upd (arrInt (obcuSt level st).canoncode) (level + 1) 32767 := by
    rw [g5, Firstpath.arrInt_set!]
    · rfl
    · have := (NautyStatics.open hm1).1.canoncodeSize; omega
  rw [hsr, obet_bss] at hmt
  rw [← hcc] at hmt
  have hcl := hclose (obetSt level sr st) fr t.dmem
    (obetSt_sinv level sr st hi hl hln (Nat.le_trans hsrl hi.samerows))
    g1 g2 (by rw [g3, g6]; exact hsrl) (obet_arrx S ctx st level sr) (obet_stats _ st false level sr)
    (by
      rw [g4]
      unfold ArrCap
      exact fp_conv (by ac_rfl) hmt)
  refine ⟨hpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fp_conv (by ac_rfl) hcl
  · rw [f1, h2.rsp, e1]
  · rw [f2, h2.df, e2]
  · rw [f3, h2.rbx, e3]
  · rw [f4, h2.rbp, e4]
  · rw [f5, h2.r12, e6]
  · rw [f6, h2.r13, e7]
  · rw [f7, h2.r14, e8]
  · rw [f8, h2.r15, e9]


theorem obetSt_eqs {n : Nat} (level sr : Nat) (st : Search n) :
    (obetSt level sr st).noncheaplevel = st.noncheaplevel ∧
    (obetSt level sr st).eqlevCanon = (level : Int) := by
  unfold obetSt Hex.GraphIso.Nauty.install
  split <;> exact ⟨rfl, rfl⟩

/-- **The better leaf in the process**, from `L4023f2` (124) to `othernode0`'s return:
`obetter_seg`, the `usercanonproc` test (`oseg_uc`, `usercanonproc = 0`: the call at 0x402560
is not reached) and the prune tail (`oprune_proc`), with `leafExit_better`. -/
theorem obetter_proc {n : Nat} (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (chain : List TcNode) (level sr : Nat) (b : OP → Int) (Y : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hal : E.r.toNat % 16 = 8) (hl : level < 2 ^ 31) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hsr : b .sr = (sr : Int)) (hsrl : sr ≤ st.samerows)
    (hnc1 : 1 ≤ st.noncheaplevel) (hncl : st.noncheaplevel ≤ level)
    (hB : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s) (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : s.regs.rdx.toBitVec = S.stats)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hrbp : s.regs.rbp.toBitVec = S.ptn)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = 0#32) (hT : Tabs s)
    (hk : ∀ t, SysV.Ret E.D (NautyStatics S ctx
        (Hex.GraphIso.Nauty.leafExit (.better sr) level st).2 false
        (exitValue level (Hex.GraphIso.Nauty.leafExit (.better sr) level st).1).2 chain ⋆ Y)
        E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofInt 32 (exitValue level (Hex.GraphIso.Nauty.leafExit (.better sr) level st).1).1 →
      Tabs t → Eventually (Proc.step denseImage) G ⟨⟨t, E.ra⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 124⟩, os, none⟩ := by
  refine run019 (obetter_seg E S ctx st false chain level sr b Y s hl hl1 hln hsr hsrl hB hrsp
    hrbx hrdx hr9 hr12) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hB1, f1, f2, f3, f4, f5, f6, f7, f8⟩ hT1
  simp only at hpc1 hB1 f1 f2 f3 f4 f5 f6 f7 f8 hT1
  subst hpc1
  refine run019 (oseg_uc E b s1 S ctx _ false false chain Y (by rw [f1]; exact hrsp) hB1) hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hB2, g1, g2⟩ hT2
  simp only at hpc2 hB2 g1 g2 hT2
  subst hpc2
  obtain ⟨e1, e2⟩ := obetSt_eqs level sr st
  rw [leafExit_better] at hk
  exact oprune_proc E S ctx (obetSt level sr st) chain level _ Y s2 os G hED hED' hal hl
    (by rw [e1]; exact hnc1) (by rw [e1]; exact hncl) (by rw [e2]; omega) hB2
    (hsv.set _ (by decide)) (by rw [g1, f1]; exact hrsp) (by rw [g2, f2, hdf])
    (by rw [g1, f3]; exact hrbx) (by rw [g1, f5]; exact hr12) (by rw [g1, f4]; exact hrbp)
    (by rw [g1, f8]; exact hr15) hT2 hk

end C

end Track4.Search.Othernode
