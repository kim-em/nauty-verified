import Track4.Sp.Fn.Search.Othernode.ChildC
import Track4.Sp.Fn.Search.Othernode.ChildP
import Track4.Sp.Fn.Search.Firstpath.Call

/-!
# `othernode0`: from `breakout`'s return through the child call (index 330 to 349)

* `ofxB b tv`: the frame with the `fixedpts` word offset (`s18`) and bit (`s10`) saved.
* `ochR`: the child's result `hexNode false … (level + 1) (nc + 1) (child false level tc tv st)`.
* `OAtCh`: after the child returns (index 349, `rsp = E.a - 16`).
* `ochild_proc`: `OAtBk` (330) to `OAtCh` (349): `oseg_fx0`, `oseg_fx1`, `oseg_fx2a` to `oseg_fx2d`,
  `oseg_oc`, then the recursive call through `NodesAt dR G S (level + 1)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv tcParent_succ chain_keep)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (OutState)
open NautyVerified.Spec (SetRep bitAt)

/-- The frame across the child call: `s18` = the `fixedpts` word offset, `s10` = the bit. -/
def ofxB (b : OP → Int) (tv : Nat) : OP → Int :=
  setF (setF b .s18 (BitVec.ofNat 64 (8 * (tv / 64))).toInt) .s10 (bitAt (tv % 64)).toInt

/-- The child's result. -/
abbrev ochR {n : Nat} (ctx : Hex.SparseGraph n) (level nc tc tv : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.Exit × Search n :=
  hexNode false ctx (level + 1) (nc + 1) (Track4SpSweep.childP false level tc tv st)

/-- After the child returns (index 349). -/
def OAtCh (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level nc : Nat) (tc : Int) (tv1 : Nat) (O : List UInt8)
    (R : Mem 64 → Prop) (cl : VSet n) (st : Search n) (tv : Nat) (os0 os : OS)
    (s : MachineData) : Prop :=
  os.stdin = os0.stdin ∧
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧ level + 1 ≤ chain.length ∧
    OBody E (ofxB b tv) (NautyStatics S ctx (ochR ctx level nc tc.toNat tv st).2 false
      (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).2 chain ⋆
      (Heap ⋆ (OutState os.out (O ++ decimalLines
        (emWords ctx false (level + 1) (nc + 1)
          (Track4SpSweep.childP false level tc.toNat tv st))) ⋆ R))) s ∧
    OSaved E b ∧ b .nc = nc ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧ b .tc = tc ∧
    b .tcThis = nd.1.toInt ∧ (∃ w, b .v08 = lo4 (tv1 : Int) w) ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧ 0 ≤ tc ∧ tc < n ∧
    s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16 ∧ s.df = false ∧
    s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r14 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1)) ∧
    s.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (tv : Int)) ∧
    s.regs.rax.toBitVec.setWidth 32 =
      BitVec.ofInt 32 (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).1 ∧
    (∀ tg sh, (ochR ctx level nc tc.toNat tv st).1 = .unwind tg sh → tg < level + 1)

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 16000000 in
/-- **From `breakout`'s return through the child call** (index 330 to 349). -/
theorem ochild_proc (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (chain0 : List TcNode) (level nc : Nat) (tc : Int) (tv1 : Nat) (O : List UInt8)
    (R : Mem 64 → Prop) (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) (os : OS)
    (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hN : NodesAt dR G S (level + 1))
    (hsw : Track4SpSweep.SweepOkOff G level nc tc.toNat cl (some tv) st)
    (hA : OAtBk E S (ctxOf G) false chain0 level nc (OutState os.out O ⋆ R) tc tv1 cl st tv s)
    (hT : Tabs s)
    (hk : ∀ os1 s1, OAtCh E S (ctxOf G) chain0 level nc tc tv1 O R cl st tv os os1 s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) Gp ⟨⟨s1, ocret⟩, os1, none⟩) :
    Eventually (Proc.step sparseImage) Gp ⟨⟨s, obret⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hA
  have hm0 : s.dmem =⋆ NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv st) false false chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ (OutState os.out O ⋆ R)))) :=
    fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
  have hS : S.Ok n := (NautyStatics.open hm0).2.1
  have hnl := hS.nlt
  have hNO := sparseNodeOk_childOff hS.n0 hsw
  obtain ⟨hlv, hncn⟩ := Track4SpSweep.nodeOk_bounds hNO.1
  obtain ⟨htv, -, -⟩ := SweepOkOff₀.pos' hsw.1
  have h1 : 1 ≤ level := by obtain ⟨_, _, _, h1, _⟩ := hsw.1; exact h1
  have hlen : level ≤ chain.length := by
    have := (List.getElem?_eq_some_iff.1 hnd).1; omega
  have hD2 : 160 + nodeStack n (level + 1) dR ≤ E.D := by
    rw [hD]; simp only [nodeStack, nodeK]; omega
  have hr15' := r15_tv (tv := tv) (by omega) hr15
  -- 330 to 338
  refine run019 (oseg_fx0 E b s _ tv (by omega) hrsp hr15' hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ hT1
  simp only at hpc1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hT1
  subst hpc1
  have hB1 : OBody E b (NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv st) false false chain ⋆
      (Heap ⋆ (OutState os.out O ⋆ R))) t1 := by
    unfold OBody; rw [a14]; exact hB
  have hm1 : t1.dmem =⋆ NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv st) false false chain ⋆
      ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ (OutState os.out O ⋆ R)))) := by
    rw [a14]; exact hm0
  -- 338 to 343
  refine run019 (oseg_fx1 t1 tv a12 hT1 (oseg_fx2a _ S (ctxOf G) (brokenSt level tc.toNat tv st)
    false false chain _ tv htv a13 hm1)) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ hT2
  simp only at hpc2 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 hT2
  subst hpc2
  have hB2 : OBody E b (NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv st) false false chain ⋆
      (Heap ⋆ (OutState os.out O ⋆ R))) t2 := by
    unfold OBody; rw [b16]; exact hB1
  have hrsp2 : t2.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16 := by rw [b1, a1]; exact hrsp
  -- 343
  refine run019 (oseg_fx2b E b t2 _ hrsp2 hB2) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, c1, c2, hB3⟩ hT3
  simp only at hpc3 c1 c2 hB3 hT3
  subst hpc3
  have hrax3 : t3.regs.rax.toBitVec = cellAddr 8 S.pF (tv / 64) := by rw [c1]; exact b15
  have hr113 : t3.regs.r11.toBitVec = bitAt (tv % 64) := by rw [c1, b12]
  -- 344
  refine run019 (oseg_fx2c E _ t3 S (ctxOf G) (brokenSt level tc.toNat tv st) false false chain
    (Heap ⋆ (OutState os.out O ⋆ R)) tv htv hrax3 hr113 hB3) hT3 ?_
  rintro ⟨t4, pc4⟩ ⟨hpc4, d1, d2, hB4⟩ hT4
  simp only at hpc4 d1 d2 hB4 hT4
  subst hpc4
  rw [child_false_eq] at hB4
  have hrsp4 : t4.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16 := by rw [d1, c1]; exact hrsp2
  -- 345 to 348
  refine run019 (oseg_fx2d E _ t4 _ nc (by omega) hrsp4
    (by rw [setF_ne _ _ (by decide)]; exact hbnc) hB4) hT4 ?_
  rintro ⟨t5, pc5⟩ ⟨hpc5, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, hB5⟩ hT5
  simp only at hpc5 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 hB5 hT5
  subst hpc5
  have hfx : setF (setF b .s18 t2.regs.r9.toBitVec.toInt) .s10 t4.regs.r11.toBitVec.toInt =
      ofxB b tv := by
    rw [d1, c1, b14, b12]; rfl
  rw [hfx] at hB5
  have hrsp5 : t5.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16 := by rw [e1]; exact hrsp4
  -- 348: the call
  refine run019 (oseg_oc E (ofxB b tv) t5 _ (nodeStack n (level + 1) dR) hD2 hED' hrsp5 hB5) hT5 ?_
  rintro ⟨t6, pc6⟩ ⟨hpc6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hm6⟩ hT6
  simp only at hpc6 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 hm6 hT6
  subst hpc6
  show Eventually (Proc.step sparseImage) Gp (⟨⟨t6, ocret + -1384⟩, os, none⟩ : Proc)
  rw [ocret_target, show sparseOthernode0 = nodeEntry false from rfl]
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  -- register chains to the entry
  have g_rdi : t6.regs.rdi = E.t.regs.rdi := by
    rw [f2, e10, d1, c1, b10, a10, hr14]
  have g_rsi : t6.regs.rsi = E.t.regs.rsi := by
    rw [f3, e9, d1, c1, b9, a9, hrbp]
  have g_rdx : t6.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (level + 1) := by
    rw [f4, e12, d1, c1, b13]
    show t1.regs.r12.toBitVec.setWidth 32 = _
    rw [a5, hr12, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have g_rcx : t6.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (nc + 1) := by rw [f5]; exact e13
  have g_r8 : t6.regs.r8.toBitVec = nd.1 := by
    rw [f6, e11, d1, c1, b11, a11, hbtt, BitVec.ofInt_toInt]
  have g_rbx : t6.regs.rbx = s.regs.rbx := by rw [f7, e3, d1, c1, b3, a3]
  have g_rbp : t6.regs.rbp = s.regs.rbp := by rw [f8, e4, d1, c1, b4, a4]
  have g_r12 : t6.regs.r12 = s.regs.r12 := by rw [f9, e5, d1, c1, b5, a5]
  have g_r13 : t6.regs.r13 = s.regs.r13 := by rw [f10, e6, d1, c1, b6, a6]
  have g_r14 : t6.regs.r14 = s.regs.r14 := by rw [f11, e7, d1, c1, b7, a7]
  have g_r15 : t6.regs.r15 = s.regs.r15 := by rw [f12, e8, d1, c1, b8, a8]
  have g_df : t6.df = false := by rw [f13, e2, d2, c2, b2, a2]; exact hdf
  refine ProcSpec.call (hN false (Track4SpSweep.childP false level tc.toNat tv st) (nc + 1)
    chain O ((oframeR E.a).At (ofxB b tv) ⋆ (Owned 16 (E.a - BitVec.ofNat 64 16) ⋆
      (Low E 16 (nodeStack n (level + 1) dR) ⋆ R))) ocret)
    ⟨⟨?_, g_df, ?_⟩, by rw [g_rdi, hlab], by rw [g_rsi, hptn], g_rdx, g_rcx,
      by rw [g_r8, tcParent_succ h1 hnd], hT6, by omega, hok, by omega, hlv, hncn, hNO⟩ ?_
  · show t6.regs.rsp.toBitVec.toNat % 16 = 8
    rw [f1]; simp only [Env.a]; bv_omega
  · rw [f1, ← Track4SpSweep.NautyStatics_childP]; exact fp_conv (by ac_rfl) hm6
  rintro os' s2 ⟨hstdin, ⟨chain', hlen', hok', htake', hrsp2', hdf2, ⟨sbx, sbp, s12, s13, s14, s15⟩,
    hm2⟩, hrax, hunw, hT2'⟩
  obtain ⟨hnd', htake''⟩ := chain_keep h1 hnd htake'
  refine hk os' s2 ⟨hstdin, b, chain', nd, tw, hnd', hok', htake''.trans htake, hlen', ?_, hsv,
    hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2, htc0, htcn, ?_, hdf2,
    by rw [s13, g_r13]; exact hr13, by rw [s14, g_r14]; exact hr14,
    by rw [sbp, g_rbp]; exact hrbp, by rw [sbx, g_rbx]; exact hrbx,
    by rw [s12, g_r12]; exact hr12, by rw [s15, g_r15]; exact hr15, hrax, hunw⟩ hT2'
  · unfold OBody
    rw [obody_call E 16 (nodeStack n (level + 1) dR) hD2 hED']
    rw [f1] at hm2
    exact fp_conv (by ac_rfl) hm2
  · rw [hrsp2', f1]; bv_omega

end P

end Track4.Sp.Search.Othernode
