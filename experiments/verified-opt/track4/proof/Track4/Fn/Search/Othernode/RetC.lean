import Track4.Fn.Search.Othernode.ChildF
import Track4.Fn.Search.Othernode.InternalQ
import Track4.Fn.Search.Firstpath.RetProc

/-!
# `othernode0`: from the child's return to the short-prune test, or the return (349 to 358/ra)

* `oretSt`: `otherChild`'s state after the child, `fixedpts.erase tv`.
* `OAtW`: the loop's working state at this level (`rsp = E.a`): `OAtL`'s fields with the statics
  at `st` and `needshortprune = nsp`, whatever `rax` holds.
* `oret_proc`: `OAtCh` (349) either returns (`rtn < level`, through `oseg_ret217`) with
  `eax = rtn` and the statics at `oretSt`, or reaches 358 in `OAtW … oretSt … nsp`, where
  `(rtn, nsp) = exitValue (level + 1)` of the child's exit.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv)
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep bitAt)
open Track4.IO (OutState)

/-- The state after the child returns and `DELELEMENT`. -/
abbrev oretSt {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level nc tc tv : Nat) (st : Search n) :
    Search n :=
  { (ochR ctx level nc tc tv st).2 with
    fixedpts := (ochR ctx level nc tc tv st).2.fixedpts.erase tv }

/-- The child loop's working state at this level (`rsp = E.a`). -/
def OAtW (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (pre : Bool)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (nsp : Bool) (tv : Nat) (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = nc ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧ b .tc = tc ∧
    b .tcThis = nd.1.toInt ∧ (∃ w, b .v08 = lo4 (tv1 : Int) w) ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧ 0 ≤ tc ∧ tc < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
    s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r14 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1)) ∧
    s.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (tv : Int))

theorem ofxB_s10 (b : OP → Int) (tv : Nat) : ofxB b tv .s10 = (bitAt (tv % 64)).toInt := by
  simp only [ofxB, setF_self]

theorem ofxB_s18 (b : OP → Int) (tv : Nat) :
    ofxB b tv .s18 = (BitVec.ofNat 64 (8 * (tv / 64))).toInt := by
  rw [ofxB, setF_ne _ _ (by decide), setF_self]

theorem ofxB_ne (b : OP → Int) (tv : Nat) {f : OP} (h1 : f ≠ .s18) (h2 : f ≠ .s10) :
    ofxB b tv f = b f := by
  rw [ofxB, setF_ne _ _ h2, setF_ne _ _ h1]

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **From the child's return** (349): the return when `rtn < level`, else 358. -/
theorem oret_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level nc : Nat) (tc : Int) (tv1 : Nat) (O : List UInt8)
    (R : Mem 64 → Prop) (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) (os0 os : OS)
    (Gp : Proc → Prop) (hED : 152 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hl : level + 1 < 2 ^ 31) (htv : tv < n)
    (hA : OAtCh E S ctx chain0 level nc tc tv1 O R cl st tv os0 os s) (hT : Tabs s)
    (kret : ∀ (chain : List TcNode) (t : MachineData),
      (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).1 < level →
      level ≤ chain.length → ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S ctx (oretSt ctx level nc tc.toNat tv st) false
        (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).2 chain ⋆
        (Heap ⋆ (OutState os.out (O ++ decimalLines
          (emWords ctx false (level + 1) (nc + 1)
            (Hex.GraphIso.Nauty.child false level tc.toNat tv st))) ⋆ R))) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofInt 32 (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).1 →
      Tabs t → Eventually (Proc.step denseImage) Gp ⟨⟨t, E.ra⟩, os, none⟩)
    (kgo : ∀ s1, ¬ (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).1 < level →
      OAtW E S ctx false chain0 level nc (OutState os.out (O ++ decimalLines
          (emWords ctx false (level + 1) (nc + 1)
            (Hex.GraphIso.Nauty.child false level tc.toNat tv st))) ⋆ R) tc tv1 cl
        (oretSt ctx level nc tc.toNat tv st)
        (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).2 tv s1 → Tabs s1 →
      Eventually (Proc.step denseImage) Gp ⟨⟨s1, chunk019.toExecutable.addrOf 358⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp ⟨⟨s, ocret⟩, os, none⟩ := by
  obtain ⟨-, b, chain, nd, tw, hnd, hok, htake, hlen, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep,
    hnd2, htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15, hrax, hunw⟩ := hA
  obtain ⟨hrv0, hrv1⟩ := Track4.Search.Firstpath.exitValue_range hunw
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := hrbx.trans hrdx
  refine run019 (oseg_er0 E (ofxB b tv) s S ctx _ false _ chain _ tv htv hrsp (ofxB_s10 b tv)
    (ofxB_s18 b tv) hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, a1, a2, a3, a4, a5, a6, a7, a8, a9, hB1⟩ hT1
  simp only at hpc1 a1 a2 a3 a4 a5 a6 a7 a8 a9 hB1 hT1
  subst hpc1
  refine run019 (oseg_er1 E _ t1 _ level (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).1 (by omega) (by omega) (by omega) hED hED'
    (by rw [a1]; exact hrsp) (by rw [a3]; exact hrax) (by rw [a4]; exact hrbx') hB1) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ hT2
  simp only at hpc2 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 hT2
  subst hpc2
  have hB2 : OBody E (ofxB b tv) (NautyStatics S ctx (oretSt ctx level nc tc.toNat tv st) false
      (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).2 chain ⋆
      (Heap ⋆ (OutState os.out (O ++ decimalLines (emWords ctx false (level + 1) (nc + 1)
        (Hex.GraphIso.Nauty.child false level tc.toNat tv st))) ⋆ R))) t2 := by
    unfold OBody; rw [b10]; exact hB1
  have hsv' : OSaved E (ofxB b tv) := (hsv.set _ (by decide)).set _ (by decide)
  by_cases hc : (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).1 < level
  · rw [_root_.if_pos hc]
    refine run019 (oseg_ret217 E _ _ t2 (by omega) hED'
      (BitVec.ofInt 32 (exitValue (level + 1) (ochR ctx level nc tc.toNat tv st).1).1) b1 (by rw [b2, a2, hdf]) hB2 hsv'
      (by rw [b3, a3]; exact hrax)) hT2 ?_
    rintro ⟨t, pct⟩ ⟨hpct, hret, hraxt⟩ hTt
    simp only at hpct hret hraxt hTt
    subst hpct
    have hlen' : level ≤ chain.length := by omega
    exact kret chain t hc hlen' hok htake hret hraxt hTt
  · rw [_root_.if_neg hc]
    refine kgo t2 hc ⟨ofxB b tv, chain, nd, tw, hnd, hok, htake, hB2, hsv',
      by rw [ofxB_ne _ _ (by decide) (by decide)]; exact hbnc,
      by rw [ofxB_ne _ _ (by decide) (by decide)]; exact hbret,
      by rw [ofxB_ne _ _ (by decide) (by decide)]; exact hbtc,
      by rw [ofxB_ne _ _ (by decide) (by decide)]; exact hbtt,
      by rw [ofxB_ne _ _ (by decide) (by decide)]; exact hv08, hrep, hnd2, htc0, htcn, b1,
      by rw [b2, a2, hdf], by rw [b7, a7]; exact hr13, by rw [b8, a8]; exact hr14,
      by rw [b5, a5]; exact hrbp, by rw [b4, a4]; exact hrbx, by rw [b6, a6]; exact hr12,
      by rw [b9, a9]; exact hr15⟩ hT2

end P

end Track4.Search.Othernode
