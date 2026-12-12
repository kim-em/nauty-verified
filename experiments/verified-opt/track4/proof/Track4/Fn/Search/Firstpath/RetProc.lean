import Track4.Fn.Search.Firstpath.Ret

/-!
# `firstpathnode0`: from the child's return to the unwind test (index 187/337 to 196 or 285)

* `retSt`: the sweep state after the child, as `firstChild` builds it before the exit test:
  `afterChildFirst level tv1` on the first child, then `fixedpts.erase tv`.
* `AtRet`: the state at 196 (go on at this level) or 285 (`L403403`, unwind): `AtHead`'s fields
  with the statics at `retSt`, `needshortprune = nsp`, `pre = false`, and `eax = rv`.
* `ret_proc`: `AtCh` at 187/337 to `AtRet` at `if rv < level then 285 else 196`, where
  `(rv, nsp) = exitValue (level + 1) (chR ..).1`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep bitAt)
open Track4.IO (OutState)

/-- The state after the child returns, `afterChildFirst` (first child) and `DELELEMENT`:
`firstChild`'s `s`. -/
abbrev retSt {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level ncv tc tv1 tv : Nat) (s' : Search n) :
    Search n :=
  let s := if tv == tv1 then Hex.GraphIso.Nauty.afterChildFirst level tv1 (chR ctx level ncv tc tv1 tv s').2
    else (chR ctx level ncv tc tv1 tv s').2
  { s with fixedpts := s.fixedpts.erase tv }

/-- At 196 or 285: the statics hold `st`, `needshortprune = nsp`, `eax = rv`. -/
def AtRet (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (chain0 : List TcNode)
    (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop) (tv : Nat) (cl : VSet n)
    (st : Search n) (nsp : Bool) (idx : Nat) (rv : Int) (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    level + 1 ≤ chain.length ∧
    Body E b (NautyStatics S ctx st false nsp chain ⋆ (Heap ⋆ Z)) s ∧
    Saved E b ∧
    b .nc = ncv ∧ b .tcThis = nd.1.toInt ∧ b .v08 = tv1 ∧ b .labS = E.t.regs.rdi.toBitVec.toInt ∧
    b .lvl1 = ((level + 1 : Nat) : Int) ∧ b .tc = tc ∧ b .tcsz = tcsz ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 idx ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 tv ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 tv ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 rv

theorem fxB_s28 (b : FP → Int) (tv : Nat) :
    BitVec.ofInt 64 (fxB b tv .s28) = BitVec.ofNat 64 (8 * (tv / 64)) := by
  simp only [fxB, setF, ite_true, BitVec.ofInt_toInt]

theorem fxB_s30 (b : FP → Int) (tv : Nat) :
    BitVec.ofInt 64 (fxB b tv .s30) = bitAt (tv % 64) := by
  simp only [fxB, setF, ite_true, BitVec.ofInt_toInt, reduceCtorEq, ite_false]

theorem fxB_ne (b : FP → Int) (tv : Nat) {f : FP} (h1 : f ≠ .s28) (h2 : f ≠ .s30) :
    fxB b tv f = b f := by
  simp only [fxB, setF, h1, h2, ite_false]

/-- `exitValue`'s level lies in `[0, level + 1]` when the unwind targets are `< level + 1`. -/
theorem exitValue_range {level : Nat} {e : Hex.GraphIso.Nauty.Exit}
    (h : ∀ tg sh, e = .unwind tg sh → tg < level + 1) :
    0 ≤ (exitValue (level + 1) e).1 ∧ (exitValue (level + 1) e).1 ≤ level + 1 := by
  rcases e with _ | ⟨tg, sh⟩ | _
  · simp only [exitValue]; omega
  · have := h tg sh rfl; simp only [exitValue]; omega
  · simp only [exitValue]; omega

set_option maxHeartbeats 4000000 in
/-- **From the child's return to the unwind test** (index 187 or 337, to 285 if
`rtn < level`, else 196). -/
theorem ret_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat)
    (O : List UInt8) (R : Mem 64 → Prop) (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat)
    (s : MachineData) (os0 os : OS) (Gp : Proc → Prop)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hl : level + 1 < 2 ^ 31) (htv : tv < n) (htv1 : tv1 < 2 ^ 31)
    (hA : AtCh E S ctx chain0 level ncv tc tv1 tcsz O R tv cl s' idx os0 os s) (hT : Tabs s)
    (hk : ∀ s1, AtRet E S ctx chain0 level ncv tc tv1 tcsz
        (OutState os.out (O ++ decimalLines (emWords ctx (tv == tv1) (level + 1) (ncv + 1)
          (Hex.GraphIso.Nauty.child true level tc.toNat tv s'))) ⋆ R) tv cl
        (retSt ctx level ncv tc.toNat tv1 tv s')
        (exitValue (level + 1) (chR ctx level ncv tc.toNat tv1 tv s').1).2 idx
        (exitValue (level + 1) (chR ctx level ncv tc.toNat tv1 tv s').1).1 s1 →
      Tabs s1 → Eventually (Proc.step denseImage) Gp
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf
          (if (exitValue (level + 1) (chR ctx level ncv tc.toNat tv1 tv s').1).1 < level
            then 285 else 196))⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf
        (if tv = tv1 then 337 else 187))⟩, os, none⟩ := by
  obtain ⟨-, b, chain, nd, tw, hnd, hok, htake, hlen, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    hbtcsz, hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12, hr13, hrax, hunw⟩ := hA
  obtain ⟨hrv0, hrv1⟩ := exitValue_range hunw
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := hrbx.trans hrdx
  have hB' := hB
  unfold Body at hB'
  have hsv' : ∀ v, Saved E (setF (fxB b tv) .kill v) := fun v =>
    ((hsv.set _ (by decide)).set _ (by decide)).set _ (by decide)
  have hb8 : fxB b tv .v08 = tv1 := by rw [fxB_ne _ _ (by decide) (by decide), hbv8]
  by_cases h : tv = tv1
  · rw [_root_.if_pos h]
    refine run020 (seg_fr E (fxB b tv) s S ctx _ false _ chain _ level tv1 (by omega) htv1 hrsp hb8
      hrbx' hB') hT ?_
    rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrax1, hrbx1, hrbp1, hr121, hr131, hr141, hr151, hr111, hr91,
      hm1⟩ hT1
    simp only at hpc1 hrsp1 hdf1 hrax1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hr111 hr91 hm1 hT1
    subst hpc1
    refine run020 (seg_er E _ t1 S ctx _ false _ chain _ tv level _ htv (by omega) hrv0 (by omega)
      (by rw [hr91, fxB_s28]) (by rw [hr111, fxB_s30])
      (by rw [hrax1]; exact hrax) (by rw [hrbx1]; exact hrbx') hm1) hT1 ?_
    rintro ⟨t2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hrax2, hrbx2, hrbp2, hr122, hr132, hr142, hr152, hm2⟩ hT2
    simp only at hpc2 hrsp2 hdf2 hrax2 hrbx2 hrbp2 hr122 hr132 hr142 hr152 hm2 hT2
    subst hpc2
    have hst : retSt ctx level ncv tc.toNat tv1 tv s' =
        { Hex.GraphIso.Nauty.afterChildFirst level tv1 (chR ctx level ncv tc.toNat tv1 tv s').2 with
          fixedpts := (Hex.GraphIso.Nauty.afterChildFirst level tv1
            (chR ctx level ncv tc.toNat tv1 tv s').2).fixedpts.erase tv } := by
      subst h; simp only [retSt, beq_self_eq_true, ite_true]
    refine hk t2 ⟨_, chain, nd, tw, hnd, hok, htake, hlen, ?_, hsv' 1,
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbnc],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbtc],
      by rw [setF_ne _ _ (by decide), hb8],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hblab],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hblv],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbtc'],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbtcsz],
      hrep, hnd2, by rw [hrsp2, hrsp1, hrsp], by rw [hdf2, hdf1, hdf], by rw [hr152, hr151, hr15],
      by rw [hr142, hr141, hr14], by rw [hrbx2, hrbx1, hrbx], by rw [hrbp2, hrbp1, hrbp],
      by rw [hr122, hr121, hr12], by rw [hr132, hr131, hr13], by rw [hrax2, hrax1, hrax]⟩ hT2
    rw [hst]; exact hm2
  · rw [_root_.if_neg h]
    refine run020 (seg_or E (fxB b tv) s _ hrsp hB') hT ?_
    rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrax1, hrbx1, hrbp1, hr121, hr131, hr141, hr151, hr111, hr91,
      v, hm1⟩ hT1
    simp only at hpc1 hrsp1 hdf1 hrax1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hr111 hr91 hm1 hT1
    subst hpc1
    refine run020 (seg_er E _ t1 S ctx _ false _ chain _ tv level _ htv (by omega) hrv0 (by omega)
      (by rw [hr91, fxB_s28]) (by rw [hr111, fxB_s30])
      (by rw [hrax1]; exact hrax) (by rw [hrbx1]; exact hrbx') hm1) hT1 ?_
    rintro ⟨t2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hrax2, hrbx2, hrbp2, hr122, hr132, hr142, hr152, hm2⟩ hT2
    simp only at hpc2 hrsp2 hdf2 hrax2 hrbx2 hrbp2 hr122 hr132 hr142 hr152 hm2 hT2
    subst hpc2
    have hst : retSt ctx level ncv tc.toNat tv1 tv s' =
        { (chR ctx level ncv tc.toNat tv1 tv s').2 with
          fixedpts := (chR ctx level ncv tc.toNat tv1 tv s').2.fixedpts.erase tv } := by
      have : (tv == tv1) = false := by simpa using h
      simp only [retSt, this, Bool.false_eq_true, ite_false]
    refine hk t2 ⟨_, chain, nd, tw, hnd, hok, htake, hlen, ?_, hsv' v,
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbnc],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbtc],
      by rw [setF_ne _ _ (by decide), hb8],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hblab],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hblv],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbtc'],
      by rw [setF_ne _ _ (by decide), fxB_ne _ _ (by decide) (by decide), hbtcsz],
      hrep, hnd2, by rw [hrsp2, hrsp1, hrsp], by rw [hdf2, hdf1, hdf], by rw [hr152, hr151, hr15],
      by rw [hr142, hr141, hr14], by rw [hrbx2, hrbx1, hrbx], by rw [hrbp2, hrbp1, hrbp],
      by rw [hr122, hr121, hr12], by rw [hr132, hr131, hr13], by rw [hrax2, hrax1, hrax]⟩ hT2
    rw [hst]; exact hm2

end Track4.Search.Firstpath
