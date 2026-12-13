import Track4.Sp.Fn.Search.Firstpath.Fx
import Track4.Sp.Fn.Search.Firstpath.ChildPure

/-!
# `firstpathnode0`: from `breakout` to the child call (index 163 to 186 or 336)

* `AtFx`: the state at the `call` (`othernode0` at 186, `firstpathnode0` at 336): the statics
  hold `child true level tc tv s'`, the child's arguments are in place, the slots `s30`/`s28`
  hold `bit[tv % 64]` and the offset of `fixedpts`' word.
* `fx_proc`: `AtBk` at 163 to `AtFx`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep bitAt)

/-- The `fixedpts` slots after `ADDELEMENT(fixedpts, tv)`. -/
def fxB (b : FP → Int) (tv : Nat) : FP → Int :=
  setF (setF b .s30 (bitAt (tv % 64)).toInt) .s28 (BitVec.ofNat 64 (8 * (tv / 64))).toInt

/-- At the child call (index 186 or 336). -/
def AtFx (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre nsp : Bool)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E (fxB b tv) (NautyStatics S ctx (Hex.GraphIso.Nauty.child true level tc.toNat tv s') pre nsp
      chain ⋆ (Heap ⋆ Z)) s ∧
    Saved E b ∧
    b .nc = ncv ∧ b .tcThis = nd.1.toInt ∧ b .v08 = tv1 ∧ b .labS = E.t.regs.rdi.toBitVec.toInt ∧
    b .lvl1 = ((level + 1 : Nat) : Int) ∧ b .tc = tc ∧ b .tcsz = tcsz ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 idx ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 tv ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 tv ∧
    s.regs.rsi = E.t.regs.rsi ∧ s.regs.rdi.toBitVec = E.t.regs.rdi.toBitVec ∧
    s.regs.r8.toBitVec = nd.1 ∧
    s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (level + 1) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (ncv + 1)

theorem child_eq_fx {n : Nat} (level tc tv : Nat) (st : Search n) :
    ({ { brokenSt level tc tv st with cosetindex := tv } with
      fixedpts := ({ brokenSt level tc tv st with cosetindex := tv } : Search n).fixedpts.insert tv } :
        Search n) = Hex.GraphIso.Nauty.child true level tc tv st := by
  rw [Track4SpSweep.child_true_eq]

set_option maxHeartbeats 4000000 in
/-- **From `breakout`'s return to the child call** (index 163 to 186 or 336). -/
theorem fx_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre nsp : Bool)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (s : MachineData) (os : OS)
    (Gp : Proc → Prop)
    (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64) (htv : tv < n) (htv1 : tv1 < n)
    (hl : level < 2 ^ 30) (hnc : ncv < 2 ^ 30)
    (hA : AtBk E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z tv cl s' idx s) (hT : Tabs s)
    (hk : ∀ s1, AtFx E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z tv cl s' idx s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) Gp
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf
          (if tv = tv1 then 335 else 186))⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Gp ⟨⟨s, bret⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    hbtcsz, hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12, hr13⟩ := hA
  have hm1 : s.dmem =⋆ NautyStatics S ctx (brokenSt level tc.toNat tv s') pre nsp chain ⋆
      ((frameR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))) := by
    have h : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx
      (brokenSt level tc.toNat tv s') pre nsp chain ⋆ (Heap ⋆ Z))) := hB
    exact fp_conv (by ac_rfl) h
  have hnl := (NautyStatics.open hm1).2.1.nlt
  refine run020 (seg_fx0 E b s S ctx _ pre nsp chain (Heap ⋆ Z) tv htv hr12 hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrbx1, hrbp1, hr121, hr131, hr141, hr151, hrsi1, hrdx1, hr91,
    hrax1, hB1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hrsi1 hrdx1 hr91 hrax1 hB1 hT1
  subst hpc1
  refine run020 (seg_fx1 t1 tv hrdx1 hT1 (seg_fx2 E b _ S ctx _ pre nsp chain (Heap ⋆ Z) tv htv
    (by omega) hED' (by rw [hrsp1, hrsp]) hrax1 hr91 rfl hB1)) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hrbx2, hrbp2, hr122, hr132, hr142, hr152, hrsi2, hr112, hr92,
    hB2⟩ hT2
  simp only at hpc2 hrsp2 hdf2 hrbx2 hrbp2 hr122 hr132 hr142 hr152 hrsi2 hr112 hr92 hB2 hT2
  subst hpc2
  refine run020 (seg_fx3 E b t2 _ tv tv1 level ncv (by omega) (by omega) hl hnc hrsp2
    (by rw [hr122, hr121, hr12]) hbv8 hbnc hblv hB2) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hrsp3, hdf3, hrbx3, hrbp3, hr123, hr133, hr143, hr153, hrsi3, hrdi3, hr83,
    hrdx3, hrcx3, hm3⟩ hT3
  simp only at hpc3 hrsp3 hdf3 hrbx3 hrbp3 hr123 hr133 hr143 hr153 hrsi3 hrdi3 hr83 hrdx3 hrcx3 hm3 hT3
  subst hpc3
  refine hk t3 ⟨b, chain, nd, tw, hnd, hok, htake, ?_, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    hbtcsz, hrep, hnd2, by rw [hrsp3, hrsp2], by rw [hdf3, hdf2, hdf1, hdf], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hrdx3, hrcx3⟩ hT3
  · unfold Body
    rw [fxB, ← child_eq_fx]
    rw [hr112, hr92] at hm3
    exact hm3
  · rw [hr153, hr152, hr151]; exact hr15
  · rw [hr143, hr142, hr141]; exact hr14
  · rw [hrbx3, hrbx2, hrbx1]; exact hrbx
  · rw [hrbp3, hrbp2, hrbp1]; exact hrbp
  · rw [hr123, hr122, hr121]; exact hr12
  · rw [hr133, hr132, hr131]; exact hr13
  · rw [hrsi3, hrsi2, hrsi1, hr14]
  · rw [hrdi3, hblab, BitVec.ofInt_toInt]
  · rw [hr83, hbtc, BitVec.ofInt_toInt]

end Track4.Sp.Search.Firstpath
