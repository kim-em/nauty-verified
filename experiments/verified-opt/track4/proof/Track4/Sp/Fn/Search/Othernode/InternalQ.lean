import Track4.Sp.Fn.Search.Othernode.InternalP
import Track4.Sp.Fn.Search.Othernode.InternalB
import Track4.Sp.Fn.Search.Othernode.Ret
import Track4.Sp.Fn.Search.Firstpath.Loop2

/-!
# `othernode0`: into the child loop in the process (index 311 to 320, or the return)

* `OAtL`: the child loop's head (`L4026f4`, index 320) with cursor `tv` (in `r15d`), the cell's
  first element `tv1` in the low half of `v08`, the (pruned) cell `cl`, the statics at `st`;
  `r12d = level + 1`, `r14 = lab`, `tcThis = tcnode_this`.
* `oint_first`: from `OAtN` (311): when the cell is empty (`cl.nextElem none = none`) the node
  returns `level - 1` with the statics unchanged (`oseg_i3`'s `js`, `oseg_ret`); otherwise its
  first element `tv1` gives `OAtL … tv1 … tv1` at 320 (`oseg_i3`, `oseg_i4`).
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)
open NautyVerified.Proofs.Nextelement (NextSpec)

/-- The child loop's head (index 320) with cursor `tv`. -/
def OAtL (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre : Bool)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx st pre false chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = nc ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧ b .tc = tc ∧
    b .tcThis = nd.1.toInt ∧ (∃ w, b .v08 = lo4 (tv1 : Int) w) ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧ 0 ≤ tc ∧ tc < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
    s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r14 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1)) ∧
    s.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (tv : Int))

/-- `nextelement(tcell, m, -1)`'s result against the cell. -/
theorem onext_first {n M : Nat} {tw : Nat → BitVec 64} {cl : VSet n} {r : BitVec 32}
    (hrep : SetRep tw M cl) (hnx : NextSpec tw M (-1) r.toInt) (hn : n < 2 ^ 31) :
    (cl.nextElem none = none ∧ r = BitVec.ofInt 32 (-1)) ∨
      ∃ tv1, cl.nextElem none = some tv1 ∧ tv1 < n ∧ r = BitVec.ofInt 32 (tv1 : Int) := by
  have e := Track4.Fn.RefineP.pk_nextElem (Track4.Fn.RefineP.pk_hrep hrep) hrep.1 (pos := none) hnx
  cases hne : cl.nextElem none with
  | none =>
    rw [hne] at e
    have hr : r.toInt = -1 := by
      by_cases h : r.toInt = -1
      · exact h
      · rw [if_neg h] at e; cases e
    exact .inl ⟨rfl, BitVec.eq_of_toInt_eq (by rw [hr]; decide)⟩
  | some tv1 =>
    obtain ⟨h1, h2⟩ := Track4.Sp.Search.Firstpath.first_elem hrep hnx hne hn
    refine .inr ⟨tv1, rfl, h2, ?_⟩
    rw [h1, BitVec.ofInt_natCast]

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **Into the child loop** (index 311 to 320), or the return on an empty cell. -/
theorem oint_first (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre : Bool)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (st : Search n) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hED : 136 ≤ E.D) (hED' : E.D < 2 ^ 64) (hl1 : 1 ≤ level)
    (hl : level + 1 < 2 ^ 31)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hA : OAtN E S ctx pre chain0 level nc code Z ct st s) (hT : Tabs s)
    (hkE : ct.2.1.nextElem none = none → ∀ (chain : List TcNode) (t : MachineData),
      level ≤ chain.length → ChainOk S.M chain → chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S ctx st pre false chain ⋆ (Heap ⋆ Z)) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) → Tabs t →
      Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩)
    (hkL : ∀ tv1, ct.2.1.nextElem none = some tv1 → ∀ s',
      OAtL E S ctx pre chain0 level nc Z ct.1 tv1 ct.2.1 st tv1 s' → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 320⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, onret0⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hbtc, htcsz, hrep, hnd2,
    htc1, htc2, hrsp, hdf, hr14, hr13, hr12, hrbp, hrbx, hnx⟩ := hA
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx st pre false chain ⋆
        (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hS.nlt
  have hlen : level ≤ chain.length := by
    have := (List.getElem?_eq_some_iff.1 hnd).1; omega
  rcases onext_first hrep hnx (by omega) with ⟨hne, hv⟩ | ⟨tv1, hne, htv, hv⟩
  · refine run019 (oseg_i3 E b s _ (-1) (by omega) (by omega) hrsp hv hB) hT ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hrsp1, hdf1, -, -, -, -, -, -, hB1⟩ hT1
    simp only at hpc1 hrsp1 hdf1 hB1 hT1
    subst hpc1
    simp only [show ((-1 : Int) < 0) = True from eq_true (by omega), ite_true]
    have hsv1 : OSaved E (setF b .v08 (lo4 (-1) (b .v08))) := hsv.set _ (by decide)
    refine run019 (oseg_ret E _ _ s1 hED hED' (by rw [hrsp1]; exact hrsp) (by rw [hdf1, hdf])
      hB1 hsv1) hT1 ?_
    rintro ⟨t, pct⟩ ⟨hpct, hret', hraxt⟩ hTt
    simp only at hpct hret' hraxt hTt
    subst hpct
    refine hkE hne chain t hlen hok htake hret' ?_ hTt
    rw [hraxt, setF_ne _ _ (by decide)]; exact hret
  · refine run019 (oseg_i3 E b s _ (tv1 : Int) (by omega) (by omega) hrsp hv hB) hT ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hr151, hrbx1, hrbp1, hr121, hr131, hr141, hB1⟩ hT1
    simp only at hpc1 hrsp1 hdf1 hr151 hrbx1 hrbp1 hr121 hr131 hr141 hB1 hT1
    subst hpc1
    simp only [show ((tv1 : Int) < 0) = False from eq_false (by omega), ite_false]
    refine run019 (oseg_i4a s1 level (by rw [hrbx1, hrbx, hrdx])) hT1 ?_
    rintro ⟨s1', pc1'⟩ ⟨hpc1', va, hva, hs1'⟩ hT1'
    simp only at hpc1' hs1' hT1'
    subst hpc1' hs1'
    refine run019 (oseg_i4 E _ _ _ level (by rw [hrsp1]; exact hrsp) hva hB1) hT1' ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hr122, hr142, hrbx2, hrbp2, hr132, hr152, hB2⟩ hT2
    simp only at hpc2 hrsp2 hdf2 hr122 hr142 hrbx2 hrbp2 hr132 hr152 hB2 hT2
    subst hpc2
    refine hkL tv1 hne s2 ⟨_, chain, nd, tw, hnd, hok, htake, hB2,
      (hsv.set _ (by decide)).set _ (by decide), ?_, ?_, ?_, ?_, ⟨b .v08, ?_⟩, hrep, hnd2, htc1, htc2,
      by rw [hrsp2, hrsp1]; exact hrsp, by rw [hdf2, hdf1, hdf],
      by rw [hr132, hr131]; exact hr13, by rw [hr142, hr121]; exact hr12,
      by rw [hrbp2, hrbp1]; exact hrbp, by rw [hrbx2, hrbx1]; exact hrbx, hr122,
      by rw [hr152]; exact hr151⟩ hT2
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbnc
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hret
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbtc
    · rw [setF_self, hr141, hr14]
    · rw [setF_ne _ _ (by decide), setF_self]

end P

end Track4.Sp.Search.Othernode
