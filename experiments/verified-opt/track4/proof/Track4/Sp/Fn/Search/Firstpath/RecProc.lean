import Track4.Sp.Fn.Search.Firstpath.Clamp

/-!
# `firstpathnode0`: `recover` after a child (index 199 to 135)

* `seg_rec`: the rescan and the clamps, the statics becoming `recover nautyInf level st`.
* `rec_proc`: from `AtRec` (199) to `AtMid` (135) with the recovered state.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)

theorem clamps_recover {n : Nat} (level : Nat) (st : Search n) :
    clamp4 level (clamp3 level (clamp2 level (clamp1 level (Track4SpSweep.reopenK level n st)))) =
      Hex.GraphIso.Nauty.recover nautyInf level st := by
  rw [Hex.GraphIso.Nauty.recover, recoverLevels_clamps, NautyVerified.Spec.recoverPtn_eq]

theorem orbits_ite {n : Nat} (c : Prop) [Decidable c] (a b : Search n) :
    (if c then a else b).orbits = if c then a.orbits else b.orbits := by
  split <;> rfl

theorem clamp12_orbits {n : Nat} (level : Nat) (st : Search n) :
    (clamp2 level (clamp1 level st)).orbits = st.orbits := by
  simp only [clamp1, clamp2, orbits_ite, ite_self]

theorem recover_orbits {n : Nat} (level : Nat) (st : Search n) :
    (Hex.GraphIso.Nauty.recover nautyInf level st).orbits = st.orbits := by
  rw [← clamps_recover]
  simp only [clamp1, clamp2, clamp3, clamp4, orbits_ite, ite_self]

section R
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
/-- **`recover`** (index 199 to 135). -/
theorem seg_rec (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (X : Mem 64 → Prop) (level tv : Nat) (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31) (htv : tv < n)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hb : b .lvl1 = ((level + 1 : Nat) : Int))
    (hr14 : s.regs.r14.toBitVec = S.ptn)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 tv)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ X) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 135 ∧
      t.data.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (Hex.GraphIso.Nauty.recover nautyInf level st).orbits[tv]! ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      Body E b (NautyStatics S ctx (Hex.GraphIso.Nauty.recover nautyInf level st) pre nsp chain ⋆ X) t.data)
      ⟨s, chunk020.toExecutable.addrOf 199⟩ := by
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (X ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
  refine eventually_trans _ _ _ _ (rec_loop s S ctx st pre nsp chain _ level h1 (by omega) hr14 hrbx hm0)
    fun ⟨t1, pc1⟩ ⟨hpc, a1, a2, a3, a4, a5, a6, a7, a8, am⟩ => ?_
  simp only at hpc a1 a2 a3 a4 a5 a6 a7 a8 am
  subst hpc
  have am' : t1.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆
      (NautyStatics S ctx (Track4SpSweep.reopenK level n st) pre nsp chain ⋆ X)) := fp_conv (by ac_rfl) am
  refine eventually_trans _ _ _ _ (seg_cl1 E b t1 S ctx _ pre nsp chain X level hl
    (by rw [a1]; exact hrsp) hb (by rw [a3]; exact hrbx) am')
    fun ⟨t2, pc2⟩ ⟨hpc, b1, b2, b3, b4, b5, b6, b7, b8, bm⟩ => ?_
  simp only at hpc b1 b2 b3 b4 b5 b6 b7 b8 bm
  subst hpc
  have bm' := fp_conv (Y := NautyStatics S ctx (clamp1 level (Track4SpSweep.reopenK level n st)) pre nsp chain ⋆
    (X ⋆ ((frameR E.a).At b ⋆ Outer E))) (by ac_rfl) bm
  refine eventually_trans _ _ _ _ (seg_cl2 t2 S ctx _ pre nsp chain _ level hl
    (by rw [b3, a3]; exact hrbx) bm')
    fun ⟨t3, pc3⟩ ⟨hpc, c1, c2, c0, c3, c4, c5, c6, c7, c8, cm⟩ => ?_
  simp only at hpc c1 c2 c0 c3 c4 c5 c6 c7 c8 cm
  subst hpc
  refine eventually_trans _ _ _ _ (seg_cl3 t3 S ctx _ pre nsp chain _ tv htv
    (by rw [c6, b6, a6]; exact hr13) cm)
    fun ⟨t4, pc4⟩ ⟨hpc, d0, d1, d2, d3, d4, d5, d6, d7, d8, dm⟩ => ?_
  simp only at hpc d0 d1 d2 d3 d4 d5 d6 d7 d8 dm
  subst hpc
  refine eventually_trans _ _ _ _ (seg_cl4 t4 S ctx
    (clamp2 level (clamp1 level (Track4SpSweep.reopenK level n st))) pre nsp chain
    (X ⋆ ((frameR E.a).At b ⋆ Outer E)) level hl
    (by rw [d3, c3, b3, a3]; exact hrbx) (by rw [dm]; exact cm))
    fun ⟨t5, pc5⟩ ⟨hpc, e1, e2, e0, e3, e4, e5, e6, e7, e8, em⟩ => ?_
  simp only at hpc e1 e2 e0 e3 e4 e5 e6 e7 e8 em
  subst hpc
  refine eventually_weaken _ _ _ _ (fun ⟨t6, pc6⟩ ⟨hpc, f1, f2, f0, f3, f4, f5, f6, f7, f8, fm⟩ => ?_)
    (seg_cl5 t5 S ctx (clamp3 level (clamp2 level (clamp1 level (Track4SpSweep.reopenK level n st))))
      pre nsp chain (X ⋆ ((frameR E.a).At b ⋆ Outer E)) level hl (by rw [e3, d3, c3, b3, a3]; exact hrbx) em)
  simp only at hpc f1 f2 f0 f3 f4 f5 f6 f7 f8 fm
  rw [clamps_recover] at fm
  refine ⟨hpc, ?_, by rw [f1, e1, d1, c1, b1, a1], by rw [f2, e2, d2, c2, b2, a2],
    by rw [f3, e3, d3, c3, b3, a3], by rw [f4, e4, d4, c4, b4, a4], by rw [f5, e5, d5, c5, b5, a5],
    by rw [f6, e6, d6, c6, b6, a6], by rw [f7, e7, d7, c7, b7, a7], by rw [f8, e8, d8, c8, b8, a8],
    fp_conv (by ac_rfl) fm⟩
  rw [f0, e0, d0, recover_orbits, clamp12_orbits]

end R

/-- **`recover` in the process** (index 199 to 135): `AtRec` to `AtMid` with
`recover nautyInf level st`. -/
theorem rec_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (st : Search n) (idx : Nat) (s : MachineData) (os : OS)
    (G : Proc → Prop) (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31) (htv : tv < n)
    (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hA : AtRec E S ctx chain0 level ncv tc tv1 tcsz Z tv cl st idx s) (hT : Tabs s)
    (hk : ∀ s1, AtMid E S ctx false false chain0 level ncv tc tv1 tcsz Z tv cl
        (Hex.GraphIso.Nauty.recover nautyInf level st) idx s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 135)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 199)⟩, os, none⟩ := by
  obtain ⟨rv, b, chain, nd, tw, hnd, hok, htake, hlen, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    htcsz, hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12, hr13, -⟩ := hA
  refine run020 (seg_rec E b s S ctx st false false chain (Heap ⋆ Z) level tv h1 hl htv hrsp hblv
    (by rw [hr14]; exact hptn) hr13 (by rw [hrbx]; exact hrdx) hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, hax, g1, g2, g3, g4, g5, g6, g7, g8, gB⟩ hT1
  simp only at hpc hax g1 g2 g3 g4 g5 g6 g7 g8 gB hT1
  subst hpc
  exact hk t1 ⟨⟨b, chain, nd, tw, hnd, hok, htake, gB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    htcsz, hrep, hnd2, by rw [g1]; exact hrsp, by rw [g2]; exact hdf, by rw [g8]; exact hr15,
    by rw [g7]; exact hr14, by rw [g3]; exact hrbx, by rw [g4]; exact hrbp,
    by rw [g5]; exact hr12⟩, hax⟩ hT1

end Track4.Sp.Search.Firstpath
