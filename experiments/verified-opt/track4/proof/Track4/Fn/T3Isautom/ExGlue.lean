import Track4.Fn.T3Isautom.ExSpec
import Track4.Fn.T3Isautom.ExLayout
import Track4.Fn.T3Isautom.Entry

/-!
# `t3_isautom` in the dense image (EW4): `jmp t3_iaex`, the fast path, the fallback

`chunk058` starts with `jmp t3_iaex` (`jmp_step`, target `xA 0` by `jmp_iaex`); `t3_iaex`
(`Ex.iaex_spec`, lifted by `lift80`) returns `runE`'s answer, which is `run`'s (`runE_eq_run`),
or jumps back to the old body (`jmp_orig`), which runs from an `Ent t` state (`ia_spec`, lifted by
`liftB`) and meets `t`'s calling convention (`Ent.call`, `Ent.done`).
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg chunk058 chunk058_layout chunk058_eventually')
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

section
attribute [local instance] chunk058_layout

set_option maxHeartbeats 4000000 in
/-- `chunk058`'s first directive, `jmp t3_iaex`. -/
theorem jmp_step (t : MachineData) :
    Eventually (step1 chunk058.toExecutable)
      (fun st => st.pc = chunk058.toExecutable.addrOf 1 + 4219 ∧ st.data = t)
      ⟨t, chunk058.toExecutable.addrOf 0⟩ := by
  sym => kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl⟩

end

/-- `t3_isautom` in the dense image, from its entry, given the model's answer `b`. -/
theorem dense_ia (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (rws : Array (VSet n))
    (hcall : SysV.Call 96 (IRest R n M g gw pp perm) ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrep : ∀ v < n, SetRep (fun k => gw (M * v + k)) M rws[v]!)
    (hperm : ∀ x < n, perm[x]! < n) (hb : Bnd n M) (b : Bool)
    (hrun : run (par n M gw perm) = some b) :
    Eventually (step1 denseProg.toExecutable) (Done t (IRest R n M g gw pp perm) ra b)
      ⟨t, (letI := chunk058_layout; chunk058.toExecutable.addrOf 0)⟩ := by
  have hrunE : runE (par n M gw perm) = some b := by
    rw [runE_eq_run _ hb.1 (rows_lt _ rfl rws hrep)]; exact hrun
  refine eventually_trans _ _ _ _ (chunk058_eventually' (jmp_step t)) fun st hst => ?_
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hd⟩ := hst
  dsimp only at hpc hd
  subst d
  have hpc' := hpc.trans jmp_iaex
  subst hpc'
  have hE := lift80 (by
    letI := L80
    exact Ex.iaex_spec t ra R M g gw pp perm rws hcall hrdi hrsi hrcx hr8 hrep hperm hb b hrunE)
  refine eventually_trans _ _ _ _ hE fun st hst => ?_
  rcases hst with h | ⟨hpc, he⟩
  · exact .done _ h
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc he
  have hpc' := hpc.trans jmp_orig
  subst hpc'
  have hB := liftB (by
    letI := LB
    exact ia_spec d ra R M g gw pp perm rws (he.call hcall) (by rw [he.rdi]; exact hrdi)
      (by rw [he.rsi]; exact hrsi) (by rw [he.rcx]; exact hrcx) (by rw [he.r8]; exact hr8)
      hrep hperm hb b hrun)
  exact eventually_trans _ _ _ _ hB fun st h => .done _ (he.done h)

end Track3.Isautom
