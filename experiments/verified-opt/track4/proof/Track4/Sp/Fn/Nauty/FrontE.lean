import Track4.Sp.Fn.Nauty.FrontC2

/-!
# `nauty()`: index 569 to `firstpathnode0`'s entry

`fe_seg` chains `fc569`, `fc573`, `fc576`, `fc582`, `fc590` and `fc598`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000

section
attribute [local instance] chunk025_layout

set_option maxHeartbeats 2000000 in
/-- **Index 569 to `firstpathnode0`'s entry.** -/
theorem fe_seg (s : MachineData) (B : NautyF → Int) (fv : FrF → Int) (T : StatsF → Int)
    (Q : Mem 64 → Prop) (sp sb ws : BitVec 64) (M nc : Nat) (o : Int)
    (hm : s.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      ((statsR sb).At T ⋆ Q))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hl08 : fv .l08 = lo4 o M)
    (hl24 : BitVec.ofInt 32 (fv .l24) = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int))
    (hl30 : BitVec.ofInt 64 (fv .l30) = ws) (hr13 : s.regs.r13.toBitVec = sb)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 nc) (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st =>
      st.pc = Track4.Sp.NautyState.sparseFirstpathnode0 ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.rdi = s.regs.rbp ∧ st.data.regs.rsi = s.regs.rbx ∧
      st.data.regs.rdx.toBitVec = 1#64 ∧
      st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 nc ∧
      st.data.regs.r8.toBitVec = 0x4341d0#64 ∧
      (st.data.dmem =⋆ RetCell (A 599) (sp - 144) ⋆
        (nautyR.At (fcB (setF (setF B .noncheaplevel 1) .eqlevCanon (-1)) ws
          (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M)))) ⋆
        ((frR (sp - 136)).At fv ⋆ ((statsR sb).At (setF T .errstatus 0) ⋆ Q)))))
      ⟨s, A 569⟩ := by
  refine eventually_trans _ _ _ _ (fc569 s B fv _ sp M o hm hsp hl08 hM0 hM)
    fun σ ⟨hpc, k1, j1, hcx1, hm1⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc k1 j1 hcx1 hm1; subst hpc
  refine eventually_trans _ _ _ _ (fc573 s1 _ fv _ sp M hm1 (by rw [k1.rsp]; exact hsp) hcx1
    hl24 hM0 hM) fun σ ⟨hpc, k2, j2, c2, hm2⟩ => ?_
  obtain ⟨s2, pc2⟩ := σ
  simp only at hpc k2 j2 c2 hm2; subst hpc
  have k12 := k1.trans k2
  refine eventually_trans _ _ _ _ (fc576 s2 fv _ sp M (sep_swap hm2)
    (by rw [k12.rsp]; exact hsp) (by rw [c2]; exact hcx1) hl24 hM0 hM)
    fun σ ⟨hpc, k3, j3, hd3, hcx3⟩ => ?_
  obtain ⟨s3, pc3⟩ := σ
  simp only at hpc k3 j3 hd3 hcx3; subst hpc
  have k123 := k12.trans k3
  have hm3 : s3.dmem =⋆ (frR (sp - 136)).At fv ⋆ ((statsR sb).At T ⋆
      (nautyR.At (setF (setF B .noncheaplevel 1) .eqlevCanon (-1)) ⋆ (Owned 8 (sp - 144) ⋆ Q))) := by
    rw [hd3]; exact nb_sep_ac (by ac_rfl) hm2
  refine eventually_trans _ _ _ _ (fc582 s3 fv T _ sp sb ws M nc hm3
    (by rw [k123.rsp]; exact hsp) hl30 hcx3 (by rw [j3, j2, j1]; exact hr13)
    (by rw [k123.r12]; exact hr12) hM)
    fun σ ⟨hpc, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hm4⟩ => ?_
  obtain ⟨s4, pc4⟩ := σ
  simp only at hpc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hm4; subst hpc
  have hm4' : s4.dmem =⋆ nautyR.At (setF (setF B .noncheaplevel 1) .eqlevCanon (-1)) ⋆
      (Owned 8 (sp - 144) ⋆ ((frR (sp - 136)).At fv ⋆ ((statsR sb).At (setF T .errstatus 0) ⋆ Q))) :=
    nb_sep_ac (by ac_rfl) hm4
  refine eventually_trans _ _ _ _ (fc590 s4 _ _ ws _ hm4' a5 a6)
    fun σ ⟨hpc, b1, b2, b3, b4, b5, b6, b7, b8, b9, hm5⟩ => ?_
  obtain ⟨s5, pc5⟩ := σ
  simp only at hpc b1 b2 b3 b4 b5 b6 b7 b8 b9 hm5; subst hpc
  refine eventually_weaken _ _ _ _ ?_ (fc598 s5 _ sp (sep_swap hm5)
    (by rw [b1, a1, k123.rsp]; exact hsp))
  rintro ⟨s6, pc6⟩ ⟨hpc, c1, c2, c3, c4, c5, c6, c7, c8, c9, hm6⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := a3
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := b3
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c3
  refine ⟨hpc, c1, by rw [c2, b2, a2, k123.df], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [c4, b4, a4, k123.rom],
    ?_, ?_, by rw [c7, b7]; exact a7, by rw [c8, b8]; exact a10, by rw [c9, b9]; exact a9, hm6⟩
  · rw [f1, e1, d1, k123.rbx]
  · rw [f2, e2, d2, k123.rbp]
  · rw [f3, e3, d3, k123.r12]
  · rw [f4, e4, d4, j3, j2, j1]
  · rw [f5, e5, d5, k123.r14]
  · rw [f6, e6, d6, k123.r15]
  · rw [c6, b6, a8, k123.rbp]
  · rw [c5, b5, d1, k123.rbx]

end

end Track4.Sp.Fn.NautyBody
