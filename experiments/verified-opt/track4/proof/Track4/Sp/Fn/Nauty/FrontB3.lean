import Track4.Sp.Fn.Nauty.FrontB2

/-!
# `nauty()`: indices 548 to 569 in the process

`fb_seg` chains `fb548`, `fb550`, `fb551`, `fb557`, `fb563` (548 to `memset`'s entry);
`pfb` runs `EMPTYSET(fixedpts, m)` through `sparse_memset_spec`.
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

set_option maxHeartbeats 1000000 in
/-- **Indices 548 to `memset`'s entry.** -/
theorem fb_seg (s : MachineData) (B : NautyF → Int) (fv : FrF → Int) (T : StatsF → Int)
    (vs : Nat → Int) (Q : Mem 64 → Prop) (sp sb : BitVec 64) (M n p : Nat)
    (hm : s.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      ((statsR sb).At T ⋆ (CellsAt 8 (BitVec.ofNat 64 p) vs M ⋆ Q)))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hst : B .stats = sb.toInt) (hbm : B .m = M)
    (hbf : B .fixedpts = p) (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrom : s.rom = sparseImage.romMem) (hab : Absent nautyOneA 8 s.dmem)
    (hp : p + 8 * M ≤ 2 ^ 47) (hM0 : 0 < M) (hM : M ≤ 1024) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseMemset ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13.toBitVec = sb ∧
      st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
      st.data.regs.rdi.toBitVec = BitVec.ofNat 64 p ∧
      st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧ st.data.regs.rdx.toBitVec.toNat = 8 * M ∧
      ∃ v, (st.data.dmem =⋆ RetCell (A 569) (sp - 144) ⋆
        ((frR (sp - 136)).At (setF fv .l08 (lo4 (fv .l08) M)) ⋆
          ((statsR sb).At (fbT (setF T .grpsize1 v) n) ⋆
            (nautyR.At B ⋆ (CellsAt 8 (BitVec.ofNat 64 p) vs M ⋆ Q)))))) ⟨s, A 548⟩ := by
  refine eventually_trans _ _ _ _ (fb548 s B _ sb hm hst) fun σ ⟨hpc, k1, kd, k13⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc k1 kd k13; subst hpc
  refine eventually_trans _ _ _ _ (fb550 s1 (by rw [k1.rom]; exact hrom) (by rw [kd]; exact hab))
    fun σ ⟨hpc, k2, kd2, k13'⟩ => ?_
  obtain ⟨s2, pc2⟩ := σ
  simp only at hpc k2 kd2 k13'; subst hpc
  have hm2 : s2.dmem =⋆ nautyR.At B ⋆ ((statsR sb).At T ⋆ ((frR (sp - 136)).At fv ⋆
      (Owned 8 (sp - 144) ⋆ (CellsAt 8 (BitVec.ofNat 64 p) vs M ⋆ Q)))) := by
    rw [kd2, kd]; exact nb_sep_ac (by ac_rfl) hm
  refine eventually_trans _ _ _ _ (fb551 s2 B T _ sb M p hm2 (by rw [k13', k13]) hbm hbf hM
    (by omega)) fun σ ⟨hpc, k3, k13'', hax, hcx, hdx, hz, v, hm3⟩ => ?_
  obtain ⟨s3, pc3⟩ := σ
  simp only at hpc k3 k13'' hax hcx hdx hz hm3; subst hpc
  have k123 := (k1.trans k2).trans k3
  refine eventually_trans _ _ _ _ (fb557 s3 (setF T .grpsize1 v) _ sb M n p (sep_swap hm3)
    (by rw [k13'', k13', k13]) hax hdx (by rw [k123.r8]; exact hr8) hz hn hM (by omega))
    fun σ ⟨hpc, k4, j13, jax, jcx, jdx, jdi, hm4⟩ => ?_
  obtain ⟨s4, pc4⟩ := σ
  simp only at hpc k4 j13 jax jcx jdx jdi hm4; subst hpc
  have hm5 : s4.dmem =⋆ (frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      ((statsR sb).At (fbT (setF T .grpsize1 v) n) ⋆
        (nautyR.At B ⋆ (CellsAt 8 (BitVec.ofNat 64 p) vs M ⋆ Q)))) := nb_sep_ac (by ac_rfl) hm4
  have k1234 := k123.trans k4
  refine eventually_weaken _ _ _ _ (fun σ ⟨hpc, a1, a2, a3, a4, a5, a6, a7, a8, _, _, a11, a12,
    a13, hm6⟩ => ⟨hpc, a1, by rw [a2, k1234.df], by rw [a3, k1234.rbx], by rw [a4, k1234.rbp],
      by rw [a5, k1234.r12], by rw [a6, j13, k13'', k13', k13], by rw [a7, k1234.r14],
      by rw [a8, k1234.r15], a11, a12, a13, v, hm6⟩)
    (fb563 s4 fv _ sp M p hm5 (by rw [k1234.rsp]; exact hsp) (by rw [jax]; exact hax) jdi
      (by rw [jdx]; exact hdx) (by rw [jcx]; exact hcx) hp hM0 hM)

end

set_option maxHeartbeats 1000000 in
/-- **Indices 548 to 569 in the process**: the `statsblk` stores and `EMPTYSET(fixedpts, m)`
through `sparse_memset_spec`. -/
theorem pfb (os : OS) (s : MachineData) (B : NautyF → Int) (fv : FrF → Int) (T : StatsF → Int)
    (vs : Nat → Int) (Q : Mem 64 → Prop) (sp sb : BitVec 64) (M n p : Nat)
    (hm : s.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆
      ((statsR sb).At T ⋆ (CellsAt 8 (BitVec.ofNat 64 p) vs M ⋆ Q)))))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hal : (sp - 144).toNat % 16 = 8) (hdf : s.df = false)
    (hst : B .stats = sb.toInt) (hbm : B .m = M)
    (hbf : B .fixedpts = p) (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hnt : NT s) (hp : p + 8 * M ≤ 2 ^ 47) (hM0 : 0 < M) (hM : M ≤ 1024) (hn : n < 2 ^ 31) :
    Eventually (Proc.step sparseImage) (Pt (A 569) (fun os' d => os' = os ∧
      d.regs.rsp.toBitVec = sp - 136 ∧ d.df = false ∧
      d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15 ∧ d.regs.r13.toBitVec = sb ∧
      ∃ v, (d.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At (setF fv .l08 (lo4 (fv .l08) M)) ⋆
        (Owned 8 (sp - 144) ⋆ ((statsR sb).At (fbT (setF T .grpsize1 v) n) ⋆
          (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) M ⋆ Q)))))))
      ⟨⟨s, A 548⟩, os, none⟩ := by
  have hkm : 8 * M ≤ 2 ^ 64 := by omega
  let R : Mem 64 → Prop := fun m => ∃ v, ((frR (sp - 136)).At (setF fv .l08 (lo4 (fv .l08) M)) ⋆
    ((statsR sb).At (fbT (setF T .grpsize1 v) n) ⋆ (nautyR.At B ⋆ Q))) m
  have h2 := pt_call (pt_run (os := os) (fb_seg s B fv T vs Q sp sb M n p hm hsp hst hbm hbf hr8
      hnt.2.2.1 hnt.2.2.2 hp hM0 hM hn))
    (sparse_memset_spec (BitVec.ofNat 64 p) 0 (8 * M) R (A 569))
    (fun σ ⟨hx, _, hpc, hsp', hdf', _, _, _, _, _, _, hdi, hsi, hdx, v, hm'⟩ => ⟨hx, hpc,
      ⟨⟨by show σ.m.data.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp']; exact hal,
        by rw [hdf']; exact hdf, by
          rw [hsp']
          refine retcell_res0 (sep_mono (fun _ h => h) (fun _ h => ?_)
            (nb_sep_ac (Q := RetCell (A 569) (sp - 144) ⋆ (CellsAt 8 (BitVec.ofNat 64 p) vs M ⋆
              ((frR (sp - 136)).At (setF fv .l08 (lo4 (fv .l08) M)) ⋆
                ((statsR sb).At (fbT (setF T .grpsize1 v) n) ⋆ (nautyR.At B ⋆ Q)))))
              (by ac_rfl) hm'))
          exact sep_mono (fun _ h => h) (fun _ h => ⟨v, h⟩) (CellsAt.owned_sep hkm h)⟩,
        hdi, hsi, by rw [hdx]⟩⟩)
  refine eventually_weaken _ _ _ _ (fun σ4 ⟨hx4, hpc4, σ3, ⟨_, ho3, _, hsp3, hdf3, k1, k2, k3, k13, k4,
    k5, _⟩, ho4, ⟨hsp4, hdf4, ⟨c1, c2, c3, c4, c5, c6⟩, hm4⟩, _⟩ => ⟨hx4, hpc4, ho4.trans ho3,
      by rw [hsp4, hsp3]; bv_omega, hdf4, by rw [c1, k1], by rw [c2, k2], by rw [c3, k3],
      by rw [c5, k4], by rw [c6, k5], by rw [c4, k13], ?_⟩) h2
  rw [hsp3] at hm4
  have hm5 := res0_owned hm4
  rw [← Zeros, CellsAt.zeros 8 M _ hkm] at hm5
  have hm6 : σ4.m.data.dmem =⋆ R ⋆ (Owned 8 (sp - 144) ⋆
      CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) M) := nb_sep_ac (by ac_rfl) hm5
  obtain ⟨v, hm7⟩ := sep_ex.1 hm6
  exact ⟨v, nb_sep_ac (by ac_rfl) hm7⟩

end Track4.Sp.Fn.NautyBody
