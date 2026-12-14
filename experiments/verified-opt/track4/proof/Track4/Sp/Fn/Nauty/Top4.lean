import Track4.Sp.Fn.Nauty.Act

/-!
# `nauty()`: indices 321 to 937 in the process

`top_d` chains `top_c` (321 → 768) and `pm768` (768 → 937, `EMPTYSET(active, m)`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse
open NautyVerified.Spec.SearchInf (nautyInfinity)

set_option maxRecDepth 100000

/-- `mem403` without the statics, the frame, the return-address cell and `active`. -/
abbrev rest403 (sp : BitVec 64) (D : Nat) (outf : Int) (fr : OptF → Int)
    (M n p0 p1 p3 p4 p5 p6 p7 p8 : Nat) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  optR.At (optVals outf fr) ⋆ (Owned 8 stdoutA ⋆ (Kraken.Stack.Reserve 24 (sp - 144) ⋆ (Heap ⋆
    (CellsAt 4 (BitVec.ofNat 64 p8) (fun _ => 0) (n + 2) ⋆
    (CellsAt 2 (BitVec.ofNat 64 p7) (fun _ => 0) (n + 2) ⋆
    (CellsAt 2 (BitVec.ofNat 64 p6) (fun _ => 0) (n + 2) ⋆
    (CellsAt 4 (BitVec.ofNat 64 p5) (fun _ => 0) n ⋆
    (CellsAt 4 (BitVec.ofNat 64 p4) (fun _ => 0) n ⋆
    (CellsAt 4 (BitVec.ofNat 64 p3) (fun _ => 0) n ⋆
    (CellsAt 8 (BitVec.ofNat 64 p1) (fun _ => 0) M ⋆
    (CellsAt 8 (BitVec.ofNat 64 p0) (fun _ => 0) (2 * M) ⋆
    (DispAt ⋆ (Owned (D - 144 - 24) (sp - BitVec.ofNat 64 D) ⋆ X)))))))))))))

theorem mem403_act (sp : BitVec 64) (D : Nat) (outf : Int) (fr : OptF → Int) (fv : FrF → Int)
    (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (b : NautyF → Int) (X : Mem 64 → Prop) :
    mem403 sp D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8 b X =
      nautyR.At b ⋆ ((frR (sp - 136)).At (dynF fv M n) ⋆ (Owned 8 (sp - 144) ⋆
        (CellsAt 8 (BitVec.ofNat 64 p2) (fun _ => 0) M ⋆
          rest403 sp D outf fr M n p0 p1 p3 p4 p5 p6 p7 p8 X))) := by
  unfold mem403 dynW rest403; ac_rfl

set_option maxHeartbeats 1000000 in
/-- **Indices 321 to 937 in the process.** -/
theorem top_d (os : OS) (t d : MachineData) (ra : Int64) (D : Nat) (sb ws pc po pp : BitVec 64)
    (M n : Nat) (outf : Int) (ends : List Nat) (Y : Mem 64 → Prop) (fv0 fv : FrF → Int)
    (fr : OptF → Int) (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat)
    (hA : At321 t ra sb ws pc M n fv0 fv d) (hok : DynOk M n p0 p1 p2 p3 p4 p5 p6 p7 p8)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 p8)
    (hm : d.dmem =⋆ DynMem t.regs.rsp.toBitVec (dynB (chkB M n) M n p0 p1 p2 p3 p4 p5 p6 p7)
        (dynF fv M n) (dynW M n p0 p1 p2 p3 p4 p5 p6 p7 p8
          (topW t.regs.rsp.toBitVec D outf fr (Owned 8 stdoutA ⋆
            (CellsAt 4 pp (arrInt (harnessPtn n ends)) n ⋆ Y)))))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hr9 : t.regs.r9.toBitVec = optA) (hr8 : t.regs.r8.toBitVec = po) (hpo : po.toNat < 2 ^ 63)
    (hrdx : t.regs.rdx.toBitVec = pp) (hrcx : t.regs.rcx.toBitVec = 0)
    (hpp : pp.toNat + 4 * n ≤ 2 ^ 47)
    (hpc : pc ≠ 0) (hM0 : 0 < M) (hM : M ≤ 1024) (hn0 : 0 < n) (hn : n ≤ 64 * M)
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends) :
    Eventually (Proc.step sparseImage) (Pt (A 937) (fun os' e => os' = os ∧ ∃ outv,
      e.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136 ∧ e.df = false ∧
      e.regs.rbx.toBitVec = pp ∧ e.regs.rbp = t.regs.rsi ∧
      e.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 ends.length ∧
      e.regs.r14.toBitVec = optA ∧ e.regs.r15.toBitVec = BitVec.ofInt 64 (fv0 .aPc) ∧
      e.regs.r13.toBitVec = BitVec.ofNat 64 p2 ∧
      (e.dmem =⋆ nautyR.At (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv) ⋆
        ((frR (t.regs.rsp.toBitVec - 136)).At (fvM (dynF fv M n) M n) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 144) ⋆
        (CellsAt 8 (BitVec.ofNat 64 p2) (fun _ => 0) M ⋆
          rest403 t.regs.rsp.toBitVec D outf fr M n p0 p1 p3 p4 p5 p6 p7 p8
            (CellsAt 4 pp (arrInt (Hex.GraphIso.Nauty.initPtn n nautyInfinity ends)) n ⋆ Y)))))))
      ⟨⟨d, A 321⟩, os, none⟩ := by
  have h1 := pt_run (os := os) (top_c t d ra D sb ws pc po pp M n outf ends Y fv0 fv fr
    p0 p1 p2 p3 p4 p5 p6 p7 p8 hA hok hrax hm hr9 hr8 hpo hrdx hpp hpc hM0 hM hn0 hn hsort hlt hlast)
  refine eventually_trans _ _ _ _ h1 fun σ ⟨hx, ho, hpc1, hA1, _, outv, hm1⟩ => ?_
  obtain ⟨⟨s, pc1⟩, os1, ex1⟩ := σ
  simp only at hx ho hpc1; subst hx ho hpc1
  rw [mem403_act] at hm1
  obtain ⟨_, _, _, _, hp2, hp2', _⟩ := hok
  refine pt_weaken (pm768 os1 s _ _ _ _ t.regs.rsp.toBitVec M n p2 hm1 hA1.rsp
    (by have := hal; bv_omega) hA1.df
    (by simp [setF, e2bB, e2aB, dynB]) (by simp [setF, e2bB, e2aB, dynB])
    (by rw [hA1.r13, hrcx]; rfl) hA1.r8 hA1.rcx hp2 hp2' hM0 hM (by omega))
    fun os2 e ⟨ho2, hsp2, hdf2, k1, k2, k3, k4, k5, k13, hm2⟩ => ⟨ho2, outv, hsp2,
      hdf2, ?_, by rw [k2, hA1.rbp], by rw [k3]; exact hA1.r12, by rw [k4, hA1.r14, hr9],
      by rw [k5, hA1.r15], k13, hm2⟩
  rw [k1, hA1.rbx, hrdx]

end Track4.Sp.Fn.NautyBody
