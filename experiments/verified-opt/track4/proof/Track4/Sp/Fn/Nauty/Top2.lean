import Track4.Sp.Fn.Nauty.Top1
import Track4.Sp.Fn.Nauty.Opt1
import Track4.Sp.Fn.Nauty.Opt2
import Track4.Sp.Fn.Nauty.Opt3

/-!
# `nauty()`: indices 321 to 403

`top_b` chains `e1` (`firsttc`, the empty `tcnode` list, `alloc_m`), `e2a` and `e2b` (the option
copies) from `top_a`'s post at index 321.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000

/-- nauty.c's statics at index 403. -/
abbrev b403 (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (sb po : BitVec 64) (outv : Int) :
    NautyF → Int :=
  e2bB (e2aB (setF (setF (setF (dynB (chkB M n) M n p0 p1 p2 p3 p4 p5 p6 p7) .firsttc p8)
    .tc0next 0) .allocM M) sb po) outv

/-- The memory at index 403: the statics, the frame, the options, `stdout`, and the rest
(`top_a`'s blocks and frame). -/
abbrev mem403 (sp : BitVec 64) (D : Nat) (outf : Int) (fr : OptF → Int) (fv : FrF → Int)
    (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (b : NautyF → Int) (X : Mem 64 → Prop) :
    Mem 64 → Prop :=
  nautyR.At b ⋆ ((frR (sp - 136)).At (dynF fv M n) ⋆ (optR.At (optVals outf fr) ⋆
    (Owned 8 stdoutA ⋆ (Owned 8 (sp - 144) ⋆ (Kraken.Stack.Reserve 24 (sp - 144) ⋆ (Heap ⋆
      dynW M n p0 p1 p2 p3 p4 p5 p6 p7 p8 (DispAt ⋆
        (Owned (D - 144 - 24) (sp - BitVec.ofNat 64 D) ⋆ X))))))))

theorem nb_toInt_ptr (x : BitVec 64) (h : x.toNat < 2 ^ 63) : x.toInt = ptr x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]

theorem nb_ofInt_ptr (x : BitVec 64) : BitVec.ofInt 64 (ptr x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]

section
attribute [local instance] chunk025_layout

set_option maxHeartbeats 1000000 in
/-- **Indices 321 to 403.** -/
theorem top_b (t d : MachineData) (ra : Int64) (D : Nat) (sb ws pc po : BitVec 64)
    (M n : Nat) (outf : Int) (X : Mem 64 → Prop) (fv0 fv : FrF → Int) (fr : OptF → Int)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat)
    (hA : At321 t ra sb ws pc M n fv0 fv d) (hok : DynOk M n p0 p1 p2 p3 p4 p5 p6 p7 p8)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 p8)
    (hm : d.dmem =⋆ DynMem t.regs.rsp.toBitVec (dynB (chkB M n) M n p0 p1 p2 p3 p4 p5 p6 p7)
        (dynF fv M n) (dynW M n p0 p1 p2 p3 p4 p5 p6 p7 p8
          (topW t.regs.rsp.toBitVec D outf fr (Owned 8 stdoutA ⋆ X))))
    (hr9 : t.regs.r9.toBitVec = optA) (hr8 : t.regs.r8.toBitVec = po) (hpo : po.toNat < 2 ^ 63)
    (hpc : pc ≠ 0) (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 403 ∧
      At321 t ra sb ws pc M n fv0 fv st.data ∧ st.data.rom = d.rom ∧ ∃ outv,
      (st.data.dmem =⋆ mem403 t.regs.rsp.toBitVec D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8
        (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv) X)) ⟨d, A 321⟩ := by
  generalize hsp : t.regs.rsp.toBitVec = sp at hm ⊢
  have hs : d.regs.rsp.toBitVec = sp - 136 := by rw [hA.rsp, hsp]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp80, hp8⟩ := hok
  refine eventually_trans _ _ _ _ (e1 d _ _ _ sp M p8 hm hs hrax hp80 (by omega)
    (by simp [dynF, setF]) (by simp [dynB, chkB, dispB, setF]) (by simp [dynB, chkB, dispB, setF])
    hM0 hM) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hsv1, hrom1, hm1⟩
  simp only at hpc1; subst hpc1
  have e : (nautyR.At (setF (setF (setF (dynB (chkB M n) M n p0 p1 p2 p3 p4 p5 p6 p7) .firsttc p8)
      .tc0next 0) .allocM M) ⋆ ((frR (sp - 136)).At (dynF fv M n) ⋆
      (Owned 8 (sp - 144) ⋆ (Kraken.Stack.Reserve 24 (sp - 144) ⋆ (Heap ⋆
      dynW M n p0 p1 p2 p3 p4 p5 p6 p7 p8 (topW sp D outf fr (Owned 8 stdoutA ⋆ X))))))) =
      mem403 sp D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8
        (setF (setF (setF (dynB (chkB M n) M n p0 p1 p2 p3 p4 p5 p6 p7) .firsttc p8)
          .tc0next 0) .allocM M) X := by
    unfold mem403 topW dynW; ac_rfl
  rw [e] at hm1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hsv1
  have hl28 : dynF fv M n .l28 = ptr po := by
    simp only [dynF, setF_ne _ _ (show FrF.l28 ≠ FrF.l08 by decide),
      setF_ne _ _ (show FrF.l28 ≠ FrF.l3c by decide), setF_ne _ _ (show FrF.l28 ≠ FrF.l38 by decide)]
    rw [hA.sl.l28, hr8, nb_toInt_ptr po hpo]
  refine eventually_trans _ _ _ _ (e2a s1 _ _ outf fr _ sp sb po hm1 (by rw [hsp1]; exact hs)
    (by rw [c5, hA.r14, hr9]) (by rw [c3, hA.r12, hA.aSb, nb_ofInt_ptr]) hl28) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hsv2, hrom2, hrax2, hm2⟩
  simp only at hpc2; subst hpc2
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv2
  refine eventually_weaken _ _ _ _ ?_ (e2b s2 _ _ outf fr _ sp pc hm2 (by rw [g5, c5, hA.r14, hr9])
    hrax2 (by rw [g6, c6, hA.r15, hA.aPc, nb_ofInt_ptr]) hpc)
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, ⟨k1, k2, k3, k4, k5, k6⟩, hrom3, outv, hm3⟩
  refine ⟨hpc3, ⟨hA.ret, hA.aSb, hA.aWs, hA.aWsz, hA.aM, hA.aN, hA.aPc, hA.sl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, by rw [hrom3, hrom2, hrom1], outv, hm3⟩
  · simp only at hsp3 ⊢; rw [hsp3, hsp2, hsp1, hA.rsp]
  · simp only at hdf3 ⊢; rw [hdf3, hdf2, hdf1, hA.df]
  · simp only at k2 ⊢; rw [k2, g2, c2, hA.rbp]
  · simp only at k1 ⊢; rw [k1, g1, c1, hA.rbx]
  · simp only at k4 ⊢; rw [k4, g4, c4, hA.r13]
  · simp only at k5 ⊢; rw [k5, g5, c5, hA.r14]
  · simp only at k3 ⊢; rw [k3, g3, c3, hA.r12]
  · simp only at k6 ⊢; rw [k6, g6, c6, hA.r15]

end

end Track4.Sp.Fn.NautyBody
