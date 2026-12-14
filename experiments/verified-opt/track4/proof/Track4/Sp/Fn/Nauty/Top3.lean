import Track4.Sp.Fn.Nauty.Top2
import Track4.Sp.Fn.Nauty.Ptn

/-!
# `nauty()`: indices 321 to 768

`top_c` chains `top_b` (321 → 403), `f403` (403 → 744) and `ptn_seg` (744 → 768): afterwards
`ptn = initPtn n NAUTY_INFINITY ends` and `r12d = numcells = |ends|`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse
open NautyVerified.Spec.SearchInf (nautyInfinity)

set_option maxRecDepth 100000

/-- The machine facts at index 768: the entry frame's slots, the callee-saved registers
(`r12` now holds `numcells`), `rcx = 0` (`defaultptn`), `r8 = n`. -/
structure At768 (t : MachineData) (ra : Int64) (sb ws pc : BitVec 64) (M n : Nat)
    (fv0 fv : FrF → Int) (nc : Nat) (d : MachineData) : Prop where
  ret : fv0 .ret = ra.toBitVec.toInt
  aSb : fv0 .aSb = ptr sb
  aWs : fv0 .aWs = ptr ws
  aWsz : (BitVec.ofInt 64 (fv0 .aWsz)).setWidth 32 = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int)
  aM : (BitVec.ofInt 64 (fv0 .aM)).setWidth 32 = BitVec.ofInt 32 (M : Int)
  aN : (BitVec.ofInt 64 (fv0 .aN)).setWidth 32 = BitVec.ofInt 32 (n : Int)
  aPc : fv0 .aPc = ptr pc
  sl : Sl t fv0 fv
  rsp : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136
  df : d.df = false
  rbp : d.regs.rbp = t.regs.rsi
  rbx : d.regs.rbx.toBitVec = t.regs.rdx.toBitVec
  r13 : d.regs.r13.toBitVec = t.regs.rcx.toBitVec
  r14 : d.regs.r14.toBitVec = t.regs.r9.toBitVec
  r15 : d.regs.r15.toBitVec = BitVec.ofInt 64 (fv0 .aPc)
  rcx : d.regs.rcx.toBitVec = 0#64
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 n
  r12 : d.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 nc

theorem mem403_pull (sp : BitVec 64) (D : Nat) (outf : Int) (fr : OptF → Int) (fv : FrF → Int)
    (M n p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) (b : NautyF → Int) (C Y : Mem 64 → Prop) :
    mem403 sp D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8 b (C ⋆ Y) =
      C ⋆ mem403 sp D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8 b Y := by
  unfold mem403 dynW; ac_rfl

section
attribute [local instance] chunk025_layout

set_option maxHeartbeats 1000000 in
/-- **Indices 321 to 768.** -/
theorem top_c (t d : MachineData) (ra : Int64) (D : Nat) (sb ws pc po pp : BitVec 64)
    (M n : Nat) (outf : Int) (ends : List Nat) (Y : Mem 64 → Prop) (fv0 fv : FrF → Int)
    (fr : OptF → Int) (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat)
    (hA : At321 t ra sb ws pc M n fv0 fv d) (hok : DynOk M n p0 p1 p2 p3 p4 p5 p6 p7 p8)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 p8)
    (hm : d.dmem =⋆ DynMem t.regs.rsp.toBitVec (dynB (chkB M n) M n p0 p1 p2 p3 p4 p5 p6 p7)
        (dynF fv M n) (dynW M n p0 p1 p2 p3 p4 p5 p6 p7 p8
          (topW t.regs.rsp.toBitVec D outf fr (Owned 8 stdoutA ⋆
            (CellsAt 4 pp (arrInt (harnessPtn n ends)) n ⋆ Y)))))
    (hr9 : t.regs.r9.toBitVec = optA) (hr8 : t.regs.r8.toBitVec = po) (hpo : po.toNat < 2 ^ 63)
    (hrdx : t.regs.rdx.toBitVec = pp) (hpp : pp.toNat + 4 * n ≤ 2 ^ 47)
    (hpc : pc ≠ 0) (hM0 : 0 < M) (hM : M ≤ 1024) (hn0 : 0 < n) (hn : n ≤ 64 * M)
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 768 ∧
      At768 t ra sb ws pc M n fv0 fv ends.length st.data ∧ st.data.rom = d.rom ∧ ∃ outv,
      (st.data.dmem =⋆ mem403 t.regs.rsp.toBitVec D outf fr fv M n p0 p1 p2 p3 p4 p5 p6 p7 p8
        (b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv)
        (CellsAt 4 pp (arrInt (Hex.GraphIso.Nauty.initPtn n nautyInfinity ends)) n ⋆ Y)))
      ⟨d, A 321⟩ := by
  refine eventually_trans _ _ _ _ (top_b t d ra D sb ws pc po M n outf _ fv0 fv fr
    p0 p1 p2 p3 p4 p5 p6 p7 p8 hA hok hrax hm hr9 hr8 hpo hpc hM0 hM) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hA1, hrom1, outv, hm1⟩
  simp only at hpc1; subst hpc1
  have hn31 : n < 2 ^ 31 := by omega
  have hbn : b403 M n p0 p1 p2 p3 p4 p5 p6 p7 p8 sb po outv .n = n := by
    simp [setF, e2bB, e2aB, dynB, chkB]
  refine eventually_trans _ _ _ _ (f403 s1 _ _ outf fr _ _ pp n hm1 hbn hn0 hn31
    (by rw [hA1.r14, hr9]) (by rw [hA1.rbx, hrdx])) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, ⟨k1, k2, k3, k4, k5, k6⟩, hrom2, hm2, hrax2, hr82, hrcx2, hrsi2⟩
  simp only at hpc2; subst hpc2
  simp only at hm1 hm2; rw [mem403_pull, ← hm2] at hm1
  refine eventually_weaken _ _ _ _ ?_ (ptn_seg s2 ends pp n _ hn0 hn31 hpp hsort hlt hlast hm1
    hrax2 hr82 (by simp only at k1; rw [k1, hA1.rbx, hrdx]) hrsi2)
  rintro ⟨s3, pc3⟩ ⟨hpc3, hk, hr12, hm3⟩
  simp only at k1 k2 k4 k5 k6
  refine ⟨hpc3, ⟨hA1.ret, hA1.aSb, hA1.aWs, hA1.aWsz, hA1.aM, hA1.aN, hA1.aPc, hA1.sl, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, hr12⟩, by rw [hk.rom, hrom2, hrom1], outv, by rw [mem403_pull]; exact hm3⟩
  · simp only; rw [hk.rsp, hsp2, hA1.rsp]
  · simp only; rw [hk.df, hdf2, hA1.df]
  · simp only; rw [hk.rbp, k2, hA1.rbp]
  · simp only; rw [hk.rbx, k1, hA1.rbx]
  · simp only; rw [hk.r13, k4, hA1.r13]
  · simp only; rw [hk.r14, k5, hA1.r14]
  · simp only; rw [hk.r15, k6, hA1.r15]
  · simp only; rw [hk.rcx, hrcx2]
  · simp only; rw [hk.r8, hr82]

end

end Track4.Sp.Fn.NautyBody
