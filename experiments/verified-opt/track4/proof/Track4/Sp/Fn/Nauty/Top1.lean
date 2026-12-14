import Track4.Sp.Fn.Nauty.Seg3
import Track4.Sp.Fn.Nauty.Dyn3

/-!
# `nauty()`: from the entry to index 321

`top_a` chains `seg1` (indices 0 to 172), `p172` (the two checks, to 187) and `pdyn` (the nine
`DYNALLOC1`s, to 321) from the entry memory: the return address and the reservation, the stack
arguments, the options block, the dispatch vector, nauty.c's zero statics and the allocator's
`Heap`, with a frame `X`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000

/-- The registers and the frame at index 321, relative to the entry state `t` and the entry
frame `fv0`. -/
structure At321 (t : MachineData) (ra : Int64) (sb ws pc : BitVec 64) (M n : Nat)
    (fv0 fv : FrF → Int) (d : MachineData) : Prop where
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
  r12 : d.regs.r12.toBitVec = BitVec.ofInt 64 (fv0 .aSb)
  r15 : d.regs.r15.toBitVec = BitVec.ofInt 64 (fv0 .aPc)

/-- nauty.c's statics after the checks (`m`, `n` stored, the dispatch table copied). -/
abbrev chkB (M n : Nat) : NautyF → Int := setF (setF (dispB M (fun _ => 0)) .m M) .n n

/-- The memory `top_a` leaves besides the `DYNALLOC` blocks: the options, the dispatch vector,
the stack below the callee's reservation and the frame `X`. -/
abbrev topW (sp : BitVec 64) (D : Nat) (outf : Int) (fr : OptF → Int) (X : Mem 64 → Prop) :
    Mem 64 → Prop :=
  optR.At (optVals outf fr) ⋆ (DispAt ⋆ (Owned (D - 144 - 24) (sp - BitVec.ofNat 64 D) ⋆ X))

section
attribute [local instance] chunk025_layout

theorem nb_al144 {sp : BitVec 64} (h : sp.toNat % 16 = 8) : (sp - 144).toNat % 16 = 8 := by
  bv_omega

set_option maxHeartbeats 1000000 in
/-- **Indices 0 to 321 in the process.** -/
theorem top_a (os : OS) (t : MachineData) (ra : Int64) (D : Nat) (sb ws pc : BitVec 64)
    (M n : Nat) (outf : Int) (X : Mem 64 → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Kraken.Stack.Reserve D t.regs.rsp.toBitVec ⋆
      (NautyArgs t.regs.rsp.toBitVec sb ws pc M n ⋆ (OptsAt outf ⋆ (DispAt ⋆
        (nautyR.At (fun _ => 0) ⋆ (Heap ⋆ X)))))))
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hr9 : t.regs.r9.toBitVec = optA) (hD : 168 ≤ D) (hD' : D < 2 ^ 32)
    (hM : M ≤ 1024) (hn0 : 0 < n) (hn : n ≤ 64 * M) :
    Eventually (Proc.step sparseImage) (Pt (A 321) (fun os' d => os' = os ∧
      ∃ (fv0 fv : FrF → Int) (fr : OptF → Int) (p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat),
      At321 t ra sb ws pc M n fv0 fv d ∧ DynOk M n p0 p1 p2 p3 p4 p5 p6 p7 p8 ∧
      d.regs.rax.toBitVec = BitVec.ofNat 64 p8 ∧
      (d.dmem =⋆ DynMem t.regs.rsp.toBitVec (dynB (chkB M n) M n p0 p1 p2 p3 p4 p5 p6 p7)
        (dynF fv M n) (dynW M n p0 p1 p2 p3 p4 p5 p6 p7 p8
          (topW t.regs.rsp.toBitVec D outf fr X)))))
      ⟨⟨t, A 0⟩, os, none⟩ := by
  generalize hsp : t.regs.rsp.toBitVec = sp at hm hal ⊢
  obtain ⟨fv0, hm1, hret, hsb, hws, hwsz, haM, haN, hpc⟩ := entry_frame (by omega) hD' hm
  have e1 : ((frR (sp - 136)).At fv0 ⋆ (Owned (D - 136) (sp - BitVec.ofNat 64 D) ⋆ (OptsAt outf ⋆
      (DispAt ⋆ (nautyR.At (fun _ => 0) ⋆ (Heap ⋆ X)))))) =
      (OptsAt outf ⋆ ((frR (sp - 136)).At fv0 ⋆ (Owned (D - 136) (sp - BitVec.ofNat 64 D) ⋆
      (DispAt ⋆ (nautyR.At (fun _ => 0) ⋆ (Heap ⋆ X)))))) := by ac_rfl
  rw [e1] at hm1
  obtain ⟨fr, hm2⟩ := Track4.Sp.IO.sep_ex.1 hm1
  have e2 : (optR.At (optVals outf fr) ⋆ ((frR (sp - 136)).At fv0 ⋆
      (Owned (D - 136) (sp - BitVec.ofNat 64 D) ⋆ (DispAt ⋆ (nautyR.At (fun _ => 0) ⋆ (Heap ⋆ X)))))) =
      ((frR (sp - 136)).At fv0 ⋆ (optR.At (optVals outf fr) ⋆ (nautyR.At (fun _ => 0) ⋆ (DispAt ⋆
        (Owned (D - 136) (sp - BitVec.ofNat 64 D) ⋆ (Heap ⋆ X)))))) := by ac_rfl
  rw [e2] at hm2
  rw [← hsp] at hm2
  have h1 := pt_run (os := os) (seg1 t fv0 outf fr _ M n hm2 hr9 haM haN hM hn0 hn)
  refine eventually_trans _ _ _ _ h1 fun σ ⟨hx, ho, hpc1, fv, hA⟩ => ?_
  obtain ⟨⟨s, pc1⟩, os1, ex1⟩ := σ
  simp only at hx ho hpc1; subst hx ho hpc1
  have hm3 := hA.mem
  rw [hsp, stk_call sp D 24 (by omega) (by omega)] at hm3
  have e3 : (nautyR.At (dispB M (fun _ => 0)) ⋆ ((frR (sp - 136)).At fv ⋆
      (optR.At (optVals outf fr) ⋆ (DispAt ⋆ ((Owned 8 (sp - 144) ⋆ (Kraken.Stack.Reserve 24 (sp - 144) ⋆
        Owned (D - 144 - 24) (sp - BitVec.ofNat 64 D))) ⋆ (Heap ⋆ X)))))) =
      (nautyR.At (dispB M (fun _ => 0)) ⋆ (Owned 8 (sp - 144) ⋆ ((frR (sp - 136)).At fv ⋆
        (Kraken.Stack.Reserve 24 (sp - 144) ⋆ (Heap ⋆ topW sp D outf fr X))))) := by
    unfold topW; ac_rfl
  rw [e3] at hm3
  have hal' := nb_al144 hal
  have hs1 : s.regs.rsp.toBitVec = sp - 136 := by rw [hA.rsp, hsp]
  have hdf1 : s.df = false := by rw [hA.df, hdf]
  refine pt_trans (p172 os1 s _ _ sp M n hm3 hs1 hal' hdf1 hA.rsi hA.r8 (by omega) (by omega)
    (by simp [dispB])) fun os2 d2 ⟨ho2, hs2, hdf2, hsv2, hm4⟩ => ?_
  have e4 : (nautyR.At (chkB M n) ⋆ (Owned 8 (sp - 144) ⋆ ((frR (sp - 136)).At fv ⋆
        (Kraken.Stack.Reserve 24 (sp - 144) ⋆ (Heap ⋆ topW sp D outf fr X))))) =
      DynMem sp (chkB M n) fv (topW sp D outf fr X) := by
    unfold DynMem; ac_rfl
  rw [e4] at hm4
  refine pt_weaken (pdyn os2 d2 _ fv _ sp M n hm4 hs2 hal' hdf2 (by simp [setF]) (by simp [setF])
    ⟨by simp [setF, dispB], by simp [setF, dispB], by simp [setF, dispB], by simp [setF, dispB],
      by simp [setF, dispB], by simp [setF, dispB], by simp [setF, dispB], by simp [setF, dispB],
      by simp [setF, dispB]⟩ (by omega) hM hn0 hn)
    fun os3 d3 ⟨ho3, p0, p1, p2, p3, p4, p5, p6, p7, p8, hok, hrax, hs3, hdf3, hsv3, hm5⟩ => ?_
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv2
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hsv3
  refine ⟨ho3.trans ho2, fv0, fv, fr, p0, p1, p2, p3, p4, p5, p6, p7, p8,
    ⟨hret, hsb, hws, hwsz, haM, haN, hpc, hA.sl, by rw [hs3, hsp], hdf3, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hok, hrax, hm5⟩
  · rw [c2, b2, hA.rbp]
  · rw [c1, b1, hA.rbx]
  · rw [c4, b4, hA.r13]
  · rw [c5, b5, hA.r14]
  · rw [c3, b3, hA.r12]
  · rw [c6, b6, hA.r15]

end

end Track4.Sp.Fn.NautyBody
