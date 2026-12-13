import Track4.Sp.Fn.Nauty.Seg1

/-!
# `nauty()`, segment 2: indices 0 to 172 in one piece

`seg1` chains `seg_a`, `seg_b`, `seg_b2` and `seg_c` of `Seg1.lean`: from the entry with the
frame, the options, nauty.c's zero statics and the dispatch vector, to the stores of `m` and `n`
(`0x4040e0`) with the dispatch table copied (`dispB M`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000

theorem nb_ofInt32_nat (M : Nat) : BitVec.ofInt 32 (M : Int) = BitVec.ofNat 32 M := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The registers and frame slots at index 172, relative to the entry state `t`. -/
structure At172 (t : MachineData) (fv0 : FrF → Int) (M n : Nat) (W : Mem 64 → Prop)
    (fv : FrF → Int) (s : MachineData) : Prop where
  mem : s.dmem =⋆ nautyR.At (dispB M (fun _ => 0)) ⋆ ((frR (t.regs.rsp.toBitVec - 136)).At fv ⋆ W)
  sl : Sl t fv0 fv
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136
  df : s.df = t.df
  rom : s.rom = t.rom
  rbp : s.regs.rbp = t.regs.rsi
  rbx : s.regs.rbx.toBitVec = t.regs.rdx.toBitVec
  r13 : s.regs.r13.toBitVec = t.regs.rcx.toBitVec
  r14 : s.regs.r14.toBitVec = t.regs.r9.toBitVec
  r12 : s.regs.r12.toBitVec = BitVec.ofInt 64 (fv0 .aSb)
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  r15 : s.regs.r15.toBitVec = BitVec.ofInt 64 (fv0 .aPc)

section
attribute [local instance] chunk025_layout

/-- **Indices 0 to 172.** -/
theorem seg1 (t : MachineData) (fv : FrF → Int) (outf : Int) (fr : OptF → Int)
    (Z : Mem 64 → Prop) (M n : Nat)
    (hm : t.dmem =⋆ (frR (t.regs.rsp.toBitVec - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆
      (nautyR.At (fun _ => 0) ⋆ (DispAt ⋆ Z))))
    (hr9 : t.regs.r9.toBitVec = optA)
    (haM : (BitVec.ofInt 64 (fv .aM)).setWidth 32 = BitVec.ofInt 32 (M : Int))
    (haN : (BitVec.ofInt 64 (fv .aN)).setWidth 32 = BitVec.ofInt 32 (n : Int))
    (hM : M ≤ 1024) (hn0 : 0 < n) (hn : n ≤ 64 * M) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 172 ∧
      ∃ fv', At172 t fv M n (optR.At (optVals outf fr) ⋆ (DispAt ⋆ Z)) fv' st.data) ⟨t, A 0⟩ := by
  refine eventually_trans _ _ _ _ (seg_a t fv (optVals outf fr) _ hm hr9 rfl) ?_
  rintro ⟨s, pc⟩ ⟨hpc, fv', hm', hsl, hrsp, hdf, hrom, hrax, hrbp, hrbx, hrcx, hrdx, hr9', hr13,
    hr14, hr12, hrsi, hr8, hr15⟩
  simp only at hpc; subst hpc
  rw [← hrsp] at hm'
  refine eventually_trans _ _ _ _ (seg_b s fv' (optVals outf fr) (fun _ => 0) Z hm'
    (by rw [hrax]; rfl) (by rw [hr9']; exact hr9) rfl) ?_
  rintro ⟨s2, pc⟩ ⟨hpc, ⟨b6, hm6, hb6⟩, h2bp, h2si, h2r8, h2r12, h2r15, h2sp, h2bx, h2r13, h2r14,
    h2df, h2rom⟩
  simp only at hpc; subst hpc
  have hsiM : s2.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 M := by
    rw [h2si, hrsi, ← setWidth_ofInt32, haM, nb_ofInt32_nat]
  have hr8n : s2.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
    rw [h2r8, hr8, ← setWidth_ofInt32, haN, nb_ofInt32_nat]
  refine eventually_trans _ _ _ _ (seg_b2 s2 (fun _ => 0) b6 _ M hm6 hb6 (by omega) hsiM) ?_
  rintro ⟨s3, pc⟩ ⟨hpc, ⟨b7, hm7, hb7⟩, h3bx, h3bp, h3si, h3r8, h3r12, h3r13, h3r14, h3r15, h3sp,
    h3df, h3rom⟩
  simp only at hpc; subst hpc
  have e7 : b7 = dispB M (fun _ => 0) := funext hb7
  subst e7
  refine eventually_weaken _ _ _ _ ?_ (seg_c s3 _ _ M n hm7 (by simp [dispB]) (by simp [dispB])
    (by simp [dispB]) (by rw [h3si]; exact hsiM) (by rw [h3r8]; exact hr8n) hM hn0 hn)
  rintro ⟨s4, pc⟩ ⟨hpc, hx⟩
  simp only at hpc ⊢
  refine ⟨hpc, fv', by rw [hx.dmem, ← hrsp]; exact hm7, hsl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hx.rsp, h3sp, h2sp, hrsp]
  · rw [hx.df, h3df, h2df, hdf]
  · rw [hx.rom, h3rom, h2rom, hrom]
  · rw [hx.rbp, h3bp, h2bp, hrbp]
  · rw [hx.rbx, h3bx, h2bx, hrdx]
  · rw [hx.r13, h3r13, h2r13, hrcx]
  · rw [hx.r14, h3r14, h2r14, hr9']
  · rw [hx.r12, h3r12, h2r12, hr12]
  · rw [hx.rsi, h3si]; exact hsiM
  · rw [hx.r8, h3r8]; exact hr8n
  · rw [hx.r15, h3r15, h2r15, hr15]

end

end Track4.Sp.Fn.NautyBody
