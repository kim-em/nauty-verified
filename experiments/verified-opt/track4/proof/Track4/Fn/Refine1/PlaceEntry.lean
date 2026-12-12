import Track4.Fn.Refine1.PlaceLoop

/-!
# Into the window scan (`L408b6c`, indices 220–233)

`bmin ≠ bmax`: `rsi = *active`, `ebx = -1`, `eax = r12d = cell1`, `rdi = longcode`,
`r10d = hint`, `r11 = numcells`, `r15 = active`. The `jg` at index 227 (`bmin > bmax`) is dead.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

theorem A_le_B (C : PC n) (hC : C.Ok) : C.A ≤ C.B := by
  unfold PC.A PC.B; exact cmin_le_cmax (cs_ne C hC)

theorem sa0 (C : PC n) : C.sa 0 = (C.c1, -1, C.st) := by simp only [PC.sa]; rfl

/-- Normalise the values loaded from the frame. -/
macro "fnorm" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [FrameF.width,
  ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, Nat.shiftRight_zero,
  BitVec.ofNat_toNat, BitVec.setWidth_eq, u64_ofNat, BitVec.ofInt_toInt,
  BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.ofInt_natCast])

section Blocks
variable [WellFormedLayout refine1Prog]

theorem entry_spec (C : PC n) (hC : C.Ok) (s : MachineData) (hbase : Base C.E s)
    (hm : MemAt C.E C.b0 (Bd C.E (arrInt C.st.lab) (arrInt C.st.ptn) C.st.numcells C.w0 C.cnt
      C.bk0 C.WP0) s)
    (hr14 : s.regs.r14.toBitVec = C.E.bkp)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 C.A)
    (hrbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 C.B) (hne : C.A ≠ C.B)
    (hk : ∀ x w bk s, SInv C 0 C.A x w bk s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 234⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 220⟩ := by
  have hrsp := hbase.rsp
  have hB := B_le C hC
  have hn64 := hC.eok.n64
  have hAB := A_le_B C hC
  have hA32 : C.A < 2 ^ 32 := by omega
  have hB32 : C.B < 2 ^ 32 := by omega
  have hP := memAt_pact C.E hm
  have hW := (memAt_focus C.E (bd_act C.E _ _ _ _ _ _ _)).1 hm
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 C.A - BitVec.ofNat 32 C.B := by
    knorm
    rw [hrcx, sw_ofNat _ (by decide), hrbp]
  clear_value v; subst hv
  simp only [cond_z32, ofN32_inj hA32 hB32, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hP ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 224) = 224#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hW ?_
    knorm
    simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
      BitVec.add_zero]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [u64_ofNat, hrcx, sw_ofNat _ (show 32 ≤ 64 by decide), hrbp]
  have hc := cond_g32 (BitVec.ofNat 32 C.A) (BitVec.ofNat 32 C.B)
  have e2 : decide ((BitVec.ofNat 32 C.B).toInt < (BitVec.ofNat 32 C.A).toInt) = false := by
    rw [toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]; simp only [decide_eq_false_iff_not]; omega
  rw [e2] at hc
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .code) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .hint) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .nc) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hP ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 224) = 224#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  refine hk (C.b0 .maxpos) C.w0 C.bk0 _ ⟨⟨hbase.rsp, hbase.df, hbase.rom⟩, ?_, ?_, ?_, ?_, ?_, hrcx,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr13, hrbp, hr14⟩
  · rw [setF_eq_self, sa0]; exact hm
  · rw [sa0]; exact hC.scal.maxpos
  · rw [sa0]; exact hC.act
  · fnorm
  · intro v h1 h2; rw [hC.bk v h1 h2, PC.bkJ, if_neg (by omega)]
  · fnorm; rw [sa0]; exact hC.s1
  · fnorm; rw [sa0]; exact hC.scal.code
  · rw [sa0]; rfl
  · fnorm; rw [sa0]; exact hC.scal.hint
  · fnorm; exact hC.s1
  · fnorm; exact hC.slots.nc
  · fnorm

end Blocks

end Track4.Fn.Refine1.Place
