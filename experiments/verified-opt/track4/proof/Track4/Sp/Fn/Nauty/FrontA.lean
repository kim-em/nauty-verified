import Track4.Sp.Fn.Nauty.Root1
import Track4.Sp.Fn.Nauty.Orb2

/-!
# `nauty()`: indices 473 to 548 in the process

`fa473` chains `g473_514` (`dispatch.init = NULL`, `g`, `canong`, `doschreier = 0`) and
`orb_seg` (`orbits[i] = i`). The `.rodata` constants of the `orbits` loop are readable by `NT`,
which holds along the run (`eventually_nt`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000 in
/-- **Indices 473 to 548 in the process.** -/
theorem fa473 (os : OS) (d : MachineData) (B : NautyF → Int) (fv : FrF → Int)
    (F : Mem 64 → Prop) (sp gv po : BitVec 64) (n : Nat) (v : Nat → Int)
    (hm : d.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ (CellsAt 4 po v n ⋆ F)))
    (hsp : d.regs.rsp.toBitVec = sp - 136) (hdi : B .dInit = 0) (hds : B .doschreier = 0)
    (hor : B .orbits = po.toInt) (hl18 : fv .l18 = gv.toInt)
    (hr8 : d.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) (hpo : po.toNat + 4 * n ≤ 2 ^ 47) (hnt : NT d) :
    Eventually (Proc.step sparseImage) (Pt (A 548) (fun os' e => os' = os ∧
      e.regs.rsp = d.regs.rsp ∧ e.df = d.df ∧ SavedRegs d e ∧ e.rom = d.rom ∧
      e.regs.r8 = d.regs.r8 ∧ NT e ∧
      (e.dmem =⋆ nautyR.At (setF (setF B .g gv.toInt) .canong d.regs.r15.toBitVec.toInt) ⋆
        ((frR (sp - 136)).At (setF fv .l4c 0) ⋆ (CellsAt 4 po (fun i => (i : Int)) n ⋆ F)))))
      ⟨⟨d, A 473⟩, os, none⟩ := by
  have h1 := eventually_nt (pt_run (os := os)
    (g473_514 d B fv (CellsAt 4 po v n ⋆ F) sp gv n hm hsp hdi hds hl18 hr8 hn0 hn)) hnt
  refine eventually_trans _ _ _ _ h1 fun σ ⟨⟨hx, ho, hpc, k1, k2, k3, k4, k5, hax, hcx, hm1⟩, hnt1⟩ => ?_
  obtain ⟨⟨s1, pc1⟩, os1, ex1⟩ := σ
  simp only at hx ho hpc k1 k2 k3 k4 k5 hax hcx hm1 hnt1
  subst hx ho hpc
  have hm2 : s1.dmem =⋆ CellsAt 4 po v n ⋆
      (nautyR.At (setF (setF B .g gv.toInt) .canong d.regs.r15.toBitVec.toInt) ⋆
        ((frR (sp - 136)).At (setF fv .l4c 0) ⋆ F)) := nb_sep_ac (by ac_rfl) hm1
  have h2 := eventually_nt (pt_run (os := os1) (orb_seg s1 po n v _ hn0 hn hpo hax
    (by rw [k5]; exact hr8) (by rw [hcx, hor, BitVec.ofInt_toInt]) hnt1.2.1.1 hnt1.2.1.2 hm2)) hnt1
  refine eventually_weaken _ _ _ _ (fun σ ⟨⟨hx, ho, hpc, hK, _, hm3⟩, hnt2⟩ =>
    ⟨hx, hpc, ho, hK.rsp.trans k1, hK.df.trans k2, ?_, hK.rom.trans k4, hK.r8.trans k5, hnt2,
      nb_sep_ac (by ac_rfl) hm3⟩) h2
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := k3
  exact ⟨hK.rbx.trans j1, hK.rbp.trans j2, hK.r12.trans j3, hK.r13.trans j4, hK.r14.trans j5,
    hK.r15.trans j6⟩

end Track4.Sp.Fn.NautyBody
