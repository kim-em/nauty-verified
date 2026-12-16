import Track4.Fn.T3Refine.NcLoopSplitPure
import Track4.Fn.T3Refine.NcPlace

/-!
# One nonsingleton cell, the split branch (K8): `.Ln_groups` (385) to `.Ln_cell` (300)

`nc_groups`, the scan (`nc_grp_loop`), `nc_grouped`, the placement (`nc_place_loop`),
`nc_placed`, the copy (`nc_copy_loop`), the active fix (`nc_copied`), `.Ln_tail` and the relink
(`nc_tail_all`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList setF_ne)

/-- The registers the split branch writes (all blocks' lists are inside it). -/
abbrev spRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .r8, .r10, .r11]

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
/-- **The split branch** (385 to 300). -/
theorem nc_cell_split (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (d : MachineData) (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin bmax : Nat)
    (hF : Fx P) (ha : At t P { s with count := C, bucket := B } (ncFr fr cell1 nx) d)
    (hl : Loc s fr) (hN : MapN P sp s.ws (ncFr fr cell1 nx) d) (hI : NcInv P s)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hM : MemOK P.n s.count cell1 cell2 C B bmin bmax)
    (hC : ∀ i < P.n, I32 (C i)) (hB : ∀ i < P.n + 2, I32 (B i)) (hbb : bmin ≤ bmax)
    (hbn : bmax ≤ P.n + 1)
    (hnc : (scR P s B bmin bmax cell1 cell2).numcells < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable)
      (CellPostE t P sp (fr .mode) (cellSE P (sS P s C B bmin bmax cell1 cell2) cell1 cell2 nx)
        (rlRE P (sS P s C B bmin bmax cell1 cell2) cell1 cell2 nx).2 nx) ⟨d, tA kNGroups⟩ := by
  have hn := hF.nlt
  have hnM := hF.nM
  obtain ⟨hSI0, hSI, hfc1, hmp1, hmp2, hRp, hwp, hInv, hprev⟩ :=
    split_pure P s C B bmin bmax cell1 cell2 nx hI hn hF.levlt hc12 hc2 hnx hM hC hB hbb hbn
  refine nc_groups P _ _ d _ ha.mem ha.rsp ?_
  intro d1 hro1 hdf1 hr1 hm1
  have k1 : RegK spRegs d d1 := fun r _ => by simp only [Reg64s.get64, hr1]
  have hfix1 : FrFix t P (setF (ncFr fr cell1 nx) .maxcell (-1)) := ha.fix.set .maxcell rfl _
  have hG0 : GrpM P { s with count := C, bucket := B } cell1 cell2 bmax bmin (sc0 s B cell1)
      (setF (ncFr fr cell1 nx) .maxcell (-1)) d1 := by
    refine ⟨hm1, by rw [hr1]; exact ha.rsp, ?_, ?_, ?_, by simp [setF, sc0], by simp [setF, ncFr],
      hfix1.pnc, hfix1.ptn, hfix1.lev, ?_, by rw [hr1]; exact h9, by rw [hr1]; exact h10,
      by rw [hr1]; exact h11, by rw [hr1]; exact hdi⟩
    · simp [setF, ncFr, sc0]; exact hl.lc
    · simp [setF, ncFr, sc0]; exact hl.hint
    · simp [setF, ncFr, sc0]; exact hl.maxpos
    · rw [hr1]; simp only [sc0, Int.toNat_natCast]; exact h8
  refine nc_grp_loop P { s with count := C, bucket := B } C cell1 cell2 bmin bmax _ hn hnM hF.levlt
    (Nat.le_of_lt hc12) hc2 hbn (bmax + 1 - bmin) bmin (sc0 s B cell1) _ d1 rfl (Nat.le_refl _)
    (by omega) hG0 hSI0 hI.nc hnc ?_
  intro fr3 d3 hG3 hK3 hreg3 hro3 hdf3
  have k3 : RegK spRegs d d3 := k1.trans (hreg3.mono (by simp))
  have hfix3 : FrFix t P fr3 := FrFix.ofK hfix1 hK3 (by simp [SF.var])
  refine nc_grouped P _ fr3 d3 cell1 _ hG3.mem hG3.rsp hG3.cell1 hfix3.wp ?_
  intro d4 hro4 hdf4 hm4 hreg4 h104 hsi4
  have k4 : RegK spRegs d d4 := k3.trans (hreg4.mono (by simp))
  refine nc_place_loop P (scS { s with count := C, bucket := B } (scR P s B bmin bmax cell1 cell2))
    fr3 cell1 cell2 bmin bmax (scR P s B bmin bmax cell1 cell2).bucket _ hn hc2 hbn
    (fun j h1 h2 => hM.win j h1 h2) (fun v h1 h2 h3 => hSI.start v h1 (by omega) h3) hI.lab
    (cell2 + 1 - cell1) cell1 _ _ d4 rfl (Nat.le_refl _) (by omega) (hm4 ▸ hG3.mem)
    (PlaceInv.init _ _) h104 (k4.v .r9 (by simp) h9) hsi4 (k4.v .r12 (by simp) hN.r12)
    (k4.v .r14 (by simp) hN.r14) (hreg4.v .rdi (by simp) hG3.rdi) ?_
  intro d5 hro5 hdf5 hreg5 hm5 hPI h105
  have k5 : RegK spRegs d d5 := k4.trans (hreg5.mono (by simp))
  refine nc_placed P _ fr3 d5 cell1 _ hm5 (k5.v .rsp (by simp) ha.rsp) hG3.cell1 ?_
  intro d6 hro6 hdf6 hm6 hreg6 h106
  have k6 : RegK spRegs d d6 := k5.trans (hreg6.mono (by simp))
  refine nc_copy_loop P (plSt (scS { s with count := C, bucket := B }
    (scR P s B bmin bmax cell1 cell2)) (plR P s C B bmin bmax cell1 cell2).1
    (plR P s C B bmin bmax cell1 cell2).2) fr3 cell2 _ hn hc2 (cell2 + 1 - cell1) cell1 s.lab d6
    (by omega) (by omega) (hm6 ▸ hm5)
    (fun j h1 h2 => show I32 ((plR P s C B bmin bmax cell1 cell2).2 j) from
      ⟨by have := (hwp j h1 h2).1; omega, by have := (hwp j h1 h2).2; omega⟩)
    h106 (k6.v .r9 (by simp) h9) (hreg6.v .rsi (by simp) (hreg5.v .rsi (by simp) hsi4))
    (k6.v .r12 (by simp) hN.r12) ?_
  intro d7 hro7 hdf7 hreg7 hm7 h107
  have k7 : RegK spRegs d d7 := k6.trans (hreg7.mono (by simp))
  have hmpf : fr3 .maxpos = (((scR P s B bmin bmax cell1 cell2).maxpos.toNat : Nat) : Int) := by
    rw [hG3.maxpos]; simp only [scR] at hmp1 ⊢; omega
  refine nc_copied P _ fr3 d7 cell1 (scR P s B bmin bmax cell1 cell2).maxpos.toNat _ hm7
    (k7.v .rsp (by simp) ha.rsp) hn hnM (by omega) (by simp only [scR] at hmp2 ⊢; omega)
    hG3.cell1 hmpf ?_
  intro d8 hro8 hdf8 hreg8 h88 hm8
  have k8 : RegK spRegs d d8 := k7.trans (hreg8.mono (by simp))
  have hnf : fr3 .next = nx := by
    rw [hK3 .next (by simp)]; simp [setF, ncFr]
  refine nc_tail_all P _ fr3 d8 cell1 cell2 nx _ hm8 (k8.v .rsp (by simp) ha.rsp) hn hF.levlt
    (Nat.le_of_lt hc12) hc2 hnx hRp hSI.last hnf hfix3.ptn hfix3.lev h88 (k8.v .r9 (by simp) h9)
    (k8.v .r14 (by simp) hN.r14) ?_
  intro d9 hro9 hdf9 hreg9 hm9 h89 h119
  have k9 : RegK spRegs d d9 := k8.trans hreg9
  have hmode : fr3 .mode = ncFr fr cell1 nx .mode := by
    rw [hK3 .mode (by simp)]; simp [setF]
  refine .done _ ⟨rfl, fr3, ⟨k9.v .rsp (by simp) ha.rsp, ?_, ?_, hm9, hfix3⟩,
    ⟨hG3.lc, hG3.hint, hG3.maxpos⟩, RegK.mapN k9 (by simp) (hN.ncFr hmode), hmode.trans (by simp [setF, ncFr]), h89, h119, hInv,
    hprev⟩
  · rw [hdf9, hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf1]; exact ha.df
  · rw [hro9, hro8, hro7, hro6, hro5, hro4, hro3, hro1]; exact ha.rom

end Track3.Refine.Nc
