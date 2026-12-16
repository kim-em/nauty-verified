import Track4.Fn.T3Refine.NcLoopSplit

/-!
# DN-B2: the split branch from `.Ln_placed` (t3Prog 500) to `.Ln_cell`

`t3_rb2` ends with `jmp .Ln_placed`; from there the split branch is the old one. `b2_tail` is the
second half of `nc_cell_split` (NcLoopSplit.lean) from `nc_placed` on, with the facts that the
first half (or `t3_rb2`) leaves as hypotheses: the memory is the placement's result, `rsi` the
workperm, and the frame `fr3` is the scan's. `b2Regs`: the registers the whole branch writes
(`spRegs` and `rdi`, which `t3_rb2` uses for `pa`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The registers the B2 split branch writes. -/
abbrev b2Regs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11]

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
/-- **From `.Ln_placed` (500) to `.Ln_cell`**, the end of a split cell. -/
theorem b2_tail (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (d : MachineData) (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin bmax : Nat)
    (S0 : St) (fr0 : SF → Int) (fr3 : SF → Int) (d5 : MachineData)
    (hF : Fx P) (ha : At t P S0 fr0 d)
    (hN : MapN P sp s.ws (ncFr fr cell1 nx) d) (hI : NcInv P s)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hM : MemOK P.n s.count cell1 cell2 C B bmin bmax)
    (hC : ∀ i < P.n, I32 (C i)) (hB : ∀ i < P.n + 2, I32 (B i)) (hbb : bmin ≤ bmax)
    (hbn : bmax ≤ P.n + 1)
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hm5 : d5.dmem =⋆ Body P (plSt (scS { s with count := C, bucket := B } (scR P s B bmin bmax cell1 cell2))
      (plR P s C B bmin bmax cell1 cell2).1 (plR P s C B bmin bmax cell1 cell2).2) fr3)
    (k5 : RegK b2Regs d d5) (hro5 : d5.rom = d.rom) (hdf5 : d5.df = d.df)
    (hsi5 : d5.regs.rsi.toBitVec = P.pW)
    (hfix3 : FrFix t P fr3) (hK3 : FrK grpSl (setF (ncFr fr cell1 nx) .maxcell (-1)) fr3)
    (hcl3 : fr3 .cell1 = (cell1 : Int))
    (hlc3 : fr3 .lc = ((scR P s B bmin bmax cell1 cell2).longcode : Int))
    (hhint3 : fr3 .hint = (scR P s B bmin bmax cell1 cell2).hint)
    (hmp3 : fr3 .maxpos = (scR P s B bmin bmax cell1 cell2).maxpos) :
    Eventually (step1 t3Prog.toExecutable)
      (CellPostE t P sp (fr .mode) (cellSE P (sS P s C B bmin bmax cell1 cell2) cell1 cell2 nx)
        (rlRE P (sS P s C B bmin bmax cell1 cell2) cell1 cell2 nx).2 nx) ⟨d5, tA 499⟩ := by
  have hn := hF.nlt
  have hnM := hF.nM
  obtain ⟨hSI0, hSI, hfc1, hmp1, hmp2, hRp, hwp, hInv, hprev⟩ :=
    split_pure P s C B bmin bmax cell1 cell2 nx hI hn hF.levlt hc12 hc2 hnx hM hC hB hbb hbn
  refine nc_placed P _ fr3 d5 cell1 _ hm5 (k5.v .rsp (by simp) ha.rsp) hcl3 ?_
  intro d6 hro6 hdf6 hm6 hreg6 h106
  have k6 : RegK b2Regs d d6 := k5.trans (hreg6.mono (by simp))
  refine nc_copy_loop P (plSt (scS { s with count := C, bucket := B }
    (scR P s B bmin bmax cell1 cell2)) (plR P s C B bmin bmax cell1 cell2).1
    (plR P s C B bmin bmax cell1 cell2).2) fr3 cell2 _ hn hc2 (cell2 + 1 - cell1) cell1 s.lab d6
    (by omega) (by omega) (hm6 ▸ hm5)
    (fun j h1 h2 => show I32 ((plR P s C B bmin bmax cell1 cell2).2 j) from
      ⟨by have := (hwp j h1 h2).1; omega, by have := (hwp j h1 h2).2; omega⟩)
    h106 (k6.v .r9 (by simp) h9) (hreg6.v .rsi (by simp) hsi5)
    (k6.v .r12 (by simp) hN.r12) ?_
  intro d7 hro7 hdf7 hreg7 hm7 h107
  have k7 : RegK b2Regs d d7 := k6.trans (hreg7.mono (by simp))
  have hmpf : fr3 .maxpos = (((scR P s B bmin bmax cell1 cell2).maxpos.toNat : Nat) : Int) := by
    rw [hmp3]; simp only [scR] at hmp1 ⊢; omega
  refine nc_copied P _ fr3 d7 cell1 (scR P s B bmin bmax cell1 cell2).maxpos.toNat _ hm7
    (k7.v .rsp (by simp) ha.rsp) hn hnM (by omega) (by simp only [scR] at hmp2 ⊢; omega)
    hcl3 hmpf ?_
  intro d8 hro8 hdf8 hreg8 h88 hm8
  have k8 : RegK b2Regs d d8 := k7.trans (hreg8.mono (by simp))
  have hnf : fr3 .next = nx := by
    rw [hK3 .next (by simp)]; simp [setF, ncFr]
  refine nc_tail_all P _ fr3 d8 cell1 cell2 nx _ hm8 (k8.v .rsp (by simp) ha.rsp) hn hF.levlt
    (Nat.le_of_lt hc12) hc2 hnx hRp hSI.last hnf hfix3.ptn hfix3.lev h88 (k8.v .r9 (by simp) h9)
    (k8.v .r14 (by simp) hN.r14) ?_
  intro d9 hro9 hdf9 hreg9 hm9 h89 h119
  have k9 : RegK b2Regs d d9 := k8.trans (hreg9.mono (by simp))
  have hmode : fr3 .mode = ncFr fr cell1 nx .mode := by
    rw [hK3 .mode (by simp)]; simp [setF]
  refine .done _ ⟨rfl, fr3, ⟨k9.v .rsp (by simp) ha.rsp, ?_, ?_, hm9, hfix3⟩,
    ⟨hlc3, hhint3, hmp3⟩, RegK.mapN k9 (by simp) (hN.ncFr hmode), hmode.trans (by simp [setF, ncFr]), h89, h119, hInv,
    hprev⟩
  · rw [hdf9, hdf8, hdf7, hdf6, hdf5]; exact ha.df
  · rw [hro9, hro8, hro7, hro6, hro5]; exact ha.rom

end Track3.Refine.Nc
