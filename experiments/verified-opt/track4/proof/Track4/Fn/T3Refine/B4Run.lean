import Track4.Fn.T3Refine.B4PlaceL
import Track4.Fn.T3Refine.B4Pk
import Track4.Fn.T3Refine.B4Grp
import Track4.Fn.T3Refine.B2Run

/-!
# DQ-B4: the run of `t3_rb4` on a split cell with `bmax - bmin ≤ 3` and `n ≤ 65535`, from the
tally setup (6) to its `jmp .Ln_placed` (`B4Post`, `B2Post` with a general `bmax`)

The tally (`b4_tally_loop`) gives the histogram's lanes, `b4_bk_loop` stores them as `members`'
bucket `B` (`bk_ncTB`); the group loop is `nc_grp_loop`'s copy (`b4_grp_loop`, `r11` packs
`bmin` and `bmax`); the placement runs with the bucket in lanes (`b4_pk_loop`,
`b4_place_loop`) and `b4_wb_loop` writes `place`'s bucket back (`place_bk`).
The post is what `b2_tail` needs at `.Ln_placed`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The post of `t3_rb4`'s run: at its `jmp .Ln_placed`, what `b2_tail` needs (`B2Post` with
`bmax`). -/
def B4Post (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin bmax : Nat) (pc : Int64) (st : MachineState) : Prop :=
  st.pc = pc ∧ ∃ fr3 : SF → Int,
    (st.data.dmem =⋆ Body P (plSt (scS { s with count := C, bucket := B }
      (scR P s B bmin bmax cell1 cell2)) (plR P s C B bmin bmax cell1 cell2).1
      (plR P s C B bmin bmax cell1 cell2).2) fr3) ∧
    RegK b2Regs d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
    st.data.regs.rsi.toBitVec = P.pW ∧ FrFix t P fr3 ∧
    FrK grpSl (setF (ncFr fr cell1 nx) .maxcell (-1)) fr3 ∧ fr3 .cell1 = (cell1 : Int) ∧
    fr3 .lc = ((scR P s B bmin bmax cell1 cell2).longcode : Int) ∧
    fr3 .hint = (scR P s B bmin bmax cell1 cell2).hint ∧
    fr3 .maxpos = (scR P s B bmin bmax cell1 cell2).maxpos

/-- The stored lanes are the histogram's bucket. -/
theorem bk_ncTB (C B0 : Nat → Int) (cell1 bmin bmax len : Nat) :
    bk (ncTB C B0 cell1 bmin bmax len) B0 bmin (bmax + 1) = ncTB C B0 cell1 bmin bmax len := by
  funext v; simp only [bk, ncTB]
  by_cases h : bmin ≤ v ∧ v ≤ bmax
  · rw [if_pos (show bmin ≤ v ∧ v < bmax + 1 by omega)]
  · rw [if_neg (show ¬ (bmin ≤ v ∧ v < bmax + 1) by omega), if_neg h]

/-- `NcKeepB` from a run that writes only `rax`. -/
theorem NcKeepB.ofRegK {d d' : MachineData} (h : RegK [.rax] d d') (hro : d'.rom = d.rom)
    (hdf : d'.df = d.df) : NcKeepB d d' := by
  have g : ∀ r : Reg64, r ≠ .rax → d'.regs.get64 r = d.regs.get64 r := fun r hr => h r (by simpa using hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hro, hdf⟩
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .rdi (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .rsp (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .r9 (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .r10 (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .r11 (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .r12 (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .r13 (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .r14 (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .r15 (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .rbx (by decide))
  · exact UInt64.toBitVec_inj.mp (by simpa [Reg64s.get64] using g .rbp (by decide))

variable [WellFormedLayout t3rb4Prog]

set_option maxHeartbeats 4000000 in
/-- 6, 7: `rsi = 0`, `rdx = r8`. -/
theorem b4_tset (d : MachineData) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 8 ∧
      st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rsi, .rdx] d st.data ∧
      st.data.regs.rsi.toBitVec = BitVec.ofNat 64 0 ∧ st.data.regs.rdx = d.regs.r8)
      ⟨d, b4A 6⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, by regk, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, BitVec.xor_self]
  all_goals rfl

set_option maxHeartbeats 4000000 in
/-- 18: `rax = r10`. -/
theorem b4_18 (d : MachineData) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 19 ∧
      st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rax] d st.data ∧
      st.data.regs.rax = d.regs.r10)
      ⟨d, b4A 18⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, by regk, ?_⟩
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  done

set_option maxHeartbeats 8000000 in
/-- **`t3_rb4` from the tally setup (6) to its `jmp .Ln_placed`** on a split cell with
`bmax - bmin ≤ 3` and `n ≤ 65535`. -/
theorem b4_run (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (d : MachineData) (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin bmax : Nat)
    (hF : Fx P) (ha : At t P { s with count := C } (ncFr fr cell1 nx) d)
    (hl : Loc s fr) (hI : NcInv P s)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hM : MemOK P.n s.count cell1 cell2 C B bmin bmax)
    (hbb : bmin ≤ bmax) (hb3 : bmax - bmin ≤ 3) (hN : P.n ≤ 65535) (hbn : bmax ≤ P.n + 1)
    (hBe : B = ncTB C s.bucket cell1 bmin bmax (cell2 + 1 - cell1))
    (hnc : (scR P s B bmin bmax cell1 cell2).numcells < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) (hdi : d.regs.rdi.toBitVec = P.pB)
    (h12 : d.regs.r12.toBitVec = P.pl) (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3rb4Prog.toExecutable)
      (B4Post t P s fr d cell1 cell2 nx C B bmin bmax (b4A 119 + -7030)) ⟨d, b4A 6⟩ := by
  have hn := hF.nlt
  have hnM := hF.nM
  have hlev := hF.levlt
  have hb3' : bmax ≤ bmin + 3 := by omega
  generalize hsz : cell2 + 1 - cell1 = size at hBe
  have hsz' : cell2 + 1 - cell1 = size := hsz
  have hC : ∀ i < P.n, I32 (C i) := by
    intro i hi
    by_cases hw : cell1 ≤ i ∧ i ≤ cell2
    · obtain ⟨a, b, c⟩ := hM.win i hw.1 hw.2; constructor <;> omega
    · rw [hM.out i hw]; exact hI.scr.count i hi
  have hB : ∀ i < P.n + 2, I32 (B i) := by
    intro i hi
    rw [hBe]; simp only [ncTB]; split
    · have h1 := ncHist_nonneg C cell1 size i
      have h2 := ncHist_le C cell1 size i
      constructor <;> omega
    · exact hI.scr.bucket i hi
  obtain ⟨hSI0, hSI, hfc1, hmp1, hmp2, hRp, hwp, hInv, hprev⟩ :=
    split_pure P s C B bmin bmax cell1 cell2 nx hI hn hlev hc12 hc2 hnx hM hC hB hbb hbn
  have hcT : ∀ j, cell1 ≤ j → j ≤ cell2 → (bmin : Int) ≤ C j ∧ C j ≤ bmax := fun j h1 h2 => by
    have := hM.win j h1 h2; omega
  -- 6, 7: `xorl %esi, %esi; movq %r8, %rdx`
  refine eventually_trans _ _ _ _ (b4_tset d) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hdm1, hro1, hdf1, hk1, hsi1, hdx1⟩
  simp only at hpc1 hdm1 hro1 hdf1 hk1 hsi1 hdx1
  subst hpc1
  -- the tally (8 .. 17)
  refine eventually_trans _ _ _ _ (b4_tally_loop P { s with count := C } (ncFr fr cell1 nx) s.bucket cell1 cell2
    bmin bmax hN hc2 hbb hb3' hbn hcT size cell1 d1 (by omega) (Nat.le_refl _) (by omega) (hdm1 ▸ ha.mem)
    (by rw [hdx1]; exact h8) (by rw [hsi1, Nat.sub_self]; simp only [tl, lanes_tally0])
    (hk1.v .r9 (by simp) h9) (hk1.v .r10 (by simp) h10) (hk1.v .r14 (by simp) h14)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hdm2, hro2, hdf2, hk2, hsi2⟩
  simp only at hpc2 hdm2 hro2 hdf2 hk2 hsi2
  subst hpc2
  have hsi2' : d2.regs.rsi.toBitVec = BitVec.ofNat 64 (lanes B bmin (bmax + 1 - bmin)) := by
    rw [hsi2, hsz', hBe]
  have k2 : RegK b2Regs d d2 := (hk1.mono (by simp)).trans (hk2.mono (by simp))
  -- 18
  refine eventually_trans _ _ _ _ (b4_18 d2) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc3, hdm3, hro3, hdf3, hk3, hax3⟩
  simp only at hpc3 hdm3 hro3 hdf3 hk3 hax3
  subst hpc3
  have k3 : RegK b2Regs d d3 := k2.trans (hk3.mono (by simp))
  have q3 : RegK [.rax, .rcx, .rdx, .rsi] d d3 :=
    ((hk1.mono (by simp)).trans hk2).trans (hk3.mono (by simp))
  have hOKB : LaneOK B bmin (bmax + 1 - bmin) := by
    rw [hBe]; exact laneOK_tally C s.bucket cell1 bmin bmax size (by omega)
  -- the bucket stores (19 .. 26)
  refine eventually_trans _ _ _ _ (b4_bk_loop P { s with count := C } (ncFr fr cell1 nx) B bmin bmax hN hbb
    hb3' hbn hOKB (bmax + 1 - (bmin + 0)) 0 d3 rfl (by omega)
    (by rw [Nat.add_zero, bk_nil]; exact hdm3 ▸ hdm2 ▸ hdm1 ▸ ha.mem)
    (by rw [hax3, Nat.add_zero]; exact hk2.v .r10 (by simp) (hk1.v .r10 (by simp) h10))
    (by rw [Nat.add_zero]; exact hk3.v .rsi (by simp) hsi2')
    (q3.v .r11 (by simp) h11) (q3.v .rdi (by simp) hdi)) ?_
  rintro ⟨d4, pc4⟩ ⟨hpc4, hm4, hro4, hdf4, hk4⟩
  simp only at hpc4 hm4 hro4 hdf4 hk4
  subst hpc4
  rw [hBe, bk_ncTB, ← hBe] at hm4
  have k4 : RegK b2Regs d d4 := k3.trans (hk4.mono (by simp))
  have q4 : RegK [.rax, .rcx, .rdx, .rsi] d d4 := q3.trans (hk4.mono (by simp))
  -- 27 .. 29: `r11 = bmax | bmin << 32`
  refine eventually_trans _ _ _ _ (b4_pack d4 bmin bmax (by omega) (by omega)
    (hk4.v .r10 (by simp) (hk3.v .r10 (by simp) (hk2.v .r10 (by simp) (hk1.v .r10 (by simp) h10))))
    (q4.v .r11 (by simp) h11)) ?_
  rintro ⟨d5, pc5⟩ ⟨hpc5, hdm5, hro5, hdf5, hk5, h115⟩
  simp only at hpc5 hdm5 hro5 hdf5 hk5 h115
  subst hpc5
  have k5 : RegK b2Regs d d5 := k4.trans (hk5.mono (by simp))
  have q5 : RegK [.rax, .rcx, .rdx, .rsi, .r11] d d5 := (q4.mono (by simp)).trans (hk5.mono (by simp))
  have hrsp5 : d5.regs.rsp.toBitVec = P.r - 184#64 := k5.v .rsp (by simp) ha.rsp
  -- the group loop (`nc_grp_loop`'s copy)
  refine b4_groups P { s with count := C, bucket := B } _ d5 _ (hdm5 ▸ hm4) hrsp5 ?_
  intro e1 hroe1 hdfe1 hre1 hme1
  have ke1 : RegK b2Regs d e1 := fun r hr => by rw [← k5 r hr]; simp only [Reg64s.get64, hre1]
  have qe1 : RegK [.rax, .rcx, .rdx, .rsi, .r11] d e1 := fun r hr => by
    rw [← q5 r hr]; simp only [Reg64s.get64, hre1]
  have hfix1 : FrFix t P (setF (ncFr fr cell1 nx) .maxcell (-1)) := ha.fix.set .maxcell rfl _
  have hG0 : GrpM4 P { s with count := C, bucket := B } cell1 cell2 bmax (rR bmin bmax) bmin (sc0 s B cell1)
      (setF (ncFr fr cell1 nx) .maxcell (-1)) e1 := by
    refine ⟨hme1, ke1.v .rsp (by simp) ha.rsp, ?_, ?_, ?_, by simp [setF, sc0], by simp [setF, ncFr],
      hfix1.pnc, hfix1.ptn, hfix1.lev, ?_, ke1.v .r9 (by simp) h9, ?_, ?_, qe1.v .rdi (by simp) hdi⟩
    · simp [setF, ncFr, sc0]; exact hl.lc
    · simp [setF, ncFr, sc0]; exact hl.hint
    · simp [setF, ncFr, sc0]; exact hl.maxpos
    · simp only [sc0, Int.toNat_natCast]; exact qe1.v .r8 (by simp) h8
    · show e1.regs.r10.toBitVec = _
      rw [hre1]
      exact hk5.v .r10 (by simp) (hk4.v .r10 (by simp) (hk3.v .r10 (by simp)
        (hk2.v .r10 (by simp) (hk1.v .r10 (by simp) h10))))
    · show e1.regs.r11.toBitVec = _
      rw [hre1]; exact h115
  refine b4_grp_loop P { s with count := C, bucket := B } C cell1 cell2 bmin bmax (rR bmin bmax) _
    (rR_lo bmin bmax (by omega) (by omega)) hn hnM hlev (Nat.le_of_lt hc12) hc2 hbn
    (bmax + 1 - bmin) bmin (sc0 s B cell1) _ e1 rfl (Nat.le_refl _) (by omega) hG0 hSI0 hI.nc hnc ?_
  intro fr3 d6 hG3 hK3 hreg6 hro6 hdf6
  have k6 : RegK b2Regs d d6 := ke1.trans (hreg6.mono (by simp))
  have hfix3 : FrFix t P fr3 := FrFix.ofK hfix1 hK3 (by simp [SF.var])
  -- the positions after the scan
  have hbpos : ∀ v, bmin ≤ v → v ≤ bmax →
      0 ≤ (scR P s B bmin bmax cell1 cell2).bucket v ∧
        (scR P s B bmin bmax cell1 cell2).bucket v ≤ cell2 + 1 := by
    intro v h1 h2
    by_cases hN0 : 0 < N C cell1 cell2 v
    · have := hSI.start v h1 (by omega) hN0; omega
    · have hz : (scR P s B bmin bmax cell1 cell2).bucket v = 0 :=
        scan_zero P.level cell1 cell2 v _ _ _ (by simp only [sc0]; rw [hM.mult v h1 h2]; simp; omega)
      rw [hz]; omega
  generalize hS0 : (scR P s B bmin bmax cell1 cell2).bucket = S0 at hbpos
  have hOKS : LaneOK S0 bmin (bmax + 1 - bmin) := fun k hk => by
    have := hbpos (bmin + k) (by omega) (by omega); omega
  -- 77 .. 82: unpack `r11`
  refine eventually_trans _ _ _ _ (b4_unpack d6 bmin bmax (by omega) (by omega) hG3.r11) ?_
  rintro ⟨d7, pc7⟩ ⟨hpc7, hdm7, hro7, hdf7, hk7, h107, h117, hsi7, hax7⟩
  simp only at hpc7 hdm7 hro7 hdf7 hk7 h107 h117 hsi7 hax7
  subst hpc7
  have k7 : RegK b2Regs d d7 := k6.trans (hk7.mono (by simp))
  have hm7 : d7.dmem =⋆ Body P (scS { s with count := C, bucket := B } (scR P s B bmin bmax cell1 cell2)) fr3 :=
    hdm7 ▸ hG3.mem
  -- 83 .. 89: the bucket into lanes
  refine eventually_trans _ _ _ _ (b4_pk_loop P (scS { s with count := C, bucket := B }
    (scR P s B bmin bmax cell1 cell2)) fr3 bmin bmax hN hbb hb3' hbn (by simp only [scS]; rw [hS0]; exact hOKS)
    (bmax - bmin) d7 (Nat.le_refl _) hm7 (by rw [hax7, show bmin + (bmax - bmin) = bmax by omega])
    (by rw [hsi7, show bmax - bmin - (bmax - bmin) = 0 by omega]; rfl) h107
    (hk7.v .rdi (by simp) hG3.rdi)) ?_
  rintro ⟨d8, pc8⟩ ⟨hpc8, hdm8, hro8, hdf8, hk8, hsi8⟩
  simp only at hpc8 hdm8 hro8 hdf8 hk8 hsi8
  subst hpc8
  have k8 : RegK b2Regs d d8 := k7.trans (hk8.mono (by simp))
  -- 90, 91
  refine eventually_trans _ _ _ _ (b4_pre P _ fr3 d8 cell1 (hdm8 ▸ hm7) (k8.v .rsp (by simp) ha.rsp)
    hG3.cell1 hfix3.wp) ?_
  rintro ⟨d9, pc9⟩ ⟨hpc9, hdm9, hro9, hdf9, hk9, hdx9, h89⟩
  simp only at hpc9 hdm9 hro9 hdf9 hk9 hdx9 h89
  subst hpc9
  have k9 : RegK b2Regs d d9 := k8.trans (hk9.mono (by simp))
  have h109 : d9.regs.r10.toBitVec = BitVec.ofNat 64 bmin :=
    hk9.v .r10 (by simp) (hk8.v .r10 (by simp) h107)
  have h119 : d9.regs.r11.toBitVec = BitVec.ofNat 64 bmax :=
    hk9.v .r11 (by simp) (hk8.v .r11 (by simp) h117)
  -- 92 .. 106: the placement
  have hcP : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ C j ∧ bmin ≤ (C j).toNat ∧ (C j).toNat ≤ bmax := hM.win
  refine b4_place_loop P (scS { s with count := C, bucket := B } (scR P s B bmin bmax cell1 cell2)) fr3
    cell1 cell2 bmin bmax S0 _ hN hc2 hbb hb3' hbn hcP
    (fun v h1 h2 h3 => by rw [← hS0]; exact hSI.start v h1 (by omega) h3) hI.lab size cell1 S0 s.workperm d9
    hsz' (Nat.le_refl _) (by omega) (hdm9 ▸ hdm8 ▸ hm7) (PlaceInv.init _ _) hOKS hdx9
    (k9.v .r9 (by simp) h9) h109 (hk9.v .rsi (by simp) (by show d8.regs.rsi.toBitVec = _; rw [hsi8]; simp only [scS]; rw [hS0])) h89
    (k9.v .r12 (by simp) h12) (k9.v .r14 (by simp) h14) ?_
  intro d10 hro10 hdf10 hreg10 hm10 hPI10 hOK10 hsi10
  have k10 : RegK b2Regs d d10 := k9.trans (hreg10.mono (by simp))
  -- 107, 108
  refine eventually_trans _ _ _ _ (b4_mid P _ fr3 d10 hm10 (k10.v .rsp (by simp) ha.rsp) hfix3.bucket) ?_
  rintro ⟨d11, pc11⟩ ⟨hpc11, hdm11, hro11, hdf11, hk11, hdi11, hax11⟩
  simp only at hpc11 hdm11 hro11 hdf11 hk11 hdi11 hax11
  subst hpc11
  have k11 : RegK b2Regs d d11 := k10.trans (hk11.mono (by simp))
  -- 109 .. 116: the lanes back to the bucket
  have hpcnt : ∀ j, cell1 ≤ j → j < cell1 + size → bmin ≤ (C j).toNat ∧ (C j).toNat ≤ bmax :=
    fun j h1 h2 => ⟨(hM.win j h1 (by omega)).2.1, (hM.win j h1 (by omega)).2.2⟩
  refine eventually_trans _ _ _ _ (b4_wb_loop P { (scS { s with count := C, bucket := B }
    (scR P s B bmin bmax cell1 cell2)) with workperm := (place C s.lab size cell1 S0 s.workperm).2 } fr3
    (place C s.lab size cell1 S0 s.workperm).1 bmin bmax hN hbb hb3' hbn hOK10
    (bmax + 1 - (bmin + 0)) 0 d11 rfl (by omega)
    (by rw [Nat.add_zero]; simp only [scS] at hm10 ⊢; rw [hS0] at hm10; rw [hS0, bk_nil]; exact hdm11 ▸ hm10)
    (by rw [hax11, Nat.add_zero]; exact hreg10.v .r10 (by simp) h109)
    (by rw [Nat.add_zero]; exact hk11.v .rsi (by simp) hsi10)
    (hk11.v .r11 (by simp) (hreg10.v .r11 (by simp) h119)) hdi11) ?_
  rintro ⟨d12, pc12⟩ ⟨hpc12, hm12, hro12, hdf12, hk12⟩
  simp only at hpc12 hm12 hro12 hdf12 hk12
  subst hpc12
  have k12 : RegK b2Regs d d12 := k11.trans (hk12.mono (by simp))
  -- 117, 118
  refine eventually_weaken _ _ _ _ ?_ (b4_end d12)
  rintro st ⟨hpc, hdm13, hro13, hdf13, hk13, hsi13⟩
  have e : plR P s C B bmin bmax cell1 cell2 = place C s.lab size cell1 S0 s.workperm := by
    unfold plR; rw [hsz', hS0]
  refine ⟨hpc, fr3, ?_, k12.trans (hk13.mono (by simp)), ?_, ?_, ?_, hfix3, hK3, hG3.cell1, hG3.lc,
    hG3.hint, hG3.maxpos⟩
  · rw [hdm13, e]
    simp only [scS] at hm12
    rw [hS0, place_bk C s.lab size cell1 bmin bmax S0 s.workperm hpcnt] at hm12
    exact hm12
  · rw [hro13, hro12, hro11, hro10, hro9, hro8, hro7, hro6, hroe1, hro5, hro4, hro3, hro2, hro1]
  · rw [hdf13, hdf12, hdf11, hdf10, hdf9, hdf8, hdf7, hdf6, hdfe1, hdf5, hdf4, hdf3, hdf2, hdf1]
  · rw [show st.data.regs.rsi = d12.regs.r8 from hsi13]
    exact hk12.v .r8 (by simp) (hk11.v .r8 (by simp) (hreg10.v .r8 (by simp) h89))

end Track3.Refine.Nc
