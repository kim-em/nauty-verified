import Track4.Fn.T3Refine.B2Grp
import Track4.Fn.T3Refine.B2PlaceL
import Track4.Fn.T3Refine.B2Tally
import Track4.Fn.T3Refine.B2Ends
import Track4.Fn.T3Refine.B2Tail

/-!
# DN-B2: the run of `t3_rb2` on a cell with `bmax = bmin + 1`, from `.Lb2_go` (6) to its
`jmp .Ln_placed` (`B2Post`)

The sum (`b2_sum_loop`) and the two stores (`b2_tally`) give `members`' bucket `B`
(`tally_two_eq`); the group loop is `nc_grp_loop`'s copy (`b2_grp_loop`); the two-position
placement (`b2_place_loop`, `b2_pend`) gives `place`'s bucket and workperm (`place_two_eq_model`).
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

/-- A zero bucket entry stays zero through the scan. -/
theorem scan_zero (level : Int) (cell1 cell2 v : Nat) : ∀ k i (sc : Scan), sc.bucket v = 0 →
    (scan level cell1 cell2 k i sc).bucket v = 0
  | 0, _, _, h => h
  | k + 1, i, sc, h => by
    rw [scan]
    apply scan_zero level cell1 cell2 v k (i + 1)
    unfold scanStep
    by_cases hb : sc.bucket i = 0
    · simp only [hb, ↓reduceIte]; exact h
    · simp only [hb, ↓reduceIte]
      repeat' split
      all_goals simp only [upd]; split <;> simp_all

/-- `place2`'s positions grow by at most the number of members. -/
theorem place2_le (count lab : Nat → Int) (bmin : Nat) : ∀ k i (pa pb : Int) (W : Nat → Int),
    (place2 count lab bmin k i pa pb W).1 ≤ pa + k ∧ (place2 count lab bmin k i pa pb W).2.1 ≤ pb + k
  | 0, i, pa, pb, W => by simp [place2]
  | k + 1, i, pa, pb, W => by
    rw [place2]
    split
    · have := place2_le count lab bmin k (i + 1) (pa + 1) pb (upd W pa.toNat (lab i)); omega
    · have := place2_le count lab bmin k (i + 1) pa (pb + 1) (upd W pb.toNat (lab i)); omega

/-- The post of `t3_rb2`'s run: at its `jmp .Ln_placed`, what `b2_tail` needs. -/
def B2Post (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin : Nat) (pc : Int64) (st : MachineState) : Prop :=
  st.pc = pc ∧ ∃ fr3 : SF → Int,
    (st.data.dmem =⋆ Body P (plSt (scS { s with count := C, bucket := B }
      (scR P s B bmin (bmin + 1) cell1 cell2)) (plR P s C B bmin (bmin + 1) cell1 cell2).1
      (plR P s C B bmin (bmin + 1) cell1 cell2).2) fr3) ∧
    RegK b2Regs d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
    st.data.regs.rsi.toBitVec = P.pW ∧ FrFix t P fr3 ∧
    FrK grpSl (setF (ncFr fr cell1 nx) .maxcell (-1)) fr3 ∧ fr3 .cell1 = (cell1 : Int) ∧
    fr3 .lc = ((scR P s B bmin (bmin + 1) cell1 cell2).longcode : Int) ∧
    fr3 .hint = (scR P s B bmin (bmin + 1) cell1 cell2).hint ∧
    fr3 .maxpos = (scR P s B bmin (bmin + 1) cell1 cell2).maxpos

variable [WellFormedLayout t3rb2Prog]

set_option maxHeartbeats 4000000 in
/-- **`t3_rb2` from `.Lb2_go` (6) to its `jmp .Ln_placed`** on a cell with `bmax = bmin + 1`. -/
theorem b2_run (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (d : MachineData) (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin : Nat)
    (hF : Fx P) (ha : At t P { s with count := C } (ncFr fr cell1 nx) d)
    (hl : Loc s fr) (hI : NcInv P s)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hM : MemOK P.n s.count cell1 cell2 C B bmin (bmin + 1))
    (hbn : bmin + 1 ≤ P.n + 1)
    (hBe : B = ncTB C s.bucket cell1 bmin (bmin + 1) (cell2 + 1 - cell1))
    (hnc : (scR P s B bmin (bmin + 1) cell1 cell2).numcells < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 (bmin + 1)) (hdi : d.regs.rdi.toBitVec = P.pB)
    (h12 : d.regs.r12.toBitVec = P.pl) (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3rb2Prog.toExecutable)
      (B2Post t P s fr d cell1 cell2 nx C B bmin (bA 94 + -5280)) ⟨d, bA 6⟩ := by
  have hn := hF.nlt
  have hnM := hF.nM
  have hcnt2 : ∀ j, cell1 ≤ j → j ≤ cell2 → C j = bmin ∨ C j = bmin + 1 := by
    intro j h1 h2
    obtain ⟨a, b, c⟩ := hM.win j h1 h2
    omega
  have hlev := hF.levlt
  generalize hsz : cell2 + 1 - cell1 = size at hBe
  have hsz' : cell2 + 1 - cell1 = size := hsz
  -- the pure facts of the split branch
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
    split_pure P s C B bmin (bmin + 1) cell1 cell2 nx hI hn hlev hc12 hc2 hnx
      hM hC hB (by omega) hbn
  obtain ⟨hcs1, hcs2⟩ := csum_two C cell1 bmin size (fun x hx => hcnt2 (cell1 + x) (by omega) (by omega))
  have hh0 := ncHist_nonneg C cell1 size (bmin + 1)
  obtain ⟨nb, hnbd⟩ : ∃ nb : Nat, ncHist C cell1 size (bmin + 1) = nb := ⟨_, (Int.toNat_of_nonneg hh0).symm⟩
  have hnbs : nb ≤ size := by have := ncHist_nonneg C cell1 size bmin; omega
  have hcsN : (csum C cell1 size).toNat = bmin * size + nb := by
    rw [hcs1, hnbd]; omega
  have hTB : b2T s.bucket bmin nb size = B := by
    rw [hBe, ← tally_two_eq C s.bucket cell1 bmin size
      (fun x hx => hcnt2 (cell1 + x) (by omega) (by omega)), b2T, hcs1, hnbd]
    congr 2 <;> push_cast <;> omega
  have hcntB : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ C j ∧ C j ≤ P.n + 1 := by
    intro j h1 h2; rcases hcnt2 j h1 h2 with e | e <;> rw [e] <;> omega
  have hS62 : bmin * size + nb < 2 ^ 62 := by
    have : bmin * size ≤ (P.n + 1) * P.n := Nat.mul_le_mul (by omega) (by omega)
    have : (P.n + 1) * P.n ≤ 1073741824 * 1073741824 := Nat.mul_le_mul (by omega) (by omega)
    omega
  -- `xorl %eax, %eax; movq %r8, %rcx`
  sym =>
  kstep 2
  tactic =>
  rename_i x1 _
  have hx1 : x1 = 0#32 := by simp (config := { zetaDelta := true }) only [x1]; exact BitVec.xor_self
  clear_value x1
  subst hx1
  refine eventually_trans _ _ _ _ (b2_sum_loop P { s with count := C } (ncFr fr cell1 nx) cell1 cell2 hn hc2
    hcntB
    size cell1 _ (by omega) (Nat.le_refl _) (by omega) ha.mem h8 (by simp [csum]) h9 h14) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hdm1, hro1, hdf1, hk1, hax1⟩
  simp only at hpc1 hdm1 hro1 hdf1 hk1 hax1
  subst hpc1
  rw [hsz', hcsN] at hax1
  refine eventually_trans _ _ _ _ (b2_tally P { s with count := C } (ncFr fr cell1 nx) d1 cell1 cell2 bmin
    (bmin * size + nb) nb (hdm1 ▸ ha.mem) hn (by omega) hc2 (by omega) hS62 (by rw [hsz']) (by rw [hsz']; exact hnbs) hax1
    (hk1.v .r8 (by simp) h8) (hk1.v .r9 (by simp) h9) (hk1.v .r10 (by simp) h10)
    (hk1.v .r11 (by simp) h11) (hk1.v .rdi (by simp) hdi)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hm2, hro2, hdf2, hk2⟩
  simp only at hpc2 hm2 hro2 hdf2 hk2
  subst hpc2
  rw [hsz', hTB] at hm2
  have k2' : RegK [.rax, .rcx, .rdx] d d2 :=
    RegK.trans (RegK.trans (l := [.rax, .rcx, .rdx]) (by regk) hk1) hk2
  have k2 : RegK b2Regs d d2 := k2'.mono (by simp)
  have hro2' : d2.rom = d.rom := by rw [hro2, hro1]
  have hdf2' : d2.df = d.df := by rw [hdf2, hdf1]
  -- the group loop (`nc_grp_loop`'s copy)
  refine b2_groups P _ _ d2 _ hm2 (k2'.v .rsp (by simp) ha.rsp) ?_
  intro e1 hroe1 hdfe1 hre1 hme1
  have ke1 : RegK [.rax, .rcx, .rdx] d e1 := fun r hr => by rw [← k2' r hr]; simp only [Reg64s.get64, hre1]
  have hfix1 : FrFix t P (setF (ncFr fr cell1 nx) .maxcell (-1)) := ha.fix.set .maxcell rfl _
  have hG0 : GrpM P { s with count := C, bucket := B } cell1 cell2 (bmin + 1) bmin (sc0 s B cell1)
      (setF (ncFr fr cell1 nx) .maxcell (-1)) e1 := by
    refine ⟨hme1, ke1.v .rsp (by simp) ha.rsp, ?_, ?_, ?_, by simp [setF, sc0], by simp [setF, ncFr],
      hfix1.pnc, hfix1.ptn, hfix1.lev, ?_, ke1.v .r9 (by simp) h9, ke1.v .r10 (by simp) h10,
      ke1.v .r11 (by simp) h11, ke1.v .rdi (by simp) hdi⟩
    · simp [setF, ncFr, sc0]; exact hl.lc
    · simp [setF, ncFr, sc0]; exact hl.hint
    · simp [setF, ncFr, sc0]; exact hl.maxpos
    · simp only [sc0, Int.toNat_natCast]; exact ke1.v .r8 (by simp) h8
  refine b2_grp_loop P { s with count := C, bucket := B } C cell1 cell2 bmin (bmin + 1) _ hn hnM hlev
    (Nat.le_of_lt hc12) hc2 hbn (bmin + 1 + 1 - bmin) bmin (sc0 s B cell1) _ e1 rfl (Nat.le_refl _)
    (by omega) hG0 hSI0 hI.nc hnc ?_
  intro fr3 d3 hG3 hK3 hreg3 hro3 hdf3
  have k3 : RegK b2Regs d d3 := (ke1.mono (by simp)).trans (hreg3.mono (by simp))
  have hfix3 : FrFix t P fr3 := FrFix.ofK hfix1 hK3 (by simp [SF.var])
  -- the two positions after the scan
  have hbpos : ∀ v, bmin ≤ v → v ≤ bmin + 1 →
      0 ≤ (scR P s B bmin (bmin + 1) cell1 cell2).bucket v ∧
        (scR P s B bmin (bmin + 1) cell1 cell2).bucket v ≤ cell2 + 1 := by
    intro v h1 h2
    by_cases hN0 : 0 < N C cell1 cell2 v
    · have := hSI.start v h1 (by omega) hN0; omega
    · have hz : (scR P s B bmin (bmin + 1) cell1 cell2).bucket v = 0 :=
        scan_zero P.level cell1 cell2 v _ _ _ (by simp only [sc0]; rw [hM.mult v h1 h2]; simp; omega)
      rw [hz]; omega
  obtain ⟨pa, hpa⟩ : ∃ pa : Nat, (scR P s B bmin (bmin + 1) cell1 cell2).bucket bmin = pa :=
    ⟨_, (Int.toNat_of_nonneg (hbpos bmin (Nat.le_refl _) (by omega)).1).symm⟩
  obtain ⟨pb, hpb⟩ : ∃ pb : Nat, (scR P s B bmin (bmin + 1) cell1 cell2).bucket (bmin + 1) = pb :=
    ⟨_, (Int.toNat_of_nonneg (hbpos (bmin + 1) (by omega) (Nat.le_refl _)).1).symm⟩
  have hpaL := (hbpos bmin (Nat.le_refl _) (by omega)).2
  have hpbL := (hbpos (bmin + 1) (by omega) (Nat.le_refl _)).2
  rw [hpa] at hpaL
  rw [hpb] at hpbL
  refine b2_grouped P _ fr3 d3 cell1 bmin pa pb _ hG3.mem hG3.rsp hG3.cell1 hfix3.wp (by omega) hn hpa hpb
    (by omega) (by omega) hG3.r11 hG3.rdi ?_
  intro d4 hro4 hdf4 hm4 hreg4 h104 hsi4 h84 h114 hdi4
  have k4 : RegK b2Regs d d4 := k3.trans (hreg4.mono (by simp))
  have hb2B : b2B (scR P s B bmin (bmin + 1) cell1 cell2).bucket bmin pa pb =
      (scR P s B bmin (bmin + 1) cell1 cell2).bucket := by
    funext j; simp only [b2B, upd]
    by_cases e1 : j = bmin + 1
    · subst e1; rw [if_pos rfl, hpb]
    · rw [if_neg e1]
      by_cases e0 : j = bmin
      · subst e0; rw [if_pos rfl, hpa]
      · rw [if_neg e0]
  have hPI0 : PlaceInv P.n C cell1 cell2 bmin (bmin + 1) (scR P s B bmin (bmin + 1) cell1 cell2).bucket cell1
      (b2B (scR P s B bmin (bmin + 1) cell1 cell2).bucket bmin pa pb) s.workperm := by
    rw [hb2B]; exact PlaceInv.init _ _
  refine b2_place_loop P (scS { s with count := C, bucket := B } (scR P s B bmin (bmin + 1) cell1 cell2))
    fr3 cell1 cell2 bmin (scR P s B bmin (bmin + 1) cell1 cell2).bucket _ hn hc2 (by omega) hcnt2
    (fun v h1 h2 h3 => hSI.start v h1 (by omega) h3) hI.lab size cell1 pa pb s.workperm d4
    (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) (hm4 ▸ hG3.mem) hPI0 h104
    (k4.v .r9 (by simp) h9) h84 hdi4 h114 hsi4 (k4.v .r12 (by simp) h12) (k4.v .r14 (by simp) h14) ?_
  intro d5 pa' pb' W' hpl hro5 hdf5 hreg5 hm5 hPI5 hdi5 h115
  have k5 : RegK b2Regs d d5 := k4.trans (hreg5.mono (by simp))
  have hpl' : place2 C s.lab bmin size cell1 pa pb s.workperm = ((pa' : Int), (pb' : Int), W') := hpl
  have hle := place2_le C s.lab bmin size cell1 pa pb s.workperm
  rw [hpl'] at hle
  simp only at hle
  have hsn : size ≤ P.n := by omega
  refine eventually_weaken _ _ _ _ ?_ (b2_pend P { (scS { s with count := C, bucket := B }
    (scR P s B bmin (bmin + 1) cell1 cell2)) with workperm := W' } fr3 d5 bmin pa' pb' hm5
    (k5.v .rsp (by simp) ha.rsp) hfix3.bucket (by omega) hn (by omega) (by omega)
    (hreg5.v .r8 (by simp) h84) hdi5 h115)
  rintro st ⟨hpc, hm6, hro6, hdf6, hreg6⟩
  have hpl2 := place_two_eq_model C s.lab bmin size cell1 (scR P s B bmin (bmin + 1) cell1 cell2).bucket
    s.workperm (fun j h1 h2 => hcnt2 j h1 (by omega))
  rw [hpa, hpb, hpl'] at hpl2
  have e : plR P s C B bmin (bmin + 1) cell1 cell2 =
      (upd (upd (scR P s B bmin (bmin + 1) cell1 cell2).bucket bmin (pa' : Int)) (bmin + 1) (pb' : Int), W') := by
    unfold plR; rw [hsz']; exact hpl2
  refine ⟨hpc, fr3, ?_, k5.trans (hreg6.mono (by simp)), ?_, ?_,
    hreg6.v .rsi (by simp) (hreg5.v .rsi (by simp) hsi4), hfix3, hK3, hG3.cell1, hG3.lc, hG3.hint,
    hG3.maxpos⟩
  · rw [e]; exact hm6
  · rw [hro6, hro5, hro4, hro3, hroe1, hro2']
  · rw [hdf6, hdf5, hdf4, hdf3, hdfe1, hdf2']

end Track3.Refine.Nc
