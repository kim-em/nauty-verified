import Track4.Fn.T3Refine.NcSplitBase
import Track4.Fn.T3Refine.NcCountLib

/-!
# The placement and copy loops of a split cell (K5)

`.Ln_copy` (449): `for (i = cell1; i <= cell2; ++i) lab[i] = workperm[i];` (P1's `copy`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)


variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
/-- One round of `.Ln_copy` (449): exit to `.Ln_copied` (456) or one element copied. -/
theorem nc_copy_step (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i cell2 : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hnlt : P.n < 1073741824) (hi : i ≤ cell2 + 1) (hc2 : cell2 < P.n)
    (hwp : i ≤ cell2 → I32 (s.workperm i))
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hrsi : d.regs.rsi.toBitVec = P.pW) (hr12 : d.regs.r12.toBitVec = P.pl)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .r10] d d' →
      (cell2 < i → d'.dmem = d.dmem ∧ d'.regs.r10.toBitVec = BitVec.ofNat 64 i →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 456⟩) ∧
      (i ≤ cell2 → (d'.dmem =⋆ Body P { s with lab := upd s.lab i (s.workperm i) } fr) →
        d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 449⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 449⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := t3Prog) _ _ fun st hst => ?_
  have hc : (!st.zf && (st.sf == st.of)) = decide (cell2 < i) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr10, hr9]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases h : cell2 < i
  · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
    refine (hk'.out _ ?_ ?_ ?_).1 h ⟨rfl, hr10⟩
    · rfl
    · rfl
    · regk
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    have hin : i < P.n := by omega
    obtain ⟨Fw, hFw⟩ := wp_load hm hin
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFw ?_
      tsimp
      rw [hrsi, hr10, idx_addrK 4 i (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 32 4 rfl]
    obtain ⟨Fl, hFl⟩ := lab_load hm hin
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFl ?_
      tsimp
      rw [hr12, hr10, idx_addrK 4 i (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm1
    have hm1 : dm1 =⋆ Body P { s with lab := upd s.lab i (s.workperm i) } fr := by
      rw [← hdm, v32_rt (hwp (by omega))]
      tsimp
      rw [hr12, hr10, idx_addrK 4 i (by omega)]
      exact lab_store hm hin _
    clear hdm
    sym =>
    kstep 2
    tactic =>
    rename_i v10 st10
    have hv : v10 = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr10]
      apply BitVec.eq_of_toNat_eq
      have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
      omega
    clear_value v10 st10
    subst hv
    refine (hk'.out _ ?_ ?_ ?_).2 (by omega) hm1 rfl
    · rfl
    · rfl
    · regk

/-- **The copy loop** from 449 at `i` to `.Ln_copied` (456). -/
theorem nc_copy_loop (P : TP) (s : St) (fr : SF → Int) (cell2 : Nat) (Q : MachineState → Prop)
    (hnlt : P.n < 1073741824) (hc2 : cell2 < P.n) :
    ∀ k i (lab : Nat → Int) (d : MachineData), cell2 + 1 - i = k → i ≤ cell2 + 1 →
      (d.dmem =⋆ Body P { s with lab } fr) → (∀ j, i ≤ j → j ≤ cell2 → I32 (s.workperm j)) →
      d.regs.r10.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.rsi.toBitVec = P.pW → d.regs.r12.toBitVec = P.pl →
      (∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .r10] d d' →
        (d'.dmem =⋆ Body P { s with lab := copy s.workperm k i lab } fr) →
        d'.regs.r10.toBitVec = BitVec.ofNat 64 (cell2 + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 456⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 449⟩
  | 0, i, lab, d, hk0, hi, hm, hwp, h10, h9, hsi, h12, hk => by
    refine nc_copy_step P { s with lab } fr d i cell2 Q hm hnlt hi hc2 (fun h => hwp i (Nat.le_refl _) h) h10 h9 hsi h12 ?_
    intro d' hro hdf hreg
    refine ⟨fun _ ⟨hdm, h10'⟩ => ?_, fun h => absurd h (by omega)⟩
    have : i = cell2 + 1 := by omega
    subst this
    exact hk d' hro hdf hreg (hdm ▸ hm) h10'
  | k + 1, i, lab, d, hk0, hi, hm, hwp, h10, h9, hsi, h12, hk => by
    have hk' := Wrap.mk hk
    clear hk
    refine nc_copy_step P { s with lab } fr d i cell2 Q hm hnlt hi hc2 (fun h => hwp i (Nat.le_refl _) h)
      h10 h9 hsi h12 ?_
    intro d1 hro1 hdf1 hreg1
    refine ⟨fun h => absurd h (by omega), fun _ hm1 h101 => ?_⟩
    refine nc_copy_loop P s fr cell2 Q hnlt hc2 k (i + 1) (upd lab i (s.workperm i)) d1 (by omega)
      (by omega) hm1 (fun j h1 h2 => hwp j (by omega) h2) h101 (hreg1.v .r9 (by simp) h9)
      (hreg1.v .rsi (by simp) hsi) (hreg1.v .r12 (by simp) h12) ?_
    intro d' hro hdf hreg hm' h10'
    exact hk'.out d' (hro.trans hro1) (hdf.trans hdf1) (RegK.trans hreg1 hreg) hm' h10'

set_option maxHeartbeats 4000000 in
/-- One round of `.Ln_place` (436): exit to `.Ln_placed` (447), or
`workperm[bucket[count[i]]++] = lab[i]`. -/
theorem nc_place_step (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i cell2 c p : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hnlt : P.n < 1073741824) (hi : i ≤ cell2 + 1) (hc2 : cell2 < P.n)
    (hc : i ≤ cell2 → s.count i = (c : Int)) (hcn : i ≤ cell2 → c < P.n + 2)
    (hp : i ≤ cell2 → s.bucket c = (p : Int)) (hpn : i ≤ cell2 → p < P.n)
    (hl : i ≤ cell2 → I32 (s.lab i))
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hrsi : d.regs.rsi.toBitVec = P.pW) (hr12 : d.regs.r12.toBitVec = P.pl)
    (hr14 : d.regs.r14.toBitVec = P.pcnt) (hrdi : d.regs.rdi.toBitVec = P.pB)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .rcx, .rdx, .r10] d d' →
      (cell2 < i → d'.dmem = d.dmem → d'.regs.r10.toBitVec = BitVec.ofNat 64 i →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 447⟩) ∧
      (i ≤ cell2 → (d'.dmem =⋆ Body P { s with bucket := upd s.bucket c ((p : Int) + 1),
          workperm := upd s.workperm p (s.lab i) } fr) →
        d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 436⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 436⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := t3Prog) _ _ fun st hst => ?_
  have hcd : (!st.zf && (st.sf == st.of)) = decide (cell2 < i) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr10, hr9]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hcd]
  by_cases h : cell2 < i
  · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
    refine (hk'.out _ ?_ ?_ ?_).1 h rfl hr10
    · rfl
    · rfl
    · regk
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    have hin : i < P.n := by omega
    have hle : i ≤ cell2 := by omega
    have hc' := hc hle
    have hcn' := hcn hle
    have hp' := hp hle
    have hpn' := hpn hle
    obtain ⟨Fc, hFc⟩ := count_load hm hin
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFc ?_
      tsimp
      rw [hr14, hr10, idx_addrK 4 i (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      nc_sx _ (show I32 (s.count i) by rw [hc']; constructor <;> omega), hc', BitVec.ofInt_natCast]
    obtain ⟨Fb, hFb⟩ := bucket_load hm hcn'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFb ?_
      tsimp
      rw [hrdi, idx_addrK 4 c (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      nc_sx _ (show I32 (s.bucket c) by rw [hp']; constructor <;> omega), hp', BitVec.ofInt_natCast]
    sym =>
    kstep 1
    tactic =>
    sorry

end Track3.Refine.Nc
