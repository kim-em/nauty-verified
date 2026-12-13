import Track4.Fn.T3Refine.NcSplitBase
import Track4.Fn.T3Refine.NcCountLib
import Track4.Fn.T3Refine.NcSplitPure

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
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 462⟩) ∧
      (i ≤ cell2 → (d'.dmem =⋆ Body P { s with lab := upd s.lab i (s.workperm i) } fr) →
        d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 455⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 455⟩ := by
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
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 462⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 455⟩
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

theorem i32_nat {c : Nat} (h : c < 2147483648) : I32 (c : Int) :=
  ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), Int.ofNat_lt.mpr h⟩

theorem sxb {c : Nat} (h : c < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (c : Int)))) = BitVec.ofNat 64 c := by
  rw [nc_sx _ (i32_nat h), BitVec.ofInt_natCast]

theorem sw_inc {p : Nat} (h : p + 1 < 2147483648) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 p + BitVec.ofInt 64 (Int64.toInt 1))).toInt = (p : Int) + 1 := by
  have e : BitVec.setWidth 32 (BitVec.ofNat 64 p + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (p + 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofInt 64 (Int64.toInt 1)).toNat = 1 := rfl
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, h1]
    omega
  rw [e, toInt_ofNat32 (by omega)]
  rfl

/-- The state after one placement. -/
def plS (s : St) (i c p : Nat) : St := { s with bucket := upd s.bucket c ((p : Int) + 1), workperm := upd s.workperm p (s.lab i) }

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
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 453⟩) ∧
      (i ≤ cell2 → (d'.dmem =⋆ Body P (plS s i c p) fr) →
        d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 442⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 442⟩ := by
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
      nc_sx (s.count i) (by rw [hc']; exact i32_nat (by omega)), hc', BitVec.ofInt_natCast]
    obtain ⟨Fb, hFb⟩ := bucket_load hm hcn'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFb ?_
      tsimp
      rw [hrdi, nc_sx (c : Int) (i32_nat (by omega)), BitVec.ofInt_natCast, idx_addrK 4 c (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      nc_sx (s.bucket c) (by rw [hp']; exact i32_nat (by omega)), hp', BitVec.ofInt_natCast]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFb ?_
      tsimp
      rw [hrdi, sxb (by omega), idx_addrK 4 c (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm1
    have hm1 : dm1 =⋆ Body P { s with bucket := upd s.bucket c ((p : Int) + 1) } fr := by
      rw [← hdm]
      tsimp
      rw [hrdi, sxb (by omega), idx_addrK 4 c (by omega), sxb (by omega), sw_inc (by omega)]
      exact bucket_store hm hcn' _
    clear hdm
    simp only [sxb (show c < 2147483648 by omega), sxb (show p < 2147483648 by omega)]
    obtain ⟨Fl, hFl⟩ := lab_load hm1 hin
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFl ?_
      tsimp
      rw [hr12, hr10, idx_addrK 4 i (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 32 4 rfl]
    obtain ⟨Fw, hFw⟩ := wp_load hm1 (show p < P.n by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFw ?_
      tsimp
      rw [hrsi, idx_addrK 4 p (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm2
    have hm2 : dm2 =⋆ Body P (plS s i c p) fr := by
      rw [← hdm, v32_rt (hl hle)]
      tsimp
      rw [hrsi, idx_addrK 4 p (by omega)]
      exact wp_store hm1 (show p < P.n by omega) _
    clear hdm
    sym =>
    kstep 2
    tactic =>
    rename_i v10 st10
    have hv : v10 = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr10]
      exact inc64 i (by omega)
    clear_value v10 st10
    subst hv
    refine (hk'.out _ ?_ ?_ ?_).2 hle hm2 rfl
    · rfl
    · rfl
    · regk

/-- The state during the placement. -/
def plSt (s : St) (B W : Nat → Int) : St := { s with bucket := B, workperm := W }

set_option maxHeartbeats 4000000 in
/-- **The placement loop** from 436 at `i` to `.Ln_placed` (447), under track 2's `PlaceInv`. -/
theorem nc_place_loop (P : TP) (s : St) (fr : SF → Int) (cell1 cell2 bmin bmax : Nat)
    (S0 : Nat → Int) (Q : MachineState → Prop)
    (hnlt : P.n < 1073741824) (hc2 : cell2 < P.n) (hbmax : bmax ≤ P.n + 1)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ s.count j ∧ bmin ≤ (s.count j).toNat ∧
      (s.count j).toNat ≤ bmax)
    (hS : ∀ v, bmin ≤ v → v ≤ bmax → 0 < N s.count cell1 cell2 v →
      (cell1 : Int) ≤ S0 v ∧ S0 v + N s.count cell1 cell2 v ≤ cell2 + 1)
    (hlab : ∀ j < P.n, 0 ≤ s.lab j ∧ s.lab j < P.n) :
    ∀ k i (B W : Nat → Int) (d : MachineData), cell2 + 1 - i = k → cell1 ≤ i → i ≤ cell2 + 1 →
      (d.dmem =⋆ Body P (plSt s B W) fr) → PlaceInv P.n s.count cell1 cell2 bmin bmax S0 i B W →
      d.regs.r10.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.rsi.toBitVec = P.pW → d.regs.r12.toBitVec = P.pl →
      d.regs.r14.toBitVec = P.pcnt → d.regs.rdi.toBitVec = P.pB →
      (∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .rcx, .rdx, .r10] d d' →
        (d'.dmem =⋆ Body P (plSt s (place s.count s.lab k i B W).1
          (place s.count s.lab k i B W).2) fr) →
        PlaceInv P.n s.count cell1 cell2 bmin bmax S0 (cell2 + 1) (place s.count s.lab k i B W).1
          (place s.count s.lab k i B W).2 →
        d'.regs.r10.toBitVec = BitVec.ofNat 64 (cell2 + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 453⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 442⟩
  | 0, i, B, W, d, hk0, hlo, hi, hm, hI, h10, h9, hsi, h12, h14, hdi, hk => by
    refine nc_place_step P (plSt s B W) fr d i cell2 0 0 Q hm hnlt hi hc2 (fun h => absurd h (by omega))
      (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
      (fun h => absurd h (by omega)) h10 h9 hsi h12 h14 hdi ?_
    intro d' hro hdf hreg
    refine ⟨fun _ hdm h10' => ?_, fun h => absurd h (by omega)⟩
    have : i = cell2 + 1 := by omega
    subst this
    exact hk d' hro hdf hreg (hdm ▸ hm) hI h10'
  | k + 1, i, B, W, d, hk0, hlo, hi, hm, hI, h10, h9, hsi, h12, h14, hdi, hk => by
    have hk' := Wrap.mk hk
    clear hk
    have hle : i ≤ cell2 := by omega
    obtain ⟨hc0, hc1, hc2'⟩ := hcnt i hlo hle
    obtain ⟨hp1, hp2, hI'⟩ := hI.step s.lab hlo hle (fun j h1 h2 => (hcnt j h1 h2).2) hS
      (hlab i (by omega))
    generalize hcd : (s.count i).toNat = c at hp1 hp2 hI' hc1 hc2'
    have hcv : s.count i = (c : Int) := by omega
    obtain ⟨p, hpv⟩ : ∃ p : Nat, B c = (p : Int) := ⟨(B c).toNat, by omega⟩
    refine nc_place_step P (plSt s B W) fr d i cell2 c p Q hm hnlt hi hc2 (fun _ => hcv)
      (fun _ => by omega) (fun _ => hpv) (fun _ => by omega)
      (fun _ => show I32 (s.lab i) from ⟨Int.le_trans (by decide) (hlab i (by omega)).1,
        Int.lt_trans (hlab i (by omega)).2 (i32_nat (show P.n < 2147483648 by omega)).2⟩)
      h10 h9 hsi h12 h14 hdi ?_
    intro d1 hro1 hdf1 hreg1
    refine ⟨fun h => absurd h (by omega), fun _ hm1 h101 => ?_⟩
    have e : place s.count s.lab (k + 1) i B W =
        place s.count s.lab k (i + 1) (upd B c ((p : Int) + 1)) (upd W p (s.lab i)) := by
      simp only [place, hcd, hpv, Int.toNat_natCast]
    rw [hpv, Int.toNat_natCast] at hI'
    refine nc_place_loop P s fr cell1 cell2 bmin bmax S0 Q hnlt hc2 hbmax hcnt hS hlab k (i + 1)
      _ _ d1 (by omega) (by omega) (by omega) hm1 hI' (h101) (hreg1.v .r9 (by simp) h9)
      (hreg1.v .rsi (by simp) hsi) (hreg1.v .r12 (by simp) h12) (hreg1.v .r14 (by simp) h14)
      (hreg1.v .rdi (by simp) hdi) ?_
    intro d' hro hdf hreg hm' hI2 h10'
    rw [e] at hk'
    exact hk'.out d' (hro.trans hro1) (hdf.trans hdf1) (RegK.trans hreg1 hreg) hm' hI2 h10'

set_option maxHeartbeats 4000000 in
/-- `.Ln_grouped` (433) to `.Ln_place` (436): `r10 = S_CELL1`, `rsi = S_WP`. -/
theorem nc_grouped (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hcl : fr .cell1 = (cell1 : Int)) (hwp : fr .wp = P.pW.toInt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.rsi, .r10] d d' → d'.regs.r10.toBitVec = BitVec.ofNat 64 cell1 →
      d'.regs.rsi.toBitVec = P.pW →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 442⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 439⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .cell1) ?_
    tsimp; exact slot_eq hrsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hcl]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .wp) ?_
    tsimp; exact slot_eq hrsp .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hwp]
  refine hk'.out _ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · regk
  · exact BitVec.ofInt_natCast _ _
  · exact BitVec.ofInt_toInt

set_option maxHeartbeats 4000000 in
/-- `.Ln_placed` (447) to `.Ln_copy` (449): `r10 = S_CELL1`. -/
theorem nc_placed (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hcl : fr .cell1 = (cell1 : Int))
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.r10] d d' → d'.regs.r10.toBitVec = BitVec.ofNat 64 cell1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 455⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 453⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .cell1) ?_
    tsimp; exact slot_eq hrsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hcl]
  refine hk'.out _ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · regk
  · exact BitVec.ofInt_natCast _ _

end Track3.Refine.Nc
