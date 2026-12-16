import Track4.Fn.T3Refine.NcRelinkAct
import Track4.Fn.T3Refine.NcELib

/-!
# `.Ln_tail` and the fragment relink (K8): 476 to `.Ln_cell` (300)

476 `.Ln_tail`: `count[cell1] = next`, `prev = cell1`, `rsi = ptn`, `edx = level`, `c1 = cell1`;
483 `.Ln_sub` (head: `c1 > cell2` exits to 503); 487 `.Ln_subscan` (`c2 = cellEnd`); 492
`.Ln_subcell` (`c1 ≠ c2 ∧ c1 ≠ cell1`: `count[c1] = next; count[prev] = c1; prev = c1`);
500 (`c1 = c2 + 1`); 503 `.Ln_subdone` (`cell1 = next`, to 300). P1's `relink`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false

theorem lea_d1 (c : Nat) (h : c + 1 < 2 ^ 64) :
    BitVec.ofNat 64 c + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 64 (Int64.toInt 1)).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  omega

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The sub-cell scan's entry test (493): to `.Ln_subcell` (499), or `++rcx` and on to the
bottom test (497). -/
theorem nc_sub_step (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (j : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hj : j < P.n) (hn : P.n < 1073741824)
    (hlev : P.level < 2147483648) (hpI : I32 (S.ptn j))
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j) (hsi : d.regs.rsi.toBitVec = P.pp)
    (hdx : d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.rcx] d d' →
      (S.ptn j ≤ P.level → d'.regs.rcx.toBitVec = BitVec.ofNat 64 j →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 545⟩) ∧
      (P.level < S.ptn j → d'.regs.rcx.toBitVec = BitVec.ofNat 64 (j + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 543⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 539⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F, hF⟩ := ptn_load hm hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hsi, hcx, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hle : ((st.sf != st.of) || st.zf) = decide (S.ptn j ≤ P.level) := by
    have := cond_le32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (S.ptn j)))) (BitVec.ofNat 32 P.level)
    rw [nc_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hdx, nc_toInt32 _ hpI,
      toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : S.ptn j ≤ P.level
  · simp only [hle, decide_eq_true hp, ↓reduceIte, Kraken.Effects.All]
    refine (hk'.out _ ?_ ?_ ?_ ?_).1 hp hcx
    · rfl
    · rfl
    · rfl
    · regk
  · simp only [hle, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (j + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hcx]
      exact nc_succ j
    clear_value w; subst hw
    refine (hk'.out _ ?_ ?_ ?_ ?_).2 (by omega) ?_
    · rfl
    · rfl
    · rfl
    · regk
    · rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The sub-cell scan's bottom test (497): `level < ptn[j]` loops (`.Ln_subscan`, `++rcx`, back
to 497); otherwise it falls through to `.Ln_subcell` (499). -/
theorem nc_sub_bot (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (j : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hj : j < P.n) (hn : P.n < 1073741824)
    (hlev : P.level < 2147483648) (hpI : I32 (S.ptn j))
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j) (hsi : d.regs.rsi.toBitVec = P.pp)
    (hdx : d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.rcx] d d' →
      (S.ptn j ≤ P.level → d'.regs.rcx.toBitVec = BitVec.ofNat 64 j →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 545⟩) ∧
      (P.level < S.ptn j → d'.regs.rcx.toBitVec = BitVec.ofNat 64 (j + 1) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 543⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 543⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F, hF⟩ := ptn_load hm hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hsi, hcx, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hle : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < S.ptn j) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (S.ptn j)))) (BitVec.ofNat 32 P.level)
    rw [nc_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hdx, nc_toInt32 _ hpI,
      toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < S.ptn j
  · simp only [hle, decide_eq_true hp, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (j + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hcx]
      exact nc_succ j
    clear_value w; subst hw
    refine (hk'.out _ ?_ ?_ ?_ ?_).2 hp ?_
    · rfl
    · rfl
    · rfl
    · regk
    · rfl
  · simp only [hle, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine (hk'.out _ ?_ ?_ ?_ ?_).1 (Int.not_lt.mp hp) hcx
    · rfl
    · rfl
    · rfl
    · regk

/-- The bottom-tested `.Ln_subscan` loop (497) to 499: `rcx = cellEnd ptn level k j`. -/
theorem nc_sub_scan_bot (P : TP) (S : St) (fr : SF → Int) (Q : MachineState → Prop)
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hpI : ∀ i < P.n, I32 (S.ptn i)) (hlast : S.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), P.n - j = k → j < P.n → (d.dmem =⋆ Body P S fr) →
      d.regs.rcx.toBitVec = BitVec.ofNat 64 j → d.regs.rsi.toBitVec = P.pp →
      d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level →
      (∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
        RegK [.rcx] d d' →
        d'.regs.rcx.toBitVec = BitVec.ofNat 64 (cellEnd S.ptn P.level k j) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 545⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 543⟩ := by
  intro k
  induction k with
  | zero => intro j d hk hj; omega
  | succ k ih =>
    intro j d hk hj hm hcx hsi hdx hK
    have hK' := Wrap.mk hK
    clear hK
    refine nc_sub_bot P S fr d j Q hm hj hn hlev (hpI j hj) hcx hsi hdx ?_
    intro d1 hro1 hdf1 hm1 hreg1
    refine ⟨fun hp h1 => ?_, fun hp h1 => ?_⟩
    · refine hK'.out d1 hro1 hdf1 hm1 hreg1 ?_
      rw [h1, cellEnd, if_neg (by omega)]
    · have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
      refine ih (j + 1) d1 (by omega) hj1 (hm1 ▸ hm) h1 (hreg1.v .rsi (by simp) hsi) ?_ ?_
      · have := hreg1 .rdx (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hdx
      intro d' hro hdf hm' hreg h'
      refine hK'.out d' (hro.trans hro1) (hdf.trans hdf1) (hm'.trans hm1) (hreg1.trans hreg) ?_
      rw [h', cellEnd, if_pos (by omega)]

/-- **The sub-cell scan** (entry test 493, then `.Ln_subscan`) to 499: `rcx = cellEnd ptn level k j`. -/
theorem nc_sub_scan (P : TP) (S : St) (fr : SF → Int) (Q : MachineState → Prop)
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hpI : ∀ i < P.n, I32 (S.ptn i)) (hlast : S.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), P.n - j = k → j < P.n → (d.dmem =⋆ Body P S fr) →
      d.regs.rcx.toBitVec = BitVec.ofNat 64 j → d.regs.rsi.toBitVec = P.pp →
      d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level →
      (∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
        RegK [.rcx] d d' →
        d'.regs.rcx.toBitVec = BitVec.ofNat 64 (cellEnd S.ptn P.level k j) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 545⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 539⟩ := by
  intro k
  cases k with
  | zero => intro j d hk hj; omega
  | succ k =>
    intro j d hk hj hm hcx hsi hdx hK
    have hK' := Wrap.mk hK
    clear hK
    refine nc_sub_step P S fr d j Q hm hj hn hlev (hpI j hj) hcx hsi hdx ?_
    intro d1 hro1 hdf1 hm1 hreg1
    refine ⟨fun hp h1 => ?_, fun hp h1 => ?_⟩
    · refine hK'.out d1 hro1 hdf1 hm1 hreg1 ?_
      rw [h1, cellEnd, if_neg (by omega)]
    · have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
      refine nc_sub_scan_bot P S fr Q hn hlev hpI hlast k (j + 1) d1 (by omega) hj1 (hm1 ▸ hm) h1 (hreg1.v .rsi (by simp) hsi) ?_ ?_
      · have := hreg1 .rdx (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hdx
      intro d' hro hdf hm' hreg h'
      refine hK'.out d' (hro.trans hro1) (hdf.trans hdf1) (hm'.trans hm1) (hreg1.trans hreg) ?_
      rw [h', cellEnd, if_pos (by omega)]

set_option maxHeartbeats 4000000 in
/-- 500: `c1 = c2 + 1`, back to `.Ln_sub` (483). -/
theorem nc_subnext (P : TP) (d : MachineData) (c2 : Nat) (Q : MachineState → Prop)
    (hn : P.n < 1073741824) (hc2 : c2 < P.n) (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c2)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.rax] d d' → d'.regs.rax.toBitVec = BitVec.ofNat 64 (c2 + 1) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 535⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 554⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 2
  tactic =>
  refine hk'.out _ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · regk
  · tsimp
    rw [hcx]
    exact lea_d1 c2 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 497: `count[c1] = next; count[prev] = c1; prev = c1`, then 500. -/
theorem nc_link2 (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (c1 c2 prev : Nat)
    (nx : Int) (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hn : P.n < 1073741824) (hc1 : c1 < P.n) (hc2 : c2 < P.n)
    (hp : prev < P.n) (hnx : I32 nx)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c2) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c1)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 prev) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .r11] d d' →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 (c2 + 1) →
      (d'.dmem =⋆ Body P { S with count := upd (upd S.count c1 nx) prev c1 } fr) →
      d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 535⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 551⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F, hF⟩ := count_load hm hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [h14, hax, idx_addrK 4 c1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { S with count := upd S.count c1 nx } fr := by
    rw [← hdm]; tsimp
    rw [h14, hax, h10, idx_addrK 4 c1 (by omega), ← cellAddr, nc_low32 _ hnx]
    exact count_store hm hc1 nx
  clear hdm
  obtain ⟨F2, hF2⟩ := count_load hm1 hp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h11, idx_addrK 4 prev (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P { S with count := upd (upd S.count c1 nx) prev c1 } fr := by
    rw [← hdm]; tsimp
    rw [h14, h11, hax, idx_addrK 4 prev (by omega), ← cellAddr, nc_low32n (by omega)]
    exact count_store hm1 hp _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  refine nc_subnext P _ c2 Q hn hc2 hcx ?_
  intro d' h1 h2 h3 h4 h5
  refine hk'.out d' h1 h2 (RegK.trans (by regk) (h4.mono (by simp))) h5 (h3 ▸ hm2) ?_
  have := h4 .r11 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hax

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Ln_subcell`** (500) to `.Ln_sub` (490), CT3: a fragment `c1 ≠ c2` gets its end
(`count[c1+1] = c2`); if also `c1 ≠ cell1` it is linked (`count[c1] = next; count[prev] = c1;
prev = c1`); then `c1 = c2 + 1`. -/
theorem nc_subcellE (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (c1 c2 cell1 prev : Nat)
    (nx : Int) (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hn : P.n < 1073741824) (hc12 : c1 ≤ c2) (hc2 : c2 < P.n)
    (hcell1 : cell1 < P.n) (hp : prev < P.n) (hnx : I32 nx)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c2) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c1)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 prev) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .r11] d d' →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 (c2 + 1) →
      (c1 ≠ c2 → c1 ≠ cell1 →
        (d'.dmem =⋆ Body P { S with count := upd (upd (upd S.count (c1 + 1) c2) c1 nx) prev c1 } fr) →
        d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 535⟩) ∧
      (c1 ≠ c2 → c1 = cell1 →
        (d'.dmem =⋆ Body P { S with count := upd S.count (c1 + 1) c2 } fr) →
        d'.regs.r11.toBitVec = BitVec.ofNat 64 prev →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 535⟩) ∧
      (c1 = c2 → d'.dmem = d.dmem →
        d'.regs.r11.toBitVec = BitVec.ofNat 64 prev →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 535⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 545⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i v st
  have hz : st.zf = decide (c2 = c1) := by
    rw [← nc_zf (a := c2) (b := c1) (by omega) (by omega)]
    simp (config := {zetaDelta := true}) only [st, v, hcx, hax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases he : c2 = c1
  · simp only [hz, decide_eq_true he, ↓reduceIte, Kraken.Effects.All]
    refine nc_subnext P _ c2 Q hn hc2 hcx ?_
    intro d' h1 h2 h3 h4 h5
    refine (hk'.out d' h1 h2 (RegK.trans (by regk) (h4.mono (by simp))) h5).2.2 (by omega) h3 ?_
    have := h4 .r11 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact h11
  simp only [hz, decide_eq_false he, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  have hc1n : c1 + 1 < P.n := by omega
  obtain ⟨F, hF⟩ := count_load hm hc1n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [h14, hax, addr_4p4 _ c1 (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { S with count := upd S.count (c1 + 1) c2 } fr := by
    rw [← hdm]; tsimp
    rw [h14, hax, hcx, ← addr_4p4 _ c1 (by omega), nc_low32n (by omega)]
    exact count_store hm hc1n _
  clear hdm
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i v st
  have hz2 : st.zf = decide (c1 = cell1) := by
    rw [← nc_zf (a := c1) (b := cell1) (by omega) (by omega)]
    simp (config := {zetaDelta := true}) only [st, v, h8, hax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases he2 : c1 = cell1
  · simp only [hz2, decide_eq_true he2, ↓reduceIte, Kraken.Effects.All]
    refine nc_subnext P _ c2 Q hn hc2 hcx ?_
    intro d' h1 h2 h3 h4 h5
    refine (hk'.out d' h1 h2 (RegK.trans (by regk) (h4.mono (by simp))) h5).2.1 (Ne.symm he) he2
      (h3 ▸ hm1) ?_
    have := h4 .r11 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact h11
  simp only [hz2, decide_eq_false he2, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  refine nc_link2 P { S with count := upd S.count (c1 + 1) c2 } fr _ c1 c2 prev nx Q hm1 hn
    (by omega) hc2 hp hnx hcx hax h10 h11 h14 ?_
  intro d' h1 h2 h3 h4 h5 h6
  exact (hk'.out d' h1 h2 (RegK.trans (by regk) h3) h4).1 (Ne.symm he) he2 h5 h6

set_option maxHeartbeats 4000000 in
/-- **`.Ln_sub`** (483): `c1 > cell2` exits to 503, else `c2 = c1` and the scan (487). -/
theorem nc_sub_head (P : TP) (d : MachineData) (c1 cell2 : Nat) (Q : MachineState → Prop)
    (hn : P.n < 1073741824) (hc1 : c1 ≤ P.n) (hc2 : cell2 < P.n)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.rcx] d d' →
      (cell2 < c1 → Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 557⟩) ∧
      (c1 ≤ cell2 → d'.regs.rcx.toBitVec = BitVec.ofNat 64 c1 →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 539⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 535⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := t3Prog) _ _ fun st hst => ?_
  have hc : (!st.zf && (st.sf == st.of)) = decide (cell2 < c1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hax, h9]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases h : cell2 < c1
  · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
    refine (hk'.out _ ?_ ?_ ?_ ?_).1 h
    · rfl
    · rfl
    · rfl
    · regk
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    refine (hk'.out _ ?_ ?_ ?_ ?_).2 (by omega) ?_
    · rfl
    · rfl
    · rfl
    · regk
    · tsimp; exact hax

/-- `.Lm_r` (iteration 16, in `t3_m2`): the target of `.Ln_subdone`'s `jmp` (the `S_MODE` dispatcher). -/
noncomputable abbrev aLmr : Int64 := tA 560 + 7250

set_option maxHeartbeats 4000000 in
/-- **`.Ln_subdone`** (557): `cell1 = next`, to `.Lm_r` (iteration 16; was `.Ln_cell`). -/
theorem nc_subdone (P : TP) (d : MachineData) (Q : MachineState → Prop)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.r8] d d' → d'.regs.r8 = d.regs.r10 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', aLmr⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 557⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 2
  tactic =>
  refine hk'.out _ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · regk
  · rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Ln_tail`** (476) to `.Ln_sub` (483): `count[cell1] = next`, `prev = c1 = cell1`,
`rsi = ptn`, `edx = level`. -/
theorem nc_tail (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 : Nat) (nx : Int)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hn : P.n < 1073741824) (hc1 : cell1 < P.n) (hnx : I32 nx)
    (hnf : fr .next = nx) (hpf : fr .ptn = P.pp.toInt) (hlf : fr .lev = (P.level : Int))
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rax, .rdx, .rsi, .r10, .r11] d d' →
      (d'.dmem =⋆ Body P { S with count := upd S.count cell1 nx } fr) →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d'.regs.r10.toBitVec = BitVec.ofInt 64 nx →
      d'.regs.r11.toBitVec = BitVec.ofNat 64 cell1 → d'.regs.rsi.toBitVec = P.pp →
      d'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 535⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 528⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .next) ?_
    tsimp; exact slot_eq hrsp .next rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hnf]
  obtain ⟨F, hF⟩ := count_load hm hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { S with count := upd S.count cell1 nx } fr := by
    rw [← hdm]; tsimp
    rw [h14, h8, idx_addrK 4 cell1 (by omega), ← cellAddr, nc_low32 _ hnx]
    exact count_store hm hc1 nx
  clear hdm
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .ptn) ?_
    tsimp; exact slot_eq hrsp .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (nc_low4 (fr_load hm1 .lev)) ?_
    tsimp; exact slot_eq hrsp .lev rfl
  case h_len => exact nc_low4_len _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine hk'.out _ ?_ ?_ ?_ hm1 ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · regk
  · tsimp; exact h8
  · rfl
  · tsimp; exact h8
  · simp only [nc_ofInt8, hpf, BitVec.ofInt_toInt]
  · simp only [nc_low4_val, hlf, BitVec.setWidth_setWidth_of_le _ (by omega : 32 ≤ 64),
      BitVec.setWidth_eq, BitVec.ofInt_natCast]

/-- **The relink loop** from `.Ln_sub` (483) to `.Ln_subdone` (503): CT3's `relinkE`. -/
theorem nc_relink (P : TP) (S : St) (fr : SF → Int) (cell1 cell2 : Nat) (nx : Int)
    (Q : MachineState → Prop)
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n)
    (hnx : I32 nx) (hpI : ∀ i < P.n, I32 (S.ptn i)) (hlast : S.ptn (P.n - 1) ≤ P.level) :
    ∀ (k c1 prev : Nat) (C : Nat → Int) (d : MachineData), cell2 + 1 - c1 ≤ k → c1 ≤ P.n →
      prev < P.n → (d.dmem =⋆ Body P { S with count := C } fr) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 c1 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
      d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 → d.regs.r10.toBitVec = BitVec.ofInt 64 nx →
      d.regs.r11.toBitVec = BitVec.ofNat 64 prev → d.regs.rsi.toBitVec = P.pp →
      d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level →
      d.regs.r14.toBitVec = P.pcnt →
      (∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .rcx, .r11] d d' →
        (d'.dmem =⋆ Body P { S with count := (relinkE P.par S.ptn cell1 cell2 nx k c1 prev C).1 } fr) →
        d'.regs.r11.toBitVec = BitVec.ofNat 64 (relinkE P.par S.ptn cell1 cell2 nx k c1 prev C).2 →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 557⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 535⟩ := by
  intro k
  induction k with
  | zero =>
    intro c1 prev C d hk hc hp hm hax h8 h9 h10 h11 hsi hdx h14 hK
    refine nc_sub_head P d c1 cell2 Q hn hc hc2 hax h9 ?_
    intro d1 hro1 hdf1 hm1 hreg1
    refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
    exact hK d1 hro1 hdf1 (hreg1.mono (by simp)) (hm1 ▸ hm) (hreg1.v .r11 (by simp) h11)
  | succ k ih =>
    intro c1 prev C d hk hc hp hm hax h8 h9 h10 h11 hsi hdx h14 hK
    have hK' := Wrap.mk hK
    clear hK
    refine nc_sub_head P d c1 cell2 Q hn hc hc2 hax h9 ?_
    intro d1 hro1 hdf1 hm1 hreg1
    refine ⟨fun hgt => ?_, fun hle hcx1 => ?_⟩
    · have e : relinkE P.par S.ptn cell1 cell2 nx (k + 1) c1 prev C = (C, prev) := by
        rw [relinkE, if_neg (by omega)]
      rw [e] at hK'
      exact hK'.out d1 hro1 hdf1 (hreg1.mono (by simp)) (hm1 ▸ hm) (hreg1.v .r11 (by simp) h11)
    have hcn : c1 < P.n := by omega
    obtain ⟨hce1, hce2, -, -⟩ := cellEnd_spec S.ptn (P.level : Int) P.n hlast (P.n - c1) c1 hcn
      (Nat.le_refl _)
    generalize hc2d : cellEnd S.ptn (P.level : Int) (P.n - c1) c1 = c2 at hce1 hce2
    have e : relinkE P.par S.ptn cell1 cell2 nx (k + 1) c1 prev C =
        if c1 ≠ c2 then
          (if c1 ≠ cell1 then
            relinkE P.par S.ptn cell1 cell2 nx k (c2 + 1) c1
              (upd (upd (upd C (c1 + 1) c2) c1 nx) prev c1)
          else relinkE P.par S.ptn cell1 cell2 nx k (c2 + 1) prev (upd C (c1 + 1) c2))
        else relinkE P.par S.ptn cell1 cell2 nx k (c2 + 1) prev C := by
      rw [relinkE, if_pos hle]
      simp only [TP.par_level, TP.par_n, hc2d]
    rw [e] at hK'
    refine nc_sub_scan P { S with count := C } fr Q hn hlev hpI hlast (P.n - c1) c1 d1 rfl hcn
      (hm1 ▸ hm) hcx1 (hreg1.v .rsi (by simp) hsi) ?_ ?_
    · have := hreg1 .rdx (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hdx
    intro d2 hro2 hdf2 hm2 hreg2 hcx2
    rw [hc2d] at hcx2
    have hreg12 := hreg1.trans hreg2
    refine nc_subcellE P { S with count := C } fr d2 c1 c2 cell1 prev nx Q (hm2 ▸ hm1 ▸ hm) hn
      hce1 hce2 hc1 hp hnx hcx2 (RegK.v hreg12 .rax (by simp) hax) (RegK.v hreg12 .r8 (by simp) h8)
      (RegK.v hreg12 .r10 (by simp) h10) (RegK.v hreg12 .r11 (by simp) h11)
      (RegK.v hreg12 .r14 (by simp) h14) ?_
    intro d3 hro3 hdf3 hreg3 hax3
    have hreg123 : RegK [.rax, .rcx, .r11] d d3 :=
      RegK.trans (hreg12.mono (by simp)) (hreg3.mono (by simp))
    have hro := hro3.trans (hro2.trans hro1)
    have hdf := hdf3.trans (hdf2.trans hdf1)
    have hdx3 : d3.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
      have := hreg123 .rdx (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hdx
    refine ⟨fun hne hne2 hm3 h113 => ?_, fun hne hne2 hm3 h113 => ?_, fun hne hm3 h113 => ?_⟩
    · rw [if_pos hne, if_pos hne2] at hK'
      refine ih (c2 + 1) c1 _ d3 (by omega) (by omega) hcn hm3 hax3
        (RegK.v hreg123 .r8 (by simp) h8) (RegK.v hreg123 .r9 (by simp) h9)
        (RegK.v hreg123 .r10 (by simp) h10) h113 (RegK.v hreg123 .rsi (by simp) hsi) hdx3
        (RegK.v hreg123 .r14 (by simp) h14) ?_
      intro d' hro' hdf' hreg' hm' h11'
      exact hK'.out d' (hro'.trans hro) (hdf'.trans hdf) (hreg123.trans hreg') hm' h11'
    · rw [if_pos hne, if_neg (fun h => h hne2)] at hK'
      refine ih (c2 + 1) prev _ d3 (by omega) (by omega) hp hm3 hax3
        (RegK.v hreg123 .r8 (by simp) h8) (RegK.v hreg123 .r9 (by simp) h9)
        (RegK.v hreg123 .r10 (by simp) h10) h113 (RegK.v hreg123 .rsi (by simp) hsi) hdx3
        (RegK.v hreg123 .r14 (by simp) h14) ?_
      intro d' hro' hdf' hreg' hm' h11'
      exact hK'.out d' (hro'.trans hro) (hdf'.trans hdf) (hreg123.trans hreg') hm' h11'
    · rw [if_neg (fun h => h hne)] at hK'
      refine ih (c2 + 1) prev C d3 (by omega) (by omega) hp (hm3 ▸ hm2 ▸ hm1 ▸ hm) hax3
        (RegK.v hreg123 .r8 (by simp) h8) (RegK.v hreg123 .r9 (by simp) h9)
        (RegK.v hreg123 .r10 (by simp) h10) h113 (RegK.v hreg123 .rsi (by simp) hsi) hdx3
        (RegK.v hreg123 .r14 (by simp) h14) ?_
      intro d' hro' hdf' hreg' hm' h11'
      exact hK'.out d' (hro'.trans hro) (hdf'.trans hdf) (hreg123.trans hreg') hm' h11'

/-- The model's list update after a nonsingleton cell (P1's `ntCells`). -/
def rlRE (P : TP) (S : St) (cell1 cell2 : Nat) (nx : Int) : (Nat → Int) × Nat :=
  relinkE P.par S.ptn cell1 cell2 nx (cell2 + 1 - cell1) cell1 cell1 (upd S.count cell1 nx)

/-- **`.Ln_tail` to `.Ln_cell`** (476 to 300): `count[cell1] = next`, the relink, `cell1 = next`. -/
theorem nc_tail_all (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 cell2 : Nat)
    (nx : Int) (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648) (hc12 : cell1 ≤ cell2)
    (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hpI : ∀ i < P.n, I32 (S.ptn i)) (hlast : S.ptn (P.n - 1) ≤ P.level)
    (hnf : fr .next = nx) (hpf : fr .ptn = P.pp.toInt) (hlf : fr .lev = (P.level : Int))
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rax, .rcx, .rdx, .rsi, .r8, .r10, .r11] d d' →
      (d'.dmem =⋆ Body P { S with count := (rlRE P S cell1 cell2 nx).1 } fr) →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 nx →
      d'.regs.r11.toBitVec = BitVec.ofNat 64 (rlRE P S cell1 cell2 nx).2 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', aLmr⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 528⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  refine nc_tail P S fr d cell1 nx Q hm hrsp hn (by omega) hnx hnf hpf hlf h8 h14 ?_
  intro d1 hro1 hdf1 hreg1 hm1 hax1 h101 h111 hsi1 hdx1
  refine nc_relink P S fr cell1 cell2 nx Q hn hlev (by omega) hc2 hnx hpI hlast
    (cell2 + 1 - cell1) cell1 cell1 _ d1 (Nat.le_refl _) (by omega) (by omega) hm1 hax1
    (hreg1.v .r8 (by simp) h8) (hreg1.v .r9 (by simp) h9) h101 h111 hsi1 hdx1
    (hreg1.v .r14 (by simp) h14) ?_
  intro d2 hro2 hdf2 hreg2 hm2 h112
  refine nc_subdone P d2 Q ?_
  intro d3 hro3 hdf3 hm3 hreg3 h83
  refine hk'.out d3 (hro3.trans (hro2.trans hro1)) (hdf3.trans (hdf2.trans hdf1))
    (RegK.trans (hreg1.mono (by simp)) (RegK.trans (hreg2.mono (by simp)) (hreg3.mono (by simp))))
    (hm3 ▸ hm2) ?_ ?_
  · rw [h83]; exact RegK.v hreg2 .r10 (by simp) h101
  · exact RegK.v hreg3 .r11 (by simp) h112

end Track3.Refine.Nc
