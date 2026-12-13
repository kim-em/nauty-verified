import Track4.Fn.T3Refine.NcCountLib

/-!
# The nontrivial cell loop's head (`SegNcHead`, K4)

`.Ln_cell`: `cell1 ≥ n` to `.Ln_done`; `next = count[cell1]`, the `ptn` scan `.Ln_scan` for
`cell2` (`nc_scan`, by induction); `.Ln_scanned`: singleton (unlink, back to the head) or on to
`.Ln_split`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_scan_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (j : Nat)
    (ha : At t P s fr d) (hj : j < P.n) (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hpI : I32 (s.ptn j))
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 j) (hsi : d.regs.rsi.toBitVec = P.pp)
    (hdx : d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (s.ptn j ≤ P.level ∧ st.pc = tA kNScanned ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (P.level < s.ptn j ∧ st.pc = tA 316 ∧ st.data.regs = { d.regs with r9 := ⟨BitVec.ofNat 64 (j + 1)⟩ } ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA kNScan⟩ := by
  obtain ⟨F, hF⟩ := ptn_load ha.mem hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hsi, h9, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hle : ((st.sf != st.of) || st.zf) = decide (s.ptn j ≤ P.level) := by
    have := cond_le32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn j)))) (BitVec.ofNat 32 P.level)
    rw [nc_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hdx, nc_toInt32 _ hpI,
      toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : s.ptn j ≤ P.level
  · simp only [hle, decide_eq_true hp, ↓reduceIte]
    exact .done _ (Or.inl ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hle, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (j + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h9]
      exact nc_succ j
    clear_value w; subst hw
    exact .done _ (Or.inr ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_bot_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (j : Nat)
    (ha : At t P s fr d) (hj : j < P.n) (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hpI : I32 (s.ptn j))
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 j) (hsi : d.regs.rsi.toBitVec = P.pp)
    (hdx : d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (s.ptn j ≤ P.level ∧ st.pc = tA kNScanned ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (P.level < s.ptn j ∧ st.pc = tA 316 ∧ st.data.regs = { d.regs with r9 := ⟨BitVec.ofNat 64 (j + 1)⟩ } ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA 316⟩ := by
  obtain ⟨F, hF⟩ := ptn_load ha.mem hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hsi, h9, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hle : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn j) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn j)))) (BitVec.ofNat 32 P.level)
    rw [nc_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hdx, nc_toInt32 _ hpI,
      toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn j
  · simp only [hle, decide_eq_true hp, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (j + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h9]
      exact nc_succ j
    clear_value w; subst hw
    exact .done _ (Or.inr ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hle, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨Int.not_lt.mp hp, rfl, rfl, rfl, rfl, rfl⟩)

theorem nc_scan_bot (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), P.n - j = k → j < P.n → At t P s fr d →
      d.regs.r9.toBitVec = BitVec.ofNat 64 j → d.regs.rsi.toBitVec = P.pp →
      d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNScanned ∧
        st.data.regs = { d.regs with r9 := ⟨BitVec.ofNat 64 (cellEnd s.ptn P.level k j)⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA 316⟩ := by
  intro k
  induction k with
  | zero => intro j d hk hj; omega
  | succ k ih =>
    intro j d hk hj ha h9 hsi hdx
    refine eventually_trans _ _ _ _ (nc_bot_step t P s fr d j ha hj hn hlev (hpI j hj) h9 hsi hdx) ?_
    rintro ⟨d1, pc1⟩ (⟨hp, hpc, hr, hm, hro, hdf⟩ | ⟨hp, hpc, hr, hm, hro, hdf⟩)
    · obtain rfl : pc1 = tA kNScanned := hpc
      refine .done _ ⟨rfl, ?_, hm, hro, hdf⟩
      simp only at hr
      rw [hr, cellEnd, if_neg (by omega)]
      have e : d.regs.r9 = ⟨BitVec.ofNat 64 j⟩ := by rw [← h9]
      rw [← e]
    · obtain rfl : pc1 = tA 316 := hpc
      simp only at hr hm hro hdf
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) d1 (by omega) hj1
        (ha.ncCongr (by rw [hr]) hdf hro hm) (by rw [hr]) (by rw [hr]; exact hsi) (by rw [hr]; exact hdx))
      rintro st ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, h3.trans hm, h4.trans hro, h5.trans hdf⟩
      rw [h2, hr, cellEnd, if_pos (by omega)]
theorem nc_scan (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), P.n - j = k → j < P.n → At t P s fr d →
      d.regs.r9.toBitVec = BitVec.ofNat 64 j → d.regs.rsi.toBitVec = P.pp →
      d.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNScanned ∧
        st.data.regs = { d.regs with r9 := ⟨BitVec.ofNat 64 (cellEnd s.ptn P.level k j)⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA kNScan⟩ := by
  intro k
  cases k with
  | zero => intro j d hk hj; omega
  | succ k =>
    intro j d hk hj ha h9 hsi hdx
    refine eventually_trans _ _ _ _ (nc_scan_step t P s fr d j ha hj hn hlev (hpI j hj) h9 hsi hdx) ?_
    rintro ⟨d1, pc1⟩ (⟨hp, hpc, hr, hm, hro, hdf⟩ | ⟨hp, hpc, hr, hm, hro, hdf⟩)
    · obtain rfl : pc1 = tA kNScanned := hpc
      refine .done _ ⟨rfl, ?_, hm, hro, hdf⟩
      simp only at hr
      rw [hr, cellEnd, if_neg (by omega)]
      have e : d.regs.r9 = ⟨BitVec.ofNat 64 j⟩ := by rw [← h9]
      rw [← e]
    · obtain rfl : pc1 = tA 316 := hpc
      simp only at hr hm hro hdf
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
      refine eventually_weaken _ _ _ _ ?_ (nc_scan_bot t P s fr hn hlev hpI hlast k (j + 1) d1 (by omega) hj1
        (ha.ncCongr (by rw [hr]) hdf hro hm) (by rw [hr]) (by rw [hr]; exact hsi) (by rw [hr]; exact hdx))
      rintro st ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, h3.trans hm, h4.trans hro, h5.trans hdf⟩
      rw [h2, hr, cellEnd, if_pos (by omega)]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_head_pre (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 : Nat) (ha : At t P s fr d) (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hcI : ∀ i < P.n, I32 (s.count i)) (hc1 : cell1 < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (¬ cell1 < P.n ∧ st.pc = tA kNDone ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (cell1 < P.n ∧ st.pc = tA kNScan ∧ st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell1 ∧
        st.data.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
        st.data.regs.rsi.toBitVec = P.pp ∧
        st.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level ∧
        st.data.regs.r8 = d.regs.r8 ∧ st.data.regs.r11 = d.regs.r11 ∧
        st.data.regs.r12 = d.regs.r12 ∧ st.data.regs.r13 = d.regs.r13 ∧
        st.data.regs.r14 = d.regs.r14 ∧ st.data.regs.r15 = d.regs.r15 ∧
        st.data.regs.rbx = d.regs.rbx ∧ st.data.regs.rbp = d.regs.rbp ∧
        st.data.regs.rsp = d.regs.rsp ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA kNCell⟩ := by
  have h1 := fr_load ha.mem .n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .n rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hge : (st.sf == st.of) = decide ((P.n : Int) ≤ cell1) := by
    have := cond_ge64 (BitVec.ofNat 64 cell1) (BitVec.ofNat 64 P.n)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.n, h8,
      BitVec.ofInt_natCast, toInt_ofNat64 (show cell1 < 2^63 by omega),
      toInt_ofNat64 (show P.n < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (P.n : Int) ≤ cell1
  · simp only [hge, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [hge, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hcl : cell1 < P.n := by omega
  obtain ⟨F, hF⟩ := count_load ha.mem hcl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx _ (hcI cell1 hcl)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .ptn) ?_
    tsimp; exact slot_eq ha.rsp .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (nc_low4 (fr_load ha.mem .lev)) ?_
    tsimp; exact slot_eq ha.rsp .lev rfl
  case h_len => exact nc_low4_len _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine .done _ (Or.inr ⟨hcl, rfl, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact h8
  · simp only [nc_ofInt8, ha.fix.ptn, BitVec.ofInt_toInt]
  · simp only [nc_low4_val, ha.fix.lev, BitVec.setWidth_setWidth_of_le _ (by omega : 32 ≤ 64),
      BitVec.setWidth_eq, BitVec.ofInt_natCast]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_head_post (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 prev : Nat) (next : Int) (ha : At t P s fr d) (hn : P.n < 1073741824)
    (hc1 : cell1 < P.n) (hc2 : cell2 < P.n) (hp : prev < P.n) (hnx : I32 next)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 prev)
    (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (cell1 ≠ cell2 ∧ st.pc = tA kNSplit ∧ st.data.regs = d.regs ∧ At t P s fr st.data) ∨
      (cell1 = cell2 ∧ st.pc = tA kNCell ∧ st.data.regs = { d.regs with r8 := d.regs.r10 } ∧
        At t P (if cell1 = 0 then s else { s with count := upd s.count prev next }) fr st.data))
      ⟨d, tA kNScanned⟩ := by
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i v st
  have hz : st.zf = decide (cell2 = cell1) := by
    rw [← nc_zf (a := cell2) (b := cell1) (by omega) (by omega)]
    simp (config := {zetaDelta := true}) only [st, v, h8, h9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hc : cell2 = cell1
  · simp only [hz, decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    subst hc
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 cell2 := by
      simp (config := {zetaDelta := true}) only [w, h8, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv, BitVec.and_self]
    clear_value w; subst hw
    have hz := nc_zero (a := cell2) (by omega)
    sym =>
    kstep 1
    tactic =>
    by_cases h0 : cell2 = 0
    · simp only [hz, decide_eq_true h0, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      exact .done _ (Or.inr ⟨trivial, rfl, rfl, by rw [if_pos h0]; exact ha.ncCongr rfl rfl rfl rfl⟩)
    · simp only [hz, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨F, hF⟩ := count_load ha.mem hp
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq hF ?_
        tsimp; rw [h14, h11, idx_addrK 4 prev (by omega), cellAddr]
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      tsimp
      sym =>
      kstep 2
      tactic =>
      refine .done _ (Or.inr ⟨trivial, rfl, rfl, ?_⟩)
      rw [if_neg h0]
      refine ⟨ha.rsp, ha.df, ha.rom, ?_, ha.fix⟩
      simp only
      rw [h14, h11, h10, idx_addrK 4 prev (by omega), ← cellAddr, nc_low32 _ hnx]
      exact count_store ha.mem hp next
  · simp only [hz, decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inl ⟨Ne.symm hc, rfl, rfl, ha.ncCongr rfl rfl rfl rfl⟩)

theorem seg_ncHead : SegNcHead := by
  intro t P sp s fr d cell1 prev hF ha hN hpI hlast hcI hc1 hp h8 h11
  have hn := hF.nlt
  have hlev := hF.levlt
  refine eventually_trans _ _ _ _
    (nc_head_pre t P s fr d cell1 ha hn hlev hcI hc1 h8 hN.r14) ?_
  rintro ⟨d1, pc1⟩ (⟨hc, hpc, hr, hm, hro, hdf⟩ | ⟨hcl, hpc, h9', h10', hsi, hdx, e8, e11, e12, e13,
    e14, e15, ebx, ebp, esp, hm, hro, hdf⟩)
  · obtain rfl : pc1 = tA kNDone := hpc
    simp only at hr hm hro hdf
    exact .done _ (Or.inl ⟨hc, rfl, ha.ncCongr (by rw [hr]) hdf hro hm,
      hN.ncCongr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])⟩)
  obtain rfl : pc1 = tA kNScan := hpc
  simp only at h9' h10' hsi hdx e8 e11 e12 e13 e14 e15 ebx ebp esp hm hro hdf
  have ha1 : At t P s fr d1 := ha.ncCongr esp hdf hro hm
  refine eventually_trans _ _ _ _
    (nc_scan t P s fr hn hlev hpI hlast (P.n - cell1) cell1 d1 rfl hcl ha1 h9' hsi hdx) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hr2, hm2, hro2, hdf2⟩
  obtain rfl : pc2 = tA kNScanned := hpc2
  simp only at hr2 hm2 hro2 hdf2
  have hce := cellEnd_spec s.ptn P.level P.n hlast (P.n - cell1) cell1 hcl (Nat.le_refl _)
  have ha2 : At t P s fr d2 := ha1.ncCongr (by rw [hr2]) hdf2 hro2 hm2
  refine eventually_trans _ _ _ _
    (nc_head_post t P s fr d2 cell1 (cellEnd s.ptn P.level (P.n - cell1) cell1) prev
      (s.count cell1) ha2 hn hcl hce.2.1 hp (hcI cell1 hcl)
      (by rw [hr2]; show d1.regs.r8.toBitVec = _; rw [e8]; exact h8) (by rw [hr2])
      (by rw [hr2]; exact h10') (by rw [hr2]; show d1.regs.r11.toBitVec = _; rw [e11]; exact h11)
      (by rw [hr2]; show d1.regs.r14.toBitVec = _; rw [e14]; exact hN.r14)) ?_
  have hN2 : MapN P sp fr d2 := hN.ncCongr (by rw [hr2, e12]) (by rw [hr2, e14]) (by rw [hr2, ebx])
    (by rw [hr2, e13]) (by rw [hr2, e15]) (by rw [hr2, ebp])
  rintro ⟨d3, pc3⟩ (⟨hne, hpc3, hr3, ha3⟩ | ⟨heq, hpc3, hr3, ha3⟩)
  · obtain rfl : pc3 = tA kNSplit := hpc3
    simp only at hr3 ha3
    refine .done _ (Or.inr (Or.inr ⟨hcl, hne, rfl, ha3, ?_, ?_, ?_, ?_, ?_⟩))
    · exact hN2.ncCongr (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3])
        (by rw [hr3])
    · rw [hr3, hr2]; show d1.regs.r8.toBitVec = _; rw [e8]; exact h8
    · rw [hr3, hr2]
    · rw [hr3, hr2]; exact h10'
    · rw [hr3, hr2]; show d1.regs.r11.toBitVec = _; rw [e11]; exact h11
  · obtain rfl : pc3 = tA kNCell := hpc3
    simp only at hr3 ha3
    refine .done _ (Or.inr (Or.inl ⟨hcl, heq, rfl, ha3, ?_, ?_, ?_⟩))
    · exact hN2.ncCongr (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3])
        (by rw [hr3])
    · rw [hr3, hr2]; exact h10'
    · rw [hr3, hr2]; show d1.regs.r11.toBitVec = _; rw [e11]; exact h11

end Track3.Refine
