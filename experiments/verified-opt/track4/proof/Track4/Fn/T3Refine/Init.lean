import Track4.Fn.T3Refine.Prologue
import Track4.Fn.T3Refine.InitDone
import Track4.Fn.T3Refine.SegsE

/-!
# The cell-list build `.Linit` (`SegInitE`) and the start `kPush` to `.Lmain` (`SegStartE`)

A4L: `.Linit_s` (`ini_s_step`) skips singleton cells (`ptn[cell1] ≤ level`) with `++rax`, to
`.Linit_done` at `n`; at a nonsingleton cell start `.Linit_ns` sets `rcx = cell1` and the
bottom-tested `.Linit_scan` (`ini_scan_bot`) finds the cell end (`ini_ns`); the cellend store
`count[cell1+1] = cell2`, then the link unless the cell starts at 0 (`ini_cellE`). The loop
(CT3's `buildE`): `ini_loopAB`, from `.Linit` and from `.Linit_s` together, by induction on the
fuel. `SegStartE` composes `SegPro`, `SegInitE` (fuel `n`), `SegInitDone`.
-/

namespace Track3.Refine
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem ini_succ (j : Nat) : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem ini_lea (j : Nat) : BitVec.ofNat 64 j + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 (j + 1) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1 from rfl]; exact ini_succ j

theorem ini_toInt32 (x : Int) (h : I32 x) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt = x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, toInt_ofInt32 h.1 h.2]

theorem At.ini_congr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) : At t P s fr d' :=
  ⟨hr ▸ h.rsp, hdf ▸ h.df, hrom ▸ h.rom, hm ▸ h.mem, h.fix⟩

/-- The address `4(base,x,4)` is cell `x + 1`. -/
theorem ini_addr1 (p : BitVec 64) (c : Nat) (hc : c < 2^61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((4 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 4) =
      cellAddr 4 p (c + 1) := by
  rw [idx_addrK 4 c (by omega), show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 from rfl,
    cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * c + 4 = 4 * (c + 1) by omega]

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- The scan's bottom test at `j` (`rcx`, 53): `level < ptn[j]` loops (`.Linit_scan`, `++rcx`,
back to 53); otherwise it falls through to the cellend store. -/
theorem ini_bot_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (j : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hj : j < P.n) (hpI : I32 (s.ptn j))
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (s.ptn j ≤ P.level ∧ st.pc = tA kInitCell ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (P.level < s.ptn j ∧ st.pc = tA 53 ∧
        st.data.regs = { d.regs with rcx := ⟨BitVec.ofNat 64 (j + 1)⟩ } ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA 53⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hcx, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn j) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn j)))) (BitVec.ofNat 32 P.level)
    rw [ini_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      ini_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn j
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (j + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hcx]
      exact ini_succ j
    clear_value w; subst hw
    exact .done _ (Or.inr ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨Int.not_lt.mp hp, rfl, rfl, rfl, rfl, rfl⟩)

/-- The bottom-tested loop at 53, from `j` (`rcx`), to the cellend store with `rcx = cellEnd`. -/
theorem ini_scan_bot (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), P.n - j = k → j < P.n → At t P s fr d → MapT P d →
      d.regs.rcx.toBitVec = BitVec.ofNat 64 j →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kInitCell ∧
        st.data.regs = { d.regs with rcx := ⟨BitVec.ofNat 64 (cellEnd s.ptn P.level k j)⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA 53⟩ := by
  intro k
  induction k with
  | zero => intro j d hk hj; omega
  | succ k ih =>
    intro j d hk hj ha hm hcx
    refine eventually_trans _ _ _ _ (ini_bot_step t P s fr d j hP ha hm hj (hpI j hj) hcx) ?_
    rintro ⟨d1, pc1⟩ (⟨hp, hpc, hr, hme, hro, hdf⟩ | ⟨hp, hpc, hr, hme, hro, hdf⟩)
    · obtain rfl : pc1 = tA kInitCell := hpc
      refine .done _ ⟨rfl, ?_, hme, hro, hdf⟩
      simp only at hr
      rw [hr, cellEnd, if_neg (by omega)]
      have e : d.regs.rcx = ⟨BitVec.ofNat 64 j⟩ := by rw [← hcx]
      rw [← e]
    · obtain rfl : pc1 = tA 53 := hpc
      simp only at hr hme hro hdf
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) d1 (by omega) hj1
        (ha.ini_congr (by rw [hr]) hdf hro hme) (hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr])
          (by rw [hr]) (by rw [hr])) (by rw [hr]))
      rintro st ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, h3.trans hme, h4.trans hro, h5.trans hdf⟩
      rw [h2, hr, cellEnd, if_pos (by omega)]

set_option maxHeartbeats 1000000 in
/-- `.Linit_ns` (`kInitScan`) at `c` (`rax`): `rcx = c`, `++rcx`, on to the bottom test (53). -/
theorem ini_ns_step (d : MachineData) (c : Nat) (hc : c + 1 < 2 ^ 63)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA 53 ∧
        st.data.regs = { d.regs with rcx := ⟨BitVec.ofNat 64 (c + 1)⟩ } ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA kInitScan⟩ := by
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (c + 1) := by
    simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]
    exact ini_succ c
  clear_value w; subst hw
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The scan from `.Linit_ns` at a nonsingleton cell start `c` (`level < ptn[c]`): to the cellend
store with `rcx = cellEnd`. -/
theorem ini_ns (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) (c : Nat) (d : MachineData)
    (hc : c < P.n) (hpt : (P.level : Int) < s.ptn c) (ha : At t P s fr d) (hm : MapT P d)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kInitCell ∧
        st.data.regs = { d.regs with rcx := ⟨BitVec.ofNat 64 (cellEnd s.ptn P.level (P.n - c) c)⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA kInitScan⟩ := by
  have hn := hP.nlt
  have hj1 : c + 1 < P.n := by
    rcases Nat.lt_or_ge (c + 1) P.n with h | h
    · exact h
    · exfalso; rw [show c = P.n - 1 by omega] at hpt; omega
  refine eventually_trans _ _ _ _ (ini_ns_step d c (by omega) hax) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hr, hme, hro, hdf⟩
  obtain rfl : pc1 = tA 53 := hpc
  refine eventually_weaken _ _ _ _ ?_ (ini_scan_bot t P s fr hP hpI hlast (P.n - (c + 1)) (c + 1) d1
    rfl hj1 (ha.ini_congr (by rw [hr]) hdf hro hme)
    (hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])) (by rw [hr]))
  rintro st ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, ?_, h3.trans hme, h4.trans hro, h5.trans hdf⟩
  rw [h2, hr, show P.n - c = (P.n - (c + 1)) + 1 by omega, cellEnd, if_pos hpt]

set_option maxHeartbeats 1000000 in
/-- `.Linit_s` (`kInitS`) at `c < n` (`rax`): `level < ptn[c]` to `.Linit_ns`; otherwise `++rax`,
back to `.Linit_s` if `c + 1 < n`, else to `.Linit_done`. -/
theorem ini_s_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hc : c < P.n) (hpI : I32 (s.ptn c))
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((P.level : Int) < s.ptn c ∧ st.pc = tA kInitScan ∧ st.data.regs = d.regs ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (s.ptn c ≤ P.level ∧ c + 1 < P.n ∧ st.pc = tA kInitS ∧
        st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (c + 1)⟩ } ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (s.ptn c ≤ P.level ∧ c + 1 = P.n ∧ st.pc = tA kInitDone ∧
        st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (c + 1)⟩ } ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA kInitS⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  have hc1 : c + 1 < 2 ^ 63 := by omega
  have hn63 : P.n < 2 ^ 63 := by omega
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hax, idx_addrK 4 c (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn c) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn c)))) (BitVec.ofNat 32 P.level)
    rw [ini_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      ini_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn c
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ (Or.inl ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (c + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]
    exact ini_succ c
  clear_value w; subst hw
  sym =>
  kstep 1
  tactic =>
  rename_i v2 st2
  have hlt : (st2.sf != st2.of) = decide (((c + 1 : Nat) : Int) < (P.n : Int)) := by
    have := cond_l64 (BitVec.ofNat 64 (c + 1)) (BitVec.ofNat 64 P.n)
    rw [toInt_ofNat64 hc1, toInt_ofNat64 hn63] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st2, v2, hm.rbp, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hc1,
      toInt_ofNat64 hn63]
  clear_value st2 v2
  sym =>
  kstep 1
  tactic =>
  by_cases hl : c + 1 < P.n
  · simp only [hlt, decide_eq_true (show ((c + 1 : Nat) : Int) < (P.n : Int) by exact_mod_cast hl),
      ↓reduceIte]
    exact .done _ (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl, rfl, rfl, rfl⟩))
  · simp only [hlt, decide_eq_false (show ¬ ((c + 1 : Nat) : Int) < (P.n : Int) by exact_mod_cast hl),
      Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl, rfl, rfl, rfl⟩))

set_option maxHeartbeats 1000000 in
/-- The cellend store (`kInitCell`) of a nonsingleton cell `[cell1, cell2]`, then the link unless
`cell1 = 0`, `.Linit_next`, back to `.Linit`. -/
theorem ini_cellE (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 prev : Nat) (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d)
    (h1 : cell1 < P.n) (h2 : cell2 < P.n) (h12 : cell1 ≤ cell2) (he : cell2 ≠ cell1) (hp : prev < P.n)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 cell1)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 cell2)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 prev) (h8 : d.regs.r8.toBitVec = P.pnc) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kInit ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (cell2 + 1) ∧ st.data.regs.r8.toBitVec = P.pnc ∧
      MapT P st.data ∧
      ((cell1 ≠ cell2 ∧ cell1 ≠ 0 ∧ ∃ fr', At t P { s with count := upd (upd (upd s.count (cell1 + 1) cell2) cell1 P.n) prev cell1 } fr' st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofNat 64 cell1) ∨
       (cell1 ≠ cell2 ∧ cell1 = 0 ∧ ∃ fr', At t P { s with count := upd s.count (cell1 + 1) cell2 } fr' st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofNat 64 prev)))
      ⟨d, tA kInitCell⟩ := by
  have hn := hP.nlt
  have hc1 : cell1 < 2^63 := by omega
  have hc2 : cell2 < 2^63 := by omega
  have hofn : ∀ a b : Nat, a < 2^63 → b < 2^63 → (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := by
    intro a b ha hb; constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · rintro rfl; rfl
  have h1' : cell1 + 1 < P.n := by omega
  obtain ⟨F0, hF0⟩ := count_load ha.mem h1'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF0 ?_
    tsimp; rw [hm.r14, hax, ini_addr1 _ _ (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hcx, setWidth32_ofNat, toInt_ofNat32 (by omega)]
  refine gen_body _ _ (store_eq (count_store ha.mem h1' (cell2 : Int))
    (by rw [hm.r14, hax, ini_addr1 _ _ (by omega)])) fun m0 hm0 => ?_
  sym =>
  kstep 1
  tactic =>
  rename_i u _
  have hu : (u == BitVec.zero 64) = decide (cell1 = 0) := by
    simp (config := {zetaDelta := true}) only [u, hax, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, BitVec.and_self]
    rw [show BitVec.zero 64 = BitVec.ofNat 64 0 from rfl]
    exact decide_eq_decide.mpr (hofn _ _ hc1 (by omega))
  clear_value u
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : cell1 = 0
  · simp only [hu, decide_eq_true h0, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨rfl, ?_, h8, ⟨hm.r12, hm.r13, hm.r14, hm.r15, hm.rbp⟩,
      Or.inr ⟨Ne.symm he, h0, fr, ⟨ha.rsp, ha.df, ha.rom, hm0, ha.fix⟩, hdx⟩⟩
    tsimp
    rw [hcx]; exact ini_lea cell2
  simp only [hu, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F1, hF1⟩ := count_load hm0 h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hm.r14, hax, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hm.rbp, setWidth32_ofNat, toInt_ofNat32 (by omega)]
  refine gen_body _ _ (store_eq (count_store hm0 h1 (P.n : Int))
    (by rw [hm.r14, hax, idx_addrK 4 cell1 (by omega), cellAddr])) fun m1 hm1 => ?_
  obtain ⟨F2, hF2⟩ := count_load hm1 hp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [hm.r14, hdx, idx_addrK 4 prev (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hax, setWidth32_ofNat, toInt_ofNat32 (by omega)]
  refine gen_body _ _ (store_eq (count_store hm1 hp (cell1 : Int))
    (by rw [hm.r14, hdx, idx_addrK 4 prev (by omega), cellAddr])) fun m2 hm2 => ?_
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, ?_, h8, ⟨hm.r12, hm.r13, hm.r14, hm.r15, hm.rbp⟩,
    Or.inl ⟨Ne.symm he, h0, fr, ⟨ha.rsp, ha.df, ha.rom, hm2, ha.fix⟩, hax⟩⟩
  tsimp
  rw [hcx]; exact ini_lea cell2


set_option maxHeartbeats 1000000 in
theorem ini_head (P : TP) (d : MachineData) (cell1 : Nat)
    (hP : Fx P) (hm : MapT P d) (hc : cell1 ≤ P.n)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 cell1) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (¬ cell1 < P.n ∧ st.pc = tA kInitDone ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (cell1 < P.n ∧ st.pc = tA kInitS ∧ st.data.regs = d.regs ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA kInit⟩ := by
  have hn := hP.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hge : (st.sf == st.of) = decide ((P.n : Int) ≤ cell1) := by
    have := cond_ge64 (BitVec.ofNat 64 cell1) (BitVec.ofNat 64 P.n)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, hax, hm.rbp, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv,
      toInt_ofNat64 (show cell1 < 2^63 by omega), toInt_ofNat64 (show P.n < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hc' : (P.n : Int) ≤ cell1
  · simp only [hge, decide_eq_true hc', ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [hge, decide_eq_false hc', Bool.false_eq_true, ↓reduceIte]
  have hcl : cell1 < P.n := by omega
  exact .done _ (Or.inr ⟨hcl, rfl, rfl, rfl, rfl, rfl⟩)


theorem ini_buildE_ge (P : TP) (ptn : Nat → Int) (k c prev : Nat) (count : Nat → Int) (h : P.n ≤ c) :
    buildE P.par ptn k c prev count = count := by
  cases k with
  | zero => rfl
  | succ k => simp [buildE, Nat.not_lt.mpr h]

/-- The post of the build from `cell1`, `prev` with fuel `k`. -/
abbrev IniPost (t : MachineData) (P : TP) (s : St) (k cell1 prev : Nat) (st : MachineState) : Prop :=
  st.pc = tA kInitDone ∧
    ∃ fr', At t P { s with count := buildE P.par s.ptn k cell1 prev s.count } fr' st.data ∧
      MapT P st.data ∧ st.data.regs.r8.toBitVec = P.pnc

/-- The build from `.Linit` (`cell1 ≤ n`) and from `.Linit_s` (`cell1 < n`), together by
induction on the fuel. -/
theorem ini_loopAB (t : MachineData) (P : TP) (hP : Fx P) : ∀ k : Nat,
    (∀ (s : St) (fr : SF → Int) (d : MachineData) (cell1 prev : Nat),
      At t P s fr d → MapT P d → (∀ i < P.n, I32 (s.ptn i)) →
      s.ptn (P.n - 1) ≤ P.level → cell1 ≤ P.n → prev < P.n → P.n - cell1 ≤ k →
      d.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rdx.toBitVec = BitVec.ofNat 64 prev →
      d.regs.r8.toBitVec = P.pnc →
      Eventually (step1 t3Prog.toExecutable) (IniPost t P s k cell1 prev) ⟨d, tA kInit⟩) ∧
    (∀ (s : St) (fr : SF → Int) (d : MachineData) (cell1 prev : Nat),
      At t P s fr d → MapT P d → (∀ i < P.n, I32 (s.ptn i)) →
      s.ptn (P.n - 1) ≤ P.level → cell1 < P.n → prev < P.n → P.n - cell1 ≤ k →
      d.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rdx.toBitVec = BitVec.ofNat 64 prev →
      d.regs.r8.toBitVec = P.pnc →
      Eventually (step1 t3Prog.toExecutable) (IniPost t P s k cell1 prev) ⟨d, tA kInitS⟩) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, fun s fr d cell1 prev _ _ _ _ hc _ hk => by omega⟩
    intro s fr d cell1 prev ha hm hpI hlast hc hp hk hax hdx h8
    refine eventually_weaken _ _ _ _ ?_ (ini_head P d cell1 hP hm hc hax)
    rintro ⟨d1, pc1⟩ (⟨hc1, hpc, hr, hme, hro, hdf⟩ | ⟨hc1, -⟩)
    · refine ⟨hpc, fr, ha.ini_congr (by rw [hr]) hdf hro hme,
        hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]), by rw [hr]; exact h8⟩
    · omega
  | succ k ih =>
    have hB : ∀ (s : St) (fr : SF → Int) (d : MachineData) (cell1 prev : Nat),
        At t P s fr d → MapT P d → (∀ i < P.n, I32 (s.ptn i)) →
        s.ptn (P.n - 1) ≤ P.level → cell1 < P.n → prev < P.n → P.n - cell1 ≤ k + 1 →
        d.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rdx.toBitVec = BitVec.ofNat 64 prev →
        d.regs.r8.toBitVec = P.pnc →
        Eventually (step1 t3Prog.toExecutable) (IniPost t P s (k + 1) cell1 prev)
          ⟨d, tA kInitS⟩ := by
      intro s fr d cell1 prev ha hm hpI hlast hc1 hp hk hax hdx h8
      refine eventually_trans _ _ _ _ (ini_s_step t P s fr d cell1 hP ha hm hc1 (hpI cell1 hc1) hax) ?_
      rintro ⟨d1, pc1⟩ (⟨hpt, hpc, hr, hme, hro, hdf⟩ | ⟨hpt, hc', hpc, hr, hme, hro, hdf⟩ |
        ⟨hpt, hc', hpc, hr, hme, hro, hdf⟩)
      · -- a nonsingleton cell
        obtain rfl : pc1 = tA kInitScan := hpc
        simp only at hr hme hro hdf
        have ha1 : At t P s fr d1 := ha.ini_congr (by rw [hr]) hdf hro hme
        have hm1 : MapT P d1 := hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
        refine eventually_trans _ _ _ _ (ini_ns t P s fr hP hpI hlast cell1 d1 hc1 hpt ha1 hm1
          (by rw [hr]; exact hax)) ?_
        rintro ⟨d2, pc2⟩ ⟨hpc, hr2, hme2, hro2, hdf2⟩
        obtain rfl : pc2 = tA kInitCell := hpc
        simp only at hr2 hme2 hro2 hdf2
        obtain ⟨hs1, hs2, hs3, -⟩ :=
          cellEnd_spec s.ptn P.level P.n hlast (P.n - cell1) cell1 hc1 (Nat.le_refl _)
        generalize hc2 : cellEnd s.ptn (↑P.level) (P.n - cell1) cell1 = cell2 at hr2 hs1 hs2 hs3
        have hne : cell2 ≠ cell1 := by rintro rfl; omega
        have ha2 : At t P s fr d2 := ha1.ini_congr (by rw [hr2]) hdf2 hro2 hme2
        have hm2 : MapT P d2 :=
          hm1.congr (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])
        refine eventually_trans _ _ _ _ (ini_cellE t P s fr d2 cell1 cell2 prev hP ha2 hm2 hc1 hs2 hs1
          hne hp (by rw [hr2, hr]; exact hax) (by rw [hr2]) (by rw [hr2, hr]; exact hdx)
          (by rw [hr2, hr]; exact h8)) ?_
        rintro ⟨d3, pc3⟩ ⟨hpc, hax3, h83, hm3, hcase⟩
        obtain rfl : pc3 = tA kInit := hpc
        rcases hcase with ⟨hne', hn0, fr3, ha3, hdx3⟩ | ⟨hne', h0, fr3, ha3, hdx3⟩
        · have hb : buildE P.par s.ptn (k + 1) cell1 prev s.count =
              buildE P.par s.ptn k (cell2 + 1) cell1
                (upd (upd (upd s.count (cell1 + 1) cell2) cell1 P.n) prev cell1) := by
            rw [buildE]; simp only [TP.par_n, TP.par_level, hc2, if_pos hc1]; rw [if_pos hne', if_pos hn0]
          show Eventually _ (IniPost t P s (k + 1) cell1 prev) _
          unfold IniPost; rw [hb]
          exact (ih.1 _ fr3 d3 (cell2 + 1) cell1 ha3 hm3 hpI hlast (by omega) hc1 (by omega) hax3 hdx3 h83)
        · have hb : buildE P.par s.ptn (k + 1) cell1 prev s.count =
              buildE P.par s.ptn k (cell2 + 1) prev (upd s.count (cell1 + 1) cell2) := by
            rw [buildE]; simp only [TP.par_n, TP.par_level, hc2, if_pos hc1]
            rw [if_pos hne', if_neg (by omega)]
          show Eventually _ (IniPost t P s (k + 1) cell1 prev) _
          unfold IniPost; rw [hb]
          exact (ih.1 _ fr3 d3 (cell2 + 1) prev ha3 hm3 hpI hlast (by omega) hp (by omega) hax3 hdx3 h83)
      · -- a singleton, more to scan
        obtain rfl : pc1 = tA kInitS := hpc
        simp only at hr hme hro hdf
        have hce : cellEnd s.ptn (↑P.level) (P.n - cell1) cell1 = cell1 := by
          rw [show P.n - cell1 = (P.n - (cell1 + 1)) + 1 by omega, cellEnd, if_neg (by omega)]
        have hb : buildE P.par s.ptn (k + 1) cell1 prev s.count =
            buildE P.par s.ptn k (cell1 + 1) prev s.count := by
          rw [buildE]; simp only [TP.par_n, TP.par_level, hce, if_pos hc1]; rw [if_neg (by omega)]
        show Eventually _ (IniPost t P s (k + 1) cell1 prev) _
        unfold IniPost; rw [hb]
        exact ih.2 s fr d1 (cell1 + 1) prev (ha.ini_congr (by rw [hr]) hdf hro hme)
          (hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])) hpI hlast hc' hp
          (by omega) (by rw [hr]) (by rw [hr]; exact hdx) (by rw [hr]; exact h8)
      · -- a singleton at `n - 1`: done
        obtain rfl : pc1 = tA kInitDone := hpc
        simp only at hr hme hro hdf
        have hce : cellEnd s.ptn (↑P.level) (P.n - cell1) cell1 = cell1 := by
          rw [show P.n - cell1 = (P.n - (cell1 + 1)) + 1 by omega, cellEnd, if_neg (by omega)]
        have hb : buildE P.par s.ptn (k + 1) cell1 prev s.count = s.count := by
          rw [buildE]; simp only [TP.par_n, TP.par_level, hce, if_pos hc1]; rw [if_neg (by omega)]
          exact ini_buildE_ge P s.ptn k (cell1 + 1) prev s.count (by omega)
        refine .done _ ⟨rfl, fr, ?_, hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
          (by rw [hr]), by rw [hr]; exact h8⟩
        rw [hb]; exact ha.ini_congr (by rw [hr]) hdf hro hme
    refine ⟨?_, hB⟩
    intro s fr d cell1 prev ha hm hpI hlast hc hp hk hax hdx h8
    refine eventually_trans _ _ _ _ (ini_head P d cell1 hP hm hc hax) ?_
    rintro ⟨d1, pc1⟩ (⟨hc1, hpc, hr, hme, hro, hdf⟩ | ⟨hc1, hpc, hr, hme, hro, hdf⟩)
    · obtain rfl : pc1 = tA kInitDone := hpc
      have hb : buildE P.par s.ptn (k + 1) cell1 prev s.count = s.count :=
        ini_buildE_ge P s.ptn (k + 1) cell1 prev s.count (by omega)
      refine .done _ ⟨rfl, fr, ?_, hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]),
        by simp only at hr; rw [hr]; exact h8⟩
      rw [hb]; exact ha.ini_congr (by simp only at hr; rw [hr]) hdf hro hme
    obtain rfl : pc1 = tA kInitS := hpc
    simp only at hr hme hro hdf
    exact hB s fr d1 cell1 prev (ha.ini_congr (by rw [hr]) hdf hro hme)
      (hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])) hpI hlast hc1 hp hk
      (by rw [hr]; exact hax) (by rw [hr]; exact hdx) (by rw [hr]; exact h8)

theorem ini_loopE (t : MachineData) (P : TP) (hP : Fx P) :
    ∀ (k : Nat) (s : St) (fr : SF → Int) (d : MachineData) (cell1 prev : Nat),
    At t P s fr d → MapT P d → (∀ i < P.n, I32 (s.ptn i)) →
    s.ptn (P.n - 1) ≤ P.level → cell1 ≤ P.n → prev < P.n → P.n - cell1 ≤ k →
    d.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rdx.toBitVec = BitVec.ofNat 64 prev →
    d.regs.r8.toBitVec = P.pnc →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kInitDone ∧
        ∃ fr', At t P { s with count := buildE P.par s.ptn k cell1 prev s.count } fr' st.data ∧
          MapT P st.data ∧ st.data.regs.r8.toBitVec = P.pnc)
      ⟨d, tA kInit⟩ :=
  fun k => (ini_loopAB t P hP k).1

/-- **`.Linit` to `.Linit_done`** (CT3): `SegInitE`. -/
theorem seg_initE : SegInitE := by
  intro t P s fr d k cell1 prev hP ha hm hpI hlast hc hp hk hax hdx h8
  exact ini_loopE t P hP k s fr d cell1 prev ha hm hpI hlast hc hp hk hax hdx h8

/-- **`kPush` to `.Lmain`** (CT3): `SegStartE`. -/
theorem seg_startE : SegStartE := by
  intro t P s fr d hP ha hr hdf hdi hsi hdx hcx hr8 hr9 hm hpI hlast hnc0 hnc1
  refine eventually_trans _ _ _ _ (seg_pro t P s fr d hP ha hr hdf hdi hsi hdx hcx hr8 hr9 hm) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, fr1, ha1, hm1, hax1, hdx1, h81⟩
  obtain rfl : pc1 = tA kInit := hpc
  refine eventually_trans _ _ _ _ (seg_initE t P _ fr1 d1 P.n 0 0 hP ha1 hm1 hpI hlast (Nat.zero_le _)
    hP.n0 (by omega) hax1 hdx1 h81) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, fr2, ha2, hm2, h82⟩
  obtain rfl : pc2 = tA kInitDone := hpc
  exact seg_initDone t P _ fr2 d2 ha2 hm2 h82 hnc0 hnc1

end Track3.Refine
