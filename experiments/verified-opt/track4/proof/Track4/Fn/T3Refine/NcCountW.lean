import Track4.Fn.T3Refine.NcCountT1

/-!
# The A4L window count (`.Ln_welem` after the row address, iteration 9)

`rcx = -wn` counts up to `0`: one word if `wn` is odd, two if `(-rcx) & 2`, then four words per
pass of `.Ln_word`. The sum is `ncPS7` word by word in the same order.

* `t9_blkA/B/C`: the three two-word blocks (`mov, and, mov, and, popcnt, popcnt, add, add`);
* `t9_wlead` (the odd word), `t9_w2` (the two-word step), `t9_w4` (one `.Ln_word` pass),
  `t9_window` (the whole word loop, to `kNWst`).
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

abbrev kNWst : Nat := 396       -- window mode: `movl %eax, (%r14,%r8,4)` (after `.Ln_wdone`)

/-- The partial window sum over the first `j` words. -/
def ncPS7 (P : TP) (ws : Nat → BitVec 64) (wlo v j : Nat) : Nat :=
  ((List.range j).map fun k => (ws (wlo + k) &&& P.gw (P.M * v + wlo + k)).cpop.toNat).sum

theorem ncPS7_zero (P : TP) (ws : Nat → BitVec 64) (wlo v : Nat) : ncPS7 P ws wlo v 0 = 0 := rfl

theorem ncPS7_succ (P : TP) (ws : Nat → BitVec 64) (wlo v j : Nat) :
    ncPS7 P ws wlo v (j + 1) = ncPS7 P ws wlo v j + (ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop.toNat := by
  simp [ncPS7, List.range_succ]

theorem ncPS7_le (P : TP) (ws : Nat → BitVec 64) (wlo v : Nat) : ∀ j, ncPS7 P ws wlo v j ≤ 64 * j
  | 0 => by simp [ncPS7_zero]
  | j + 1 => by
    rw [ncPS7_succ]
    have := ncPS7_le P ws wlo v j
    have := BitVec.toNat_cpop_le (ws (wlo + j) &&& P.gw (P.M * v + wlo + j))
    omega

theorem ncPS7_win (P : TP) (ws : Nat → BitVec 64) (wlo wn v : Nat) :
    ncPS7 P ws wlo v wn = winCount P.par ws wlo wn v := rfl

theorem ncPS7_two (P : TP) (ws : Nat → BitVec 64) (wlo v k : Nat) :
    ncPS7 P ws wlo v (k + 2) = ncPS7 P ws wlo v k + (ws (wlo + k) &&& P.gw (P.M * v + wlo + k)).cpop.toNat
      + (ws (wlo + (k + 1)) &&& P.gw (P.M * v + wlo + (k + 1))).cpop.toNat := by
  rw [ncPS7_succ, ncPS7_succ]

/-- `NcKeep` without `rdi` (the window count clobbers `rdi`, `rsi`). -/
def NcKeepW (d d' : MachineData) : Prop :=
  d'.regs.rsp = d.regs.rsp ∧ d'.regs.r8 = d.regs.r8 ∧
    d'.regs.r9 = d.regs.r9 ∧ d'.regs.r10 = d.regs.r10 ∧ d'.regs.r11 = d.regs.r11 ∧
    d'.regs.r12 = d.regs.r12 ∧ d'.regs.r13 = d.regs.r13 ∧ d'.regs.r14 = d.regs.r14 ∧
    d'.regs.r15 = d.regs.r15 ∧ d'.regs.rbx = d.regs.rbx ∧ d'.regs.rbp = d.regs.rbp ∧
    d'.dmem = d.dmem ∧ d'.rom = d.rom ∧ d'.df = d.df

theorem NcKeepW.refl (d : MachineData) : NcKeepW d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem NcKeepW.trans {d1 d2 d3 : MachineData} (h1 : NcKeepW d1 d2) (h2 : NcKeepW d2 d3) :
    NcKeepW d1 d3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14⟩

theorem NcKeep.toW {d d' : MachineData} (h : NcKeep d d') : NcKeepW d d' :=
  h.2

theorem NcKeepW.at {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeepW d d') (ha : At t P s fr d) : At t P s fr d' :=
  ha.ncCongr h.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1

theorem NcKeepW.mapN {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeepW d d') (hN : MapN P sp ws fr d) : MapN P sp ws fr d' :=
  hN.ncCongr h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1

omit [WellFormedLayout t3Prog] in
theorem t9_addr (X : BitVec 64) (a b o : Nat) (k : Int64) (hk : k.toInt = ((8 * o : Nat) : Int))
    (hb : b ≤ a) (ha : 8 * (a + o) < 2^64) :
    X + BitVec.ofNat 64 (8 * a) + BitVec.ofInt 64 ((-BitVec.ofNat 64 b).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 k.toInt = X + BitVec.ofNat 64 (8 * (a - b + o)) := by
  rw [nc_negaddr X a b hb (by omega), hk, BitVec.ofInt_natCast, BitVec.add_assoc, nc_add]
  congr 2; omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t9_blkA (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j + 2 ≤ wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      st.pc = tA 374 ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) ∧
      st.data.regs.rcx = d.regs.rcx ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, tA 366⟩ := by
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hsum := ncPS7_le P s.ws wlo v j
  have hc1 := BitVec.toNat_cpop_le (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j))
  obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp
    rw [h13, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp
    rw [hrdx, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F3, hF3⟩ := ws_load ha.mem (i := wlo + (j + 1)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    tsimp
    rw [h13, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F4, hF4⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 1)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    tsimp
    rw [hrdx, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 4
  tactic =>
  rename_i a _ b _ c _ w _
  have ha' : a = (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop := by
    simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  have hb' : b = (s.ws (wlo + (j + 1)) &&& P.gw (P.M * v + wlo + (j + 1))).cpop := by
    simp (config := {zetaDelta := true}) only [b, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  have hw : w = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) := by
    simp (config := {zetaDelta := true}) only [w, c, ha', hb', hrax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [nc_addpop _ _ (by omega), nc_addpop _ _ (by omega), ncPS7_two P s.ws wlo v j]
  clear_value a b c w; subst hw
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t9_blkB (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j + 2 ≤ wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      st.pc = tA 385 ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) ∧
      st.data.regs.rcx = d.regs.rcx ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, tA 376⟩ := by
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hsum := ncPS7_le P s.ws wlo v j
  have hc1 := BitVec.toNat_cpop_le (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j))
  obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp
    rw [h13, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp
    rw [hrdx, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F3, hF3⟩ := ws_load ha.mem (i := wlo + (j + 1)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    tsimp
    rw [h13, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F4, hF4⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 1)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    tsimp
    rw [hrdx, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 4
  tactic =>
  rename_i a _ b _ c _ w _
  have ha' : a = (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop := by
    simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  have hb' : b = (s.ws (wlo + (j + 1)) &&& P.gw (P.M * v + wlo + (j + 1))).cpop := by
    simp (config := {zetaDelta := true}) only [b, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  have hw : w = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) := by
    simp (config := {zetaDelta := true}) only [w, c, ha', hb', hrax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [nc_addpop _ _ (by omega), nc_addpop _ _ (by omega), ncPS7_two P s.ws wlo v j]
  clear_value a b c w; subst hw
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t9_blkC (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j + 2 + 2 ≤ wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      st.pc = tA 393 ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2 + 2)) ∧
      st.data.regs.rcx = d.regs.rcx ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, tA 385⟩ := by
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hsum := ncPS7_le P s.ws wlo v (j + 2)
  have hc1 := BitVec.toNat_cpop_le (s.ws (wlo + (j + 2)) &&& P.gw (P.M * v + wlo + (j + 2)))
  obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + (j + 2)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp
    rw [h13, hrcx, t9_addr _ _ _ 2 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 2)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp
    rw [hrdx, hrcx, t9_addr _ _ _ 2 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F3, hF3⟩ := ws_load ha.mem (i := wlo + (j + 2 + 1)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    tsimp
    rw [h13, hrcx, t9_addr _ _ _ 3 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F4, hF4⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 2 + 1)) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    tsimp
    rw [hrdx, hrcx, t9_addr _ _ _ 3 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 4
  tactic =>
  rename_i a _ b _ c _ w _
  have ha' : a = (s.ws (wlo + (j + 2)) &&& P.gw (P.M * v + wlo + (j + 2))).cpop := by
    simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  have hb' : b = (s.ws (wlo + (j + 2 + 1)) &&& P.gw (P.M * v + wlo + (j + 2 + 1))).cpop := by
    simp (config := {zetaDelta := true}) only [b, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  have hw : w = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2 + 2)) := by
    simp (config := {zetaDelta := true}) only [w, c, ha', hb', hrax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [nc_addpop _ _ (by omega), nc_addpop _ _ (by omega), ncPS7_two P s.ws wlo v (j + 2)]
  clear_value a b c w; subst hw
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [WellFormedLayout t3Prog] in
theorem t9_b8 : ∀ r, r < 256 → (((BitVec.ofNat 8 r &&& 1#8) == BitVec.zero 8) = decide (r % 2 = 0) ∧
    ((BitVec.ofNat 8 r &&& 2#8) == BitVec.zero 8) = decide (r % 4 < 2)) := by
  decide +kernel

omit [WellFormedLayout t3Prog] in
theorem t9_tb (x : Nat) (hx : x < 2 ^ 64) :
    ((BitVec.ofNat 8 (-BitVec.ofNat 64 x).toNat &&& 1#8) == BitVec.zero 8) = decide (x % 2 = 0) ∧
    ((BitVec.ofNat 8 (-BitVec.ofNat 64 x).toNat &&& 2#8) == BitVec.zero 8) =
      decide (x % 4 = 0 ∨ x % 4 = 3) := by
  have e : BitVec.ofNat 8 (-BitVec.ofNat 64 x).toNat = BitVec.ofNat 8 ((-BitVec.ofNat 64 x).toNat % 256) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨h1, h2⟩ := t9_b8 ((-BitVec.ofNat 64 x).toNat % 256) (Nat.mod_lt _ (by decide))
  have hn : (-BitVec.ofNat 64 x).toNat = (2 ^ 64 - x % 2 ^ 64) % 2 ^ 64 := by
    simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]
  rw [e, h1, h2, hn]
  constructor <;> simp only [decide_eq_decide] <;> omega

/-- A label takes no space: its address is the next directive's. -/
theorem t9_label (k : Nat) (l : String) (h : t3Prog[k]? = some (.label l)) : tA k = tA (k + 1) := by
  have hc : t3Prog.toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  show t3Prog.toExecutable.addrOf k = t3Prog.toExecutable.addrOf (k + 1)
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

theorem t9_wdone : tA 395 = tA kNWst := t9_label 395 "L409e76" (by decide)

theorem t9_cpop1 (x : BitVec 64) : x.cpop = BitVec.ofNat 64 (0 + x.cpop.toNat) := by
  have := BitVec.toNat_cpop_le x
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t9_wlead (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hw0 : 0 < wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 wn)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 0)
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((∃ j, j < wn ∧ (wn - j) % 2 = 0 ∧ st.pc = tA 363 ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j) ∧
          st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j)) ∨
        (st.pc = tA kNWst ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v wn))) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, tA 356⟩ := by
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hw64 : wn < 2 ^ 64 := by omega
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hz : (w == BitVec.zero 8) = decide (wn % 2 = 0) := by
    simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    exact (t9_tb wn hw64).1
  clear_value w
  sym =>
  kstep 1
  tactic =>
  by_cases he : wn % 2 = 0
  · simp only [hz, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨0, hw0, by omega, rfl, hrax, by rw [Nat.sub_zero]; exact hrcx⟩, rfl,
      NcKeepW.refl d⟩
  · simp only [hz, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    have hrcx0 : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - 0) := by rw [Nat.sub_zero]; exact hrcx
    obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + 0) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp
      rw [h13, hrcx0, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + 0) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp
      rw [hrdx, hrcx0, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 2
    tactic =>
    rename_i a _ w st
    have ha' : a = BitVec.ofNat 64 (ncPS7 P s.ws wlo v 1) := by
      simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      rw [show (1 : Nat) = 0 + 1 from rfl, ncPS7_succ, ncPS7_zero]
      exact t9_cpop1 _
    have hw : w = -BitVec.ofNat 64 (wn - 1) := by
      simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      exact nc_negsucc _ hw0 (by omega)
    have hz2 : st.zf = decide (wn - 1 = 0) := by
      simp (config := {zetaDelta := true}) only [st, hw]; exact nc_neg_zero (by omega)
    clear_value a w st; subst ha' hw
    sym =>
    kstep 1
    tactic =>
    by_cases h1 : wn - 1 = 0
    · simp only [hz2, decide_eq_true h1, ↓reduceIte]
      have e : wn = 1 := by omega
      subst e
      exact .done _ ⟨Or.inr ⟨t9_wdone, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
    · simp only [hz2, decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨1, by omega, by omega, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [WellFormedLayout t3Prog] in
theorem t9_negadd (a k : Nat) (h : k ≤ a) (h' : a < 2^63) :
    BitVec.ofNat 64 k + -BitVec.ofNat 64 a = -BitVec.ofNat 64 (a - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2^64 by omega), Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show a - k < 2^64 by omega)]
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t9_w2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j < wn) (he : (wn - j) % 2 = 0)
    (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((∃ j', j' < wn ∧ (wn - j') % 4 = 0 ∧ st.pc = tA kNWord ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j') ∧
          st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j')) ∨
        (st.pc = tA kNWst ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v wn))) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, tA 363⟩ := by
  have hMl := hF.Mlt
  have hw64 : wn - j < 2 ^ 64 := by omega
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hz : (w == BitVec.zero 8) = decide ((wn - j) % 4 = 0 ∨ (wn - j) % 4 = 3) := by
    simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    exact (t9_tb (wn - j) hw64).2
  clear_value w
  sym =>
  kstep 1
  tactic =>
  by_cases h4 : (wn - j) % 4 = 0
  · simp only [hz, decide_eq_true (Or.inl h4), ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨j, hj, h4, rfl, hrax, hrcx⟩, rfl, NcKeepW.refl d⟩
  · simp only [hz, decide_eq_false (show ¬((wn - j) % 4 = 0 ∨ (wn - j) % 4 = 3) by omega),
      Bool.false_eq_true, ↓reduceIte]
    refine eventually_trans _ _ _ _ (t9_blkA t P s fr _ v j wlo wn (ha.ncCongr rfl rfl rfl rfl) hF hv
      (by omega) hwin hrcx hrax hrdx h13) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk⟩
    simp only at hpc hax hcx hdx hk
    obtain rfl : pc1 = tA 374 := hpc
    have hcx1 : d1.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) := by rw [hcx]; exact hrcx
    sym =>
    kstep 1
    tactic =>
    rename_i w st
    have hw : w = -BitVec.ofNat 64 (wn - (j + 2)) := by
      simp (config := {zetaDelta := true}) only [w, hcx1, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      rw [t9_negadd _ _ (by omega) (by omega), Nat.sub_sub]
    have hz : st.zf = decide (wn - (j + 2) = 0) := by
      simp (config := {zetaDelta := true}) only [st, hw]; exact nc_neg_zero (by omega)
    clear_value w st; subst hw
    sym =>
    kstep 1
    tactic =>
    by_cases h0 : wn - (j + 2) = 0
    · simp only [hz, decide_eq_true h0, ↓reduceIte]
      have e : j + 2 = wn := by omega
      subst e
      exact .done _ ⟨Or.inr ⟨t9_wdone, hax⟩, hdx, hk.trans (NcKeepW.refl _)⟩
    · simp only [hz, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨j + 2, by omega, by omega, rfl, hax, rfl⟩, hdx, hk.trans (NcKeepW.refl _)⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t9_w4 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j < wn) (h4 : (wn - j) % 4 = 0)
    (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((j + 4 < wn ∧ st.pc = tA kNWord) ∨ (j + 4 = wn ∧ st.pc = tA kNWst)) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 4)) ∧
      st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - (j + 4)) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, tA kNWord⟩ := by
  have hMl := hF.Mlt
  refine eventually_trans _ _ _ _ (t9_blkB t P s fr d v j wlo wn ha hF hv (by omega) hwin hrcx hrax
    hrdx h13) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk⟩
  simp only at hpc hax hcx hdx hk
  obtain rfl : pc1 = tA 385 := hpc
  have hcx1 : d1.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) := by rw [hcx]; exact hrcx
  refine eventually_trans _ _ _ _ (t9_blkC t P s fr d1 v j wlo wn (hk.at ha) hF hv (by omega) hwin hcx1
    hax (by rw [hdx]; exact hrdx) (by rw [hk.2.2.2.2.2.2.1]; exact h13)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hax2, hcx2, hdx2, hk2⟩
  simp only at hpc2 hax2 hcx2 hdx2 hk2
  obtain rfl : pc2 = tA 393 := hpc2
  have hcx3 : d2.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) := by rw [hcx2]; exact hcx1
  have hk3 := hk.trans hk2
  sym =>
  kstep 1
  tactic =>
  rename_i w st
  have hw : w = -BitVec.ofNat 64 (wn - (j + 4)) := by
    simp (config := {zetaDelta := true}) only [w, hcx3, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [t9_negadd _ _ (by omega) (by omega), Nat.sub_sub]
  have hz : st.zf = decide (wn - (j + 4) = 0) := by
    simp (config := {zetaDelta := true}) only [st, hw]; exact nc_neg_zero (by omega)
  clear_value w st; subst hw
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : wn - (j + 4) = 0
  · simp only [hz, decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨Or.inr ⟨by omega, t9_wdone⟩, hax2, rfl, hdx2.trans hdx, hk3.trans (NcKeepW.refl _)⟩
  · simp only [hz, decide_eq_false h0, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, hax2, rfl, hdx2.trans hdx, hk3.trans (NcKeepW.refl _)⟩

theorem t9_window (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hF : Fx P) (v wlo wn : Nat)
    (hv : v < P.n) (hwin : wlo + wn ≤ P.M) :
    ∀ (k j : Nat) (d : MachineData), wn - j = k → j < wn → (wn - j) % 4 = 0 → At t P s fr d →
      d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j) →
      d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)) →
      d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn)) →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNWst ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v wn) ∧
        st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, tA kNWord⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro j d hk hj h4 ha hrcx hrax hrdx h13
    refine eventually_trans _ _ _ _ (t9_w4 t P s fr d v j wlo wn ha hF hv hj h4 hwin hrcx
      hrax hrdx h13) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk1⟩
    simp only at hax hcx hdx
    rcases hpc with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
    · obtain rfl : pc1 = tA kNWord := hpc
      refine eventually_weaken _ _ _ _ ?_ (ih (wn - (j + 4)) (by omega) (j + 4) d1 rfl hlt (by omega)
        (hk1.at ha) hcx hax (by rw [hdx]; exact hrdx) (by rw [hk1.2.2.2.2.2.2.1]; exact h13))
      rintro st ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3.trans hdx, hk1.trans h4⟩
    · obtain rfl : pc1 = tA kNWst := hpc
      subst heq
      exact .done _ ⟨rfl, hax, hdx, hk1⟩

end Track3.Refine
