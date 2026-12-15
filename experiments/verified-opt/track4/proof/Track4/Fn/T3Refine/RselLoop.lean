import Track4.Fn.T3Refine.NcCountBlocks
import Track4.Fn.T3Refine.RselLayout
import Track4.Fn.T3Refine.RselPop

/-!
# The single-word count loop (iteration 12, DM-S1 + DM-M1) in `t3_rsel`

In mode 2 (`ncMode sp = 2`) every member's count is one masked word:
`popcnt(g[M lab[i] + w] & mask)` with `rbx = g + 8 w`, `r13 = mask` (`rs_mode2`, from
`vcount_pair_word` / `vcount_win1`). The loop at `.Lrs_loop` (`sA 12`):

* the first member (`rs_cnt` at `sA 12`, `rs_first`): `r10 = r11 = count`;
* `.Lrs_eq` (`sA 23`, `rs_cnt` at `sA 24`, `rs_eqtail`): while each count equals the first,
  the min and max are unchanged (DM-M1); on a different count, into `.Lrs_mm1` (`sA 44`);
* `.Lrs_mm` (`sA 37`, `rs_cnt` at `sA 38`, `rs_mmtail`): the `cmov` min/max.

Both exits jump back to `.Ln_counted` (`jmp_cnt1`, `jmp_cnt2`). `rs_loop` ends in `RsEnd`, the
count-loop invariant after the last member (`t7_end` takes it from there).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Mode 2's registers: one word `w`, one mask, and every `vcount` is that word's popcount. -/
theorem rs_mode2 {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d : MachineData}
    (hm : ModeRegs P sp ws fr d) (hS : SpOk P sp) (hF : Fx P) (h2 : ncMode sp = 2) :
    ∃ w mask, w < P.M ∧ d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * w) ∧
      d.regs.r13.toBitVec = mask ∧ d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M) ∧
      ∀ v, vcount P.par ws sp v = (P.gw (P.M * v + w) &&& mask).cpop.toNat := by
  have hnM := hF.nM
  unfold ModeRegs at hm
  cases hp : sp.pair
  · have hw1 : sp.wn = 1 := by
      by_cases hw : sp.wn = 1
      · exact hw
      · simp [ncMode, hp, hw] at h2
    rw [if_neg (by simp [hp]), if_pos hw1] at hm
    refine ⟨sp.wlo, ws sp.wlo, by have := hS.win; omega, hm.2.1, hm.2.2.1, hm.2.2.2, fun v => ?_⟩
    rw [vcount_win1 _ _ _ hp hw1, TP.par_g, TP.par_m]
  · have he : sp.v1 / 64 = sp.v2 / 64 := by
      by_cases hw : sp.v1 / 64 = sp.v2 / 64
      · exact hw
      · simp [ncMode, hp, hw] at h2
    rw [if_pos hp, if_pos he] at hm
    refine ⟨sp.v1 / 64, bit sp.v1 ||| bit sp.v2, by have := hS.v1; omega, hm.2.1,
      hm.2.2.1, hm.2.2.2, fun v => ?_⟩
    rw [vcount_pair_word _ _ _ hp he, TP.par_g, TP.par_m]

theorem NcKeepD.trans {d1 d2 d3 : MachineData} (h1 : NcKeepD d1 d2) (h2 : NcKeepD d2 d3) :
    NcKeepD d1 d3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10⟩

theorem NcKeepD.refl (d : MachineData) : NcKeepD d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rs_cpopN (x : BitVec 64) : x.cpop = BitVec.ofNat 64 x.cpop.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem rs_low32 (x : BitVec 64) : (BitVec.setWidth 32 x.cpop).toInt = (x.cpop.toNat : Int) := by
  have h := BitVec.toNat_cpop_le x
  have e := nc_low32n (c := x.cpop.toNat) (by omega)
  rw [← rs_cpopN] at e; exact e

theorem rs_toInt64 {y : Int} (h1 : -2^63 ≤ y) (h2 : y < 2^63) : (BitVec.ofInt 64 y).toInt = y := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

section
variable [WellFormedLayout t3rselProg]

/-- A label of `t3_rsel` takes no space. -/
theorem rs_label (k : Nat) (l : String) (h : t3rselProg[k]? = some (.label l)) : sA k = sA (k + 1) := by
  have hc : t3rselProg.toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  show t3rselProg.toExecutable.addrOf k = t3rselProg.toExecutable.addrOf (k + 1)
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

theorem rs_l23 : sA 23 = sA 24 := rs_label 23 "L40ac22" (by decide)
theorem rs_l37 : sA 37 = sA 38 := rs_label 37 "L40ac4c" (by decide)
theorem rs_l44 : sA 44 = sA 45 := rs_label 44 "L40ac64" (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **A count block** (`sA k`, `k ∈ {12, 24, 38}`, three identical copies):
`rax = popcnt(g[M lab[i] + w] & mask)`, stored to `count[i]`. -/
theorem rs_cnt (k : Nat) (hk : k = 12 ∨ k = 24 ∨ k = 38) (t : MachineData) (P : TP) (s : St)
    (fr : SF → Int) (d : MachineData) (i v w : Nat) (mask : BitVec 64)
    (ha : At t P s fr d) (hF : Fx P) (hi : i < P.n) (hvn : v < P.n) (hlv : s.lab i = v) (hw : w < P.M)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h12 : d.regs.r12.toBitVec = P.pl)
    (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * w))
    (h13 : d.regs.r13.toBitVec = mask) (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M)) :
    Eventually (step1 t3rselProg.toExecutable) (fun st => st.pc = sA (k + 6) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (P.gw (P.M * v + w) &&& mask).cpop.toNat ∧
      At t P { s with count := upd s.count i ((P.gw (P.M * v + w) &&& mask).cpop.toNat : Int) } fr st.data ∧
      st.data.regs.r8 = d.regs.r8 ∧ st.data.regs.r10 = d.regs.r10 ∧ st.data.regs.r11 = d.regs.r11 ∧
      NcKeepD d st.data)
      ⟨d, sA k⟩ := by
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hc64 := BitVec.toNat_cpop_le (P.gw (P.M * v + w) &&& mask)
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  obtain ⟨F1, hG⟩ := g_load ha.mem (i := P.M * v + w) (by omega)
  have hm1 := count_store ha.mem hi ((P.gw (P.M * v + w) &&& mask).cpop.toNat : Int)
  rcases hk with rfl | rfl | rfl <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [h12, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
    sym =>
    kstep 1
    tactic =>
    rename_i p _ _ _ _ _
    have hp' : p = BitVec.ofNat 64 (8 * (P.M * v)) := by
      simp (config := {zetaDelta := true}) only [p, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        hbp, hlv, BitVec.ofInt_natCast, nc_mul]
      congr 1
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm v, Nat.mul_assoc]
    clear_value p; subst hp'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
      congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 2
    tactic =>
    rename_i a _ c _
    have hc' : c = BitVec.ofNat 64 (P.gw (P.M * v + w) &&& mask).cpop.toNat := by
      simp (config := {zetaDelta := true}) only [c, a, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h13]
    clear_value a c; subst hc'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (count_load ha.mem hi).choose_spec ?_
      tsimp; rw [h14, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [h14, h8, idx_addrK 4 i (by omega), ← cellAddr, rs_low32]
    exact .done _ ⟨rfl, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- After the first count (`sA 18`): `r10 = r11 = c`, `++i`, on to `.Lrs_eq` or out. -/
theorem rs_first (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i c cell2 : Nat) (ha : At t P s fr d) (hi : i ≤ cell2) (hc2 : cell2 < 2 ^ 62)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3rselProg.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = sA 23) ∨ (cell2 < i + 1 ∧ st.pc = sA 37 + -3522)) ∧
      At t P s fr st.data ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      st.data.regs.r10.toBitVec = BitVec.ofNat 64 c ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 c ∧
      NcKeepD d st.data)
      ⟨d, sA 18⟩ := by
  have hi1 : i + 1 < 2 ^ 63 := by omega
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (i + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h8]; exact nc_succ i
  clear_value w; subst hw
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hg : (!st.zf && (st.sf == st.of)) = decide (cell2 < i + 1) := by
    simp (config := {zetaDelta := true}) only [h9, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hic : cell2 < i + 1
  · simp only [hg, decide_eq_true hic, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨Or.inr ⟨hic, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using hax
  · simp only [hg, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    refine .done _ ⟨Or.inl ⟨by omega, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using hax

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lrs_eq`'s test** (`sA 30`, DM-M1): a count equal to the first (`r10`) leaves the min and
max alone (`++i`, on or out); a different count goes to the `cmov` tail `.Lrs_mm1`. -/
theorem rs_eqtail (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i c c0 cell2 : Nat) (ha : At t P s fr d) (hi : i ≤ cell2) (hc2 : cell2 < 2 ^ 62)
    (hc : c < 2 ^ 62) (hc0 : c0 < 2 ^ 62)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 c0) :
    Eventually (step1 t3rselProg.toExecutable) (fun st =>
      ((c = c0 ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
          ((i + 1 ≤ cell2 ∧ st.pc = sA 23) ∨ (cell2 < i + 1 ∧ st.pc = sA 37 + -3522))) ∨
        (c ≠ c0 ∧ st.pc = sA 44 ∧ st.data.regs.r8 = d.regs.r8)) ∧
      At t P s fr st.data ∧ st.data.regs.rax = d.regs.rax ∧ st.data.regs.r10 = d.regs.r10 ∧
      st.data.regs.r11 = d.regs.r11 ∧ NcKeepD d st.data)
      ⟨d, sA 30⟩ := by
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hc263 : cell2 < 2 ^ 63 := by omega
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hz : st.zf = decide (c0 = c) := by
    simp (config := {zetaDelta := true}) only [h10, hax, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    exact nc_zf (by omega) (by omega)
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases he : c0 = c
  · simp only [hz, decide_eq_true he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (i + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h8]; exact nc_succ i
    clear_value w; subst hw
    sym =>
    kstep 1
    kstep 0
    tactic =>
    rename_i w st
    have hle : ((st.sf != st.of) || st.zf) = decide (((i + 1 : Nat) : Int) ≤ cell2) := by
      have := cond_le64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 cell2)
      rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
      rw [← this]
      simp (config := {zetaDelta := true}) only [st, w, h9, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hc263]
    clear_value st w
    sym =>
    kstep 1
    tactic =>
    by_cases hic : ((i + 1 : Nat) : Int) ≤ cell2
    · simp only [hle, decide_eq_true hic, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨he.symm, rfl, Or.inl ⟨by omega, rfl⟩⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      exact .done _ ⟨Or.inl ⟨he.symm, rfl, Or.inr ⟨Nat.lt_of_not_le (fun h => hic (Int.ofNat_le.mpr h)), rfl⟩⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hz, decide_eq_false he, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨Or.inr ⟨fun e => he e.symm, rfl, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lrs_mm1`** (`sA 44`): the `cmov` min/max, `++i`, back to `.Lrs_mm` or out. -/
theorem rs_mmtail (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i c cell2 : Nat) (bminI bmaxI : Int) (ha : At t P s fr d) (hi : i ≤ cell2)
    (hc2 : cell2 < 2 ^ 62) (hc : c < 2 ^ 62)
    (hb1 : 0 ≤ bminI ∧ bminI ≤ 2147483647) (hb2 : -1 ≤ bmaxI ∧ bmaxI ≤ 2147483647)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 bminI)
    (h11 : d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI) :
    Eventually (step1 t3rselProg.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = sA 37) ∨ (cell2 < i + 1 ∧ st.pc = sA 53 + -3573)) ∧
      At t P s fr st.data ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      st.data.regs.r10.toBitVec = BitVec.ofInt 64 (min bminI (c : Int)) ∧
      st.data.regs.r11.toBitVec = BitVec.ofInt 64 (max bmaxI (c : Int)) ∧ NcKeepD d st.data)
      ⟨d, sA 44⟩ := by
  have hbm : -2^63 ≤ bminI ∧ bminI < 2^63 := by omega
  have hbx : -2^63 ≤ bmaxI ∧ bmaxI < 2^63 := by omega
  have hc63 : c < 2^63 := by omega
  have hi1 : i + 1 < 2^63 := by omega
  have hc263 : cell2 < 2^63 := by omega
  sym =>
  kstep 4
  tactic =>
  rename_i w1 st1 w2 w3 st2 w4
  have hw2 : w2 = BitVec.ofInt 64 (min bminI (c : Int)) := by
    have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
    have hmI : (BitVec.ofInt 64 bminI).toInt = bminI := rs_toInt64 hbm.1 hbm.2
    simp (config := {zetaDelta := true}) only [w2, w1, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      h10, hax]
    simp only [cond_g64]
    simp only [hcI, hmI]
    by_cases hlt : (c : Int) < bminI
    · rw [if_pos (by simpa using hlt), Int.min_eq_right (by omega)]; simp
    · rw [if_neg (by simpa using hlt), Int.min_eq_left (by omega)]
  have hw4 : w4 = BitVec.ofInt 64 (max bmaxI (c : Int)) := by
    have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
    have hxI : (BitVec.ofInt 64 bmaxI).toInt = bmaxI := rs_toInt64 hbx.1 hbx.2
    simp (config := {zetaDelta := true}) only [w4, w3, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      h11, hax]
    simp only [cond_l64]
    simp only [hcI, hxI]
    by_cases hlt : bmaxI < (c : Int)
    · rw [if_pos (by simpa using hlt), Int.max_eq_right (by omega)]; simp
    · rw [if_neg (by simpa using hlt), Int.max_eq_left (by omega)]
  clear_value w1 st1 w2 w3 st2 w4
  subst hw2 hw4
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (i + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h8]; exact nc_succ i
  clear_value w; subst hw
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : ((st.sf != st.of) || st.zf) = decide (((i + 1 : Nat) : Int) ≤ cell2) := by
    have := cond_le64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 cell2)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, h9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hc263]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hic : ((i + 1 : Nat) : Int) ≤ cell2
  · simp only [hle, decide_eq_true hic, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨Or.inr ⟨Nat.lt_of_not_le (fun h => hic (Int.ofNat_le.mpr h)), rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The end of the single-word loop: on the way back to `.Ln_counted` (`jmp_cnt1`, `jmp_cnt2`)
with the count loop's invariant after the last member. -/
def RsEnd (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  (st.pc = sA 37 + -3522 ∨ st.pc = sA 53 + -3573) ∧ ∃ (cnt : Nat → Int) (bminI bmaxI : Int),
    NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (cell2 + 1) cnt bminI bmaxI ∧
    At t P { s0 with count := cnt } fr st.data ∧ MapN P sp s0.ws fr st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧
    st.data.regs.r10.toBitVec = BitVec.ofInt 64 bminI ∧ st.data.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI

/-- One member's count block (`sA k`) in model terms: `c = vcount … lab[i]`, the invariant's step. -/
theorem rs_member (k : Nat) (hk : k = 12 ∨ k = 24 ∨ k = 38) (t : MachineData) (P : TP) (sp : Spl)
    (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (hS : SpOk P sp) (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n)
    (hc2 : cell2 < P.n) (h2 : ncMode sp = 2) (i : Nat) (cnt : Nat → Int) (bminI bmaxI : Int)
    (d : MachineData) (hi : i ≤ cell2)
    (hCI : NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt bminI bmaxI)
    (ha : At t P { s0 with count := cnt } fr d) (hN : MapN P sp s0.ws fr d)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3rselProg.toExecutable) (fun st => st.pc = sA (k + 6) ∧ ∃ c : Nat,
      c ≤ P.n + 1 ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 c ∧
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (i + 1) (upd cnt i (c : Int))
        (min bminI (c : Int)) (max bmaxI (c : Int)) ∧
      At t P { s0 with count := upd cnt i (c : Int) } fr st.data ∧
      st.data.regs.r8 = d.regs.r8 ∧ st.data.regs.r10 = d.regs.r10 ∧ st.data.regs.r11 = d.regs.r11 ∧
      NcKeepD d st.data)
      ⟨d, sA k⟩ := by
  obtain ⟨hc, hCI'⟩ := hCI.step hi hF.nlt
  obtain ⟨w, mask, hw, hbx, h13, hbp, hv⟩ := rs_mode2 hN.mode hS hF h2
  have hin : i < P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hin
  have hlv : s0.lab i = (((s0.lab i).toNat : Nat) : Int) := by omega
  refine eventually_weaken _ _ _ _ ?_ (rs_cnt k hk t P { s0 with count := cnt } fr d i (s0.lab i).toNat
    w mask ha hF hin (by omega) hlv hw h8 hN.r12 hN.r14 hbx h13 hbp)
  rintro st ⟨hpc, hax, ha', h8', h10', h11', hk'⟩
  rw [← hv] at hax ha'
  exact ⟨hpc, _, hc, hax, hCI', ha', h8', h10', h11', hk'⟩

set_option maxRecDepth 100000 in
/-- **`.Lrs_mm`** (`sA 37`): the general min/max loop. -/
theorem rs_mm (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) (hc2 : cell2 < P.n) (h2 : ncMode sp = 2) :
    ∀ (m i : Nat) (cnt : Nat → Int) (bminI bmaxI : Int) (d : MachineData),
      cell2 + 1 - i = m → i ≤ cell2 →
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt bminI bmaxI →
      At t P { s0 with count := cnt } fr d → MapN P sp s0.ws fr d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.r10.toBitVec = BitVec.ofInt 64 bminI →
      d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI →
      Eventually (step1 t3rselProg.toExecutable) (RsEnd t P sp s0 fr cell1 cell2 r) ⟨d, sA 37⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  intro m
  induction m with
  | zero => intro i _ _ _ _ hm hi; omega
  | succ m ih =>
    intro i cnt bminI bmaxI d hm hi hCI ha hN h8 h9 h10 h11
    obtain ⟨hb1, hb1', hb2, hb2'⟩ := hCI.ranges hnl
    rw [rs_l37]
    refine eventually_trans _ _ _ _ (rs_member 38 (by omega) t P sp s0 fr cell1 cell2 r hF hS hlab hc2 h2
      i cnt bminI bmaxI d hi hCI ha hN h8) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, c, hc, hax, hCI', ha1, h81, h101, h111, hk1⟩
    obtain rfl : pc1 = sA 44 := hpc1
    refine eventually_trans _ _ _ _ (rs_mmtail t P _ fr d1 i c cell2 bminI bmaxI ha1 hi (by omega)
      (by omega) ⟨hb1, hb1'⟩ ⟨hb2, by omega⟩ (by rw [h81]; exact h8) (by rw [hk1.2.1]; exact h9) hax
      (by rw [h101]; exact h10) (by rw [h111]; exact h11)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, ha2, h82, h102, h112, hk2⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hk1.trans hk2
    have hN2 : MapN P sp s0.ws fr d2 := hN.ncCongr k3 k5 k7 k4 k6 k8
    rcases hpc2 with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
    · simp only at hpc; subst hpc
      exact ih (i + 1) _ _ _ d2 (by omega) hlt hCI' ha2 hN2 h82 (by rw [k2]; exact h9) h102 h112
    · simp only at hpc; subst hpc
      have hie : i + 1 = cell2 + 1 := by omega
      rw [hie] at hCI'
      exact .done _ ⟨Or.inr rfl, _, _, _, hCI', ha2, hN2, by rw [k2]; exact h9, h102, h112⟩

set_option maxRecDepth 100000 in
/-- **`.Lrs_eq`** (`sA 23`, DM-M1): while the counts equal the first count `c0`. -/
theorem rs_eq (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) (hc2 : cell2 < P.n) (h2 : ncMode sp = 2)
    (c0 : Nat) :
    ∀ (m i : Nat) (cnt : Nat → Int) (d : MachineData),
      cell2 + 1 - i = m → i ≤ cell2 →
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt (c0 : Int) (c0 : Int) →
      At t P { s0 with count := cnt } fr d → MapN P sp s0.ws fr d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.r10.toBitVec = BitVec.ofNat 64 c0 → d.regs.r11.toBitVec = BitVec.ofNat 64 c0 →
      Eventually (step1 t3rselProg.toExecutable) (RsEnd t P sp s0 fr cell1 cell2 r) ⟨d, sA 23⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  intro m
  induction m with
  | zero => intro i _ _ _ hm hi; omega
  | succ m ih =>
    intro i cnt d hm hi hCI ha hN h8 h9 h10 h11
    obtain ⟨hb1, hb1', hb2, hb2'⟩ := hCI.ranges hnl
    rw [rs_l23]
    refine eventually_trans _ _ _ _ (rs_member 24 (by omega) t P sp s0 fr cell1 cell2 r hF hS hlab hc2 h2
      i cnt _ _ d hi hCI ha hN h8) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, c, hc, hax, hCI', ha1, h81, h101, h111, hk1⟩
    obtain rfl : pc1 = sA 30 := hpc1
    refine eventually_trans _ _ _ _ (rs_eqtail t P _ fr d1 i c c0 cell2 ha1 hi (by omega) (by omega)
      (by omega) (by rw [h81]; exact h8) (by rw [hk1.2.1]; exact h9) hax (by rw [h101]; exact h10)) ?_
    rintro ⟨d2, pc2⟩ ⟨hor, ha2, hax2, h102, h112, hk2⟩
    have hk12 := hk1.trans hk2
    have ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hk12
    have hN2 : MapN P sp s0.ws fr d2 := hN.ncCongr k3 k5 k7 k4 k6 k8
    rcases hor with ⟨hce, h82, hpc⟩ | ⟨hne, hpc, h82⟩
    · rw [hce, Int.min_self, Int.max_self] at hCI'
      rw [hce] at ha2
      rcases hpc with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
      · simp only at hpc; subst hpc
        exact ih (i + 1) _ d2 (by omega) hlt hCI' ha2 hN2 h82 (by rw [k2]; exact h9)
          (by rw [h102, h101]; exact h10) (by rw [h112, h111]; exact h11)
      · simp only at hpc; subst hpc
        have hie : i + 1 = cell2 + 1 := by omega
        rw [hie] at hCI'
        exact .done _ ⟨Or.inl rfl, _, _, _, hCI', ha2, hN2, by rw [k2]; exact h9,
          by rw [h102, h101, h10, BitVec.ofInt_natCast], by rw [h112, h111, h11, BitVec.ofInt_natCast]⟩
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (rs_mmtail t P _ fr d2 i c cell2 c0 c0 ha2 hi (by omega) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [h82, h81]; exact h8) (by rw [k2]; exact h9)
        (by rw [hax2]; exact hax) (by rw [h102, h101, h10, BitVec.ofInt_natCast])
        (by rw [h112, h111, h11, BitVec.ofInt_natCast])) ?_
      rintro ⟨d3, pc3⟩ ⟨hpc3, ha3, h83, h103, h113, hk3⟩
      obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := hk12.trans hk3
      have hN3 : MapN P sp s0.ws fr d3 := hN.ncCongr j3 j5 j7 j4 j6 j8
      rcases hpc3 with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
      · simp only at hpc; subst hpc
        exact rs_mm t P sp s0 fr cell1 cell2 r hF hS hlab hc2 h2 _ (i + 1) _ _ _ d3 rfl hlt hCI' ha3 hN3 h83
          (by rw [j2]; exact h9) h103 h113
      · simp only at hpc; subst hpc
        have hie : i + 1 = cell2 + 1 := by omega
        rw [hie] at hCI'
        exact .done _ ⟨Or.inr rfl, _, _, _, hCI', ha3, hN3, by rw [j2]; exact h9, h103, h113⟩

/-- **The single-word count loop** (`.Lrs_loop`, `sA 12`): from the count loop's start
(`i = cell1`) to `RsEnd`. -/
theorem rs_loop (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) (hc2 : cell2 < P.n) (h12 : cell1 < cell2)
    (h2 : ncMode sp = 2) (cnt : Nat → Int) (bminI bmaxI : Int) (d : MachineData)
    (hCI : NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r cell1 cnt bminI bmaxI)
    (hb : bminI = 2147483647 ∧ bmaxI = -1)
    (ha : At t P { s0 with count := cnt } fr d) (hN : MapN P sp s0.ws fr d)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) :
    Eventually (step1 t3rselProg.toExecutable) (RsEnd t P sp s0 fr cell1 cell2 r) ⟨d, sA 12⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  refine eventually_trans _ _ _ _ (rs_member 12 (by omega) t P sp s0 fr cell1 cell2 r hF hS hlab hc2 h2
    cell1 cnt bminI bmaxI d (by omega) hCI ha hN h8) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, c, hc, hax, hCI', ha1, h81, h101, h111, hk1⟩
  obtain rfl : pc1 = sA 18 := hpc1
  obtain ⟨rfl, rfl⟩ := hb
  rw [show min (2147483647 : Int) (c : Int) = c by omega, show max (-1 : Int) (c : Int) = c by omega] at hCI'
  refine eventually_trans _ _ _ _ (rs_first t P _ fr d1 cell1 c cell2 ha1 (by omega) (by omega)
    (by rw [h81]; exact h8) (by rw [hk1.2.1]; exact h9) hax) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, ha2, h82, h102, h112, hk2⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hk1.trans hk2
  have hN2 : MapN P sp s0.ws fr d2 := hN.ncCongr k3 k5 k7 k4 k6 k8
  rcases hpc with ⟨hlt, hpc⟩ | ⟨hgt, _⟩
  · simp only at hpc; subst hpc
    exact rs_eq t P sp s0 fr cell1 cell2 r hF hS hlab hc2 h2 c _ (cell1 + 1) _ d2 rfl hlt hCI' ha2 hN2 h82
      (by rw [k2]; exact h9) h102 h112
  · omega

end

end Track3.Refine
