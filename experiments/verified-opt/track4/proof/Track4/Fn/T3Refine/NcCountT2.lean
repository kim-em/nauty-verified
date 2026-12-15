import Track4.Fn.T3Refine.NcCountW

/-!
# The iteration-7 count loops: the blocks (K4)

* `t7_split` (`.Ln_split`): `S_CELL1`, `S_NEXT`, `r10 = 0x7fffffff`, `r11 = -1`,
  the `S_MODE` test, to `.Ln_pelem` (after `rdi = stride`) or `.Ln_welem`;
* `t7_pcount` (`.Ln_pelem` to the `count[i]` store `kNPst`): the pair bits (`imul %rdi`);
* `t7_wcount` (`.Ln_welem` to `kNWst`): the window popcount (`imul %rbp`; `t9_wlead`, `t9_w2`,
  `t9_window` of `NcCountW`);
* `t7_ptail`, `t7_wtail`: `count[i] = cnt`, the `cmov` min/max, `++i`, back to the loop head
  or on to `.Ln_counted`.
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
/-- **`.Ln_split`** (iteration 12): the `S_MODE` dispatch `cmpq $1; jb .Ln_welem; ja .Ln_s2`:
modes 0 and 1 to their loop heads, mode 2 by `.Ln_s2`'s `jmp .Lrs_loop` to `t3_rsel`. -/
theorem t7_split (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 : Nat) (nx : Int) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d) (hc1 : cell1 < 2147483648) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((ncMode sp ≠ 2 ∧ st.pc = tA (if sp.pair then kNPelem else kNWelem)) ∨
        (ncMode sp = 2 ∧ st.pc = tA 350 + 3635)) ∧
      At t P s (ncFr fr cell1 nx) st.data ∧
      (ncMode sp = 1 → st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M)) ∧
      st.data.regs.r10.toBitVec = BitVec.ofInt 64 2147483647 ∧
      st.data.regs.r11.toBitVec = BitVec.ofInt 64 (-1) ∧
      st.data.regs.r8 = d.regs.r8 ∧ st.data.regs.r9 = d.regs.r9 ∧
      st.data.regs.r12 = d.regs.r12 ∧ st.data.regs.r13 = d.regs.r13 ∧
      st.data.regs.r14 = d.regs.r14 ∧ st.data.regs.r15 = d.regs.r15 ∧ st.data.regs.rbx = d.regs.rbx ∧
      st.data.regs.rbp = d.regs.rbp)
      ⟨d, tA kNSplit⟩ := by
  have h1 := fr_load ha.mem SF.cell1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp SF.cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h8, toInt_ofNat64 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load (fr_store' ha.mem ha.rsp .cell1 (k := 104) rfl _) .next) ?_
    tsimp; exact slot_eq ha.rsp .next rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h10, BitVec.toInt_ofInt, show nx.bmod (2 ^ 64) = nx by rw [Int.bmod_def]; obtain ⟨h1, h2⟩ := hnx; split <;> omega]
  have hm := fr_store' (fr_store' ha.mem ha.rsp .cell1 (k := 104) rfl (cell1 : Int)) ha.rsp .next (k := 112) rfl nx
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .mode) ?_
    tsimp; exact slot_eq ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i w st
  have hmo := hN.mode.mode_eq
  have hfx := (ha.fix.set .cell1 rfl (cell1 : Int)).set .next rfl nx
  have hcz : st.cf = decide (ncMode sp = 0) ∧ st.zf = decide (ncMode sp = 1) := by
    rcases ncMode_cases sp with h0 | h0 | h0 <;>
      simp (config := {zetaDelta := true}) only [st, w, nc_ofInt8, setF, reduceCtorEq, ↓reduceIte, hmo, h0] <;>
      decide
  clear_value st w
  rcases ncMode_cases sp with h0 | h0 | h0
  · -- mode 0: window
    have hp : sp.pair = false := by
      cases hq : sp.pair
      · rfl
      · simp only [ncMode, hq, ↓reduceIte] at h0; split at h0 <;> simp at h0
    have hcf : st.cf = true := by rw [hcz.1, h0]; decide
    sym =>
    kstep 1
    tactic =>
    simp only [hcf, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨by omega, by simp [hp]⟩, ⟨ha.rsp, ha.df, ha.rom, hm, hfx⟩,
      fun h => by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- mode 1: pair, two words
    have hp : sp.pair = true := by
      cases hq : sp.pair
      · simp only [ncMode, hq, Bool.false_eq_true, ↓reduceIte] at h0; split at h0 <;> simp at h0
      · rfl
    have hcf : st.cf = false := by rw [hcz.1, h0]; decide
    have hzf : st.zf = true := by rw [hcz.2, h0]; decide
    sym =>
    kstep 1
    tactic =>
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp only [hcf, hzf, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.false_and]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm .stride) ?_
      tsimp; exact slot_eq ha.rsp .stride rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    refine .done _ ⟨Or.inl ⟨by omega, by simp [hp]⟩, ⟨ha.rsp, ha.df, ha.rom, hm, hfx⟩, fun _ => ?_, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [nc_ofInt8, setF, ha.fix.stride]
    rw [← BitVec.ofInt_natCast]; congr 1
  · -- mode 2: `.Ln_s2`, `jmp .Lrs_loop`
    have hcf : st.cf = false := by rw [hcz.1, h0]; decide
    have hzf : st.zf = false := by rw [hcz.2, h0]; decide
    sym =>
    kstep 1
    tactic =>
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp only [hcf, hzf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.and_self, Bool.and_true, Bool.true_and]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨Or.inr ⟨h0, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, hm, hfx⟩, fun h => by omega, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev kNPst : Nat := 339       -- pair mode: `movl %eax, (%r14,%r8,4)` (after the count)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_pcount (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (i v : Nat) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = true) (hm2 : ncMode sp ≠ 2) (hi : i < P.n)
    (hvn : v < P.n) (hlv : s.lab i = v)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M)) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNPst ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp v) ∧ NcKeep d st.data)
      ⟨d, tA kNPelem⟩ := by
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  have hw : ¬ sp.v1 / 64 = sp.v2 / 64 := fun e => hm2 (by simp [ncMode, hp, e])
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte] at hm
  rw [if_neg hw] at hm
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hN.r12, h8, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
  sym =>
  kstep 1
  tactic =>
  rename_i w _ _ _ _ _
  have hrd : w = BitVec.ofNat 64 (8 * (P.M * v)) := by
    simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hdi,
      hlv, BitVec.ofInt_natCast, nc_mul]
    congr 1
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm v, Nat.mul_assoc]
  clear_value w; subst hrd
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hv1 : sp.v1 / 64 < P.M := by have := hS.v1; have := hF.nM; omega
  have hv2 : sp.v2 / 64 < P.M := by have := hS.v2; have := hF.nM; omega
  obtain ⟨F1, hF1⟩ := g_load ha.mem (i := P.M * v + sp.v1 / 64) (by omega)
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp
    rw [hm.2.1, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
    congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + sp.v2 / 64) (by omega)
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp
    rw [hm.2.2.2.1, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
    congr 2; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  rename_i x6 _ x4 _ _ _ w _
  have hx6 : x6 = 0#32 := by simp (config := {zetaDelta := true}) only [x6, BitVec.xor_self]
  have hx4 : x4 = 0#32 := by simp (config := {zetaDelta := true}) only [x4, BitVec.xor_self]
  clear_value x6 x4; subst hx6 hx4
  have hw : w = BitVec.ofNat 64 (vcount P.par s.ws sp v) := by
    simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      nc_setb, nc_setb', nc_ofInt8, wd, BitVec.ofInt_toInt, hm.2.2.1, hm.2.2.2.2, nc_add]
    simp only [vcount, hp, ↓reduceIte, adj, TP.par_m, TP.par_g]
    congr 1
    by_cases h12 : sp.v2 = sp.v1
    · exact absurd (by rw [h12]) hw
    · simp [h12]
      by_cases e1 : P.gw (P.M * v + sp.v1 / 64) &&& bit sp.v1 = 0#64 <;>
        by_cases e2 : P.gw (P.M * v + sp.v2 / 64) &&& bit sp.v2 = 0#64 <;>
        simp [e1, e2, beq_false_of_ne]
  clear_value w; subst hw
  exact .done _ ⟨rfl, rfl, NcKeep.refl d⟩

theorem t7_toInt_ofInt64 {y : Int} (h1 : -2^63 ≤ y) (h2 : y < 2^63) : (BitVec.ofInt 64 y).toInt = y := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

/-- What the count loops keep (not `rax`, `rcx`, `rdx`, `rsi`, `r8`, `r10`, `r11`, flags, memory). -/
def NcKeepC (d d' : MachineData) : Prop :=
  d'.regs.rdi = d.regs.rdi ∧ d'.regs.rsp = d.regs.rsp ∧
    d'.regs.r9 = d.regs.r9 ∧ d'.regs.r12 = d.regs.r12 ∧ d'.regs.r13 = d.regs.r13 ∧
    d'.regs.r14 = d.regs.r14 ∧ d'.regs.r15 = d.regs.r15 ∧ d'.regs.rbx = d.regs.rbx ∧
    d'.regs.rbp = d.regs.rbp ∧ d'.rom = d.rom ∧ d'.df = d.df

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_ptail (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i c cell2 : Nat) (bminI bmaxI : Int) (ha : At t P s fr d) (hF : Fx P) (hi : i ≤ cell2)
    (hc2 : cell2 < P.n) (hc : c ≤ P.n + 1)
    (hb1 : 0 ≤ bminI ∧ bminI ≤ 2147483647) (hb2 : -1 ≤ bmaxI ∧ bmaxI ≤ P.n + 1)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 bminI)
    (h11 : d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = tA kNPelem) ∨ (cell2 < i + 1 ∧ st.pc = tA kNCounted)) ∧
      At t P { s with count := upd s.count i (c : Int) } fr st.data ∧
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      st.data.regs.r10.toBitVec = BitVec.ofInt 64 (min bminI (c : Int)) ∧
      st.data.regs.r11.toBitVec = BitVec.ofInt 64 (max bmaxI (c : Int)) ∧ NcKeepC d st.data)
      ⟨d, tA kNPst⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  have hin : i < P.n := by omega
  have hbm : -2^63 ≤ bminI ∧ bminI < 2^63 := by omega
  have hbx : -2^63 ≤ bmaxI ∧ bmaxI < 2^63 := by omega
  have hc63 : c < 2^63 := by omega
  have hi1 : i + 1 < 2^63 := by omega
  have hc263 : cell2 < 2^63 := by omega
  obtain ⟨F2, hF2⟩ := count_load ha.mem hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h8, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h14, h8, hax, idx_addrK 4 i (by omega), ← cellAddr, nc_low32n (by omega)]
  have hm1 := count_store ha.mem hin c
  sym =>
  kstep 4
  tactic =>
  rename_i w1 st1 w2 w3 st2 w4
  have hw2 : w2 = BitVec.ofInt 64 (min bminI (c : Int)) := by
    have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
    have hmI : (BitVec.ofInt 64 bminI).toInt = bminI := t7_toInt_ofInt64 hbm.1 hbm.2
    simp (config := {zetaDelta := true}) only [w2, w1, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      h10, hax]
    simp only [cond_g64]
    simp only [hcI, hmI]
    by_cases hlt : (c : Int) < bminI
    · rw [if_pos (by simpa using hlt), Int.min_eq_right (by omega)]; simp
    · rw [if_neg (by simpa using hlt), Int.min_eq_left (by omega)]
  have hw4 : w4 = BitVec.ofInt 64 (max bmaxI (c : Int)) := by
    have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
    have hxI : (BitVec.ofInt 64 bmaxI).toInt = bmaxI := t7_toInt_ofInt64 hbx.1 hbx.2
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
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    have hic' : cell2 < i + 1 := by omega
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨Or.inr ⟨hic', rfl⟩, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_wcount (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (i v : Nat) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hm2 : ncMode sp ≠ 2) (hi : i < P.n)
    (hvn : v < P.n) (hlv : s.lab i = v)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNWst ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp v) ∧ NcKeepW d st.data)
      ⟨d, tA kNWelem⟩ := by
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  have hw1 : ¬ sp.wn = 1 := fun e => hm2 (by simp [ncMode, hp, e])
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte, Bool.false_eq_true] at hm
  rw [if_neg hw1] at hm
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hN.r12, h8, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
  sym =>
  kstep 4
  tactic =>
  rename_i p _ _ _ _ _ x _ w _
  have hp' : p = BitVec.ofNat 64 (8 * (P.M * v)) := by
    simp (config := {zetaDelta := true}) only [p, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.2.2.2.2, hlv, BitVec.ofInt_natCast, nc_mul]
    congr 1
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm v, Nat.mul_assoc]
  clear_value p; subst hp'
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  have hw : w = P.g + BitVec.ofNat 64 (8 * (P.M * v + sp.wlo + sp.wn)) := by
    simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hm.2.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  clear_value w; subst hw
  have hfin : ∀ st : MachineState, st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws sp.wlo v sp.wn) →
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp v) := by
    intro st h; rw [h, ncPS7_win]; simp [vcount, hp]
  refine eventually_trans _ _ _ _ (t9_wlead t P s fr _ v sp.wlo sp.wn (ha.ncCongr rfl rfl rfl rfl) hF hvn
    (hS.wn hp) hS.win hm.2.2.2.1 rfl rfl hm.2.2.1) ?_
  rintro ⟨d1, pc1⟩ ⟨hor, hdx1, hk1⟩
  simp only at hor hdx1 hk1
  have hk1 : NcKeepW d d1 := hk1
  have ha1 : At t P s fr d1 := hk1.at ha
  rcases hor with ⟨j, hj, he, hpc, hax, hcx⟩ | ⟨hpc, hax⟩
  · obtain rfl : pc1 = tA 363 := hpc
    refine eventually_trans _ _ _ _ (t9_w2 t P s fr d1 v j sp.wlo sp.wn ha1 hF hvn hj he hS.win hcx hax
      (by rw [hdx1]) (by rw [hk1.2.2.2.2.2.2.1]; exact hm.2.2.1)) ?_
    rintro ⟨d2, pc2⟩ ⟨hor2, hdx2, hk2⟩
    simp only at hor2 hdx2 hk2
    rcases hor2 with ⟨j', hj', h4, hpc2, hax2, hcx2⟩ | ⟨hpc2, hax2⟩
    · obtain rfl : pc2 = tA kNWord := hpc2
      refine eventually_weaken _ _ _ _ ?_ (t9_window t P s fr hF v sp.wlo sp.wn hvn hS.win _ j' d2 rfl hj' h4
        (hk2.at ha1) hcx2 hax2 (by rw [hdx2, hdx1])
        (by rw [hk2.2.2.2.2.2.2.1, hk1.2.2.2.2.2.2.1]; exact hm.2.2.1))
      rintro st ⟨h1, h2, _, h4⟩
      exact ⟨h1, hfin st h2, (hk1.trans hk2).trans h4⟩
    · obtain rfl : pc2 = tA kNWst := hpc2
      exact .done _ ⟨rfl, hfin _ hax2, hk1.trans hk2⟩
  · obtain rfl : pc1 = tA kNWst := hpc
    exact .done _ ⟨rfl, hfin _ hax, hk1⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_wtail (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i c cell2 : Nat) (bminI bmaxI : Int) (ha : At t P s fr d) (hF : Fx P) (hi : i ≤ cell2)
    (hc2 : cell2 < P.n) (hc : c ≤ P.n + 1)
    (hb1 : 0 ≤ bminI ∧ bminI ≤ 2147483647) (hb2 : -1 ≤ bmaxI ∧ bmaxI ≤ P.n + 1)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 bminI)
    (h11 : d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = tA kNWelem) ∨ (cell2 < i + 1 ∧ st.pc = tA kNCounted)) ∧
      At t P { s with count := upd s.count i (c : Int) } fr st.data ∧
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      st.data.regs.r10.toBitVec = BitVec.ofInt 64 (min bminI (c : Int)) ∧
      st.data.regs.r11.toBitVec = BitVec.ofInt 64 (max bmaxI (c : Int)) ∧ NcKeepC d st.data)
      ⟨d, tA kNWst⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  have hin : i < P.n := by omega
  have hbm : -2^63 ≤ bminI ∧ bminI < 2^63 := by omega
  have hbx : -2^63 ≤ bmaxI ∧ bmaxI < 2^63 := by omega
  have hc63 : c < 2^63 := by omega
  have hi1 : i + 1 < 2^63 := by omega
  have hc263 : cell2 < 2^63 := by omega
  obtain ⟨F2, hF2⟩ := count_load ha.mem hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h8, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h14, h8, hax, idx_addrK 4 i (by omega), ← cellAddr, nc_low32n (by omega)]
  have hm1 := count_store ha.mem hin c
  sym =>
  kstep 4
  tactic =>
  rename_i w1 st1 w2 w3 st2 w4
  have hw2 : w2 = BitVec.ofInt 64 (min bminI (c : Int)) := by
    have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
    have hmI : (BitVec.ofInt 64 bminI).toInt = bminI := t7_toInt_ofInt64 hbm.1 hbm.2
    simp (config := {zetaDelta := true}) only [w2, w1, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      h10, hax]
    simp only [cond_g64]
    simp only [hcI, hmI]
    by_cases hlt : (c : Int) < bminI
    · rw [if_pos (by simpa using hlt), Int.min_eq_right (by omega)]; simp
    · rw [if_neg (by simpa using hlt), Int.min_eq_left (by omega)]
  have hw4 : w4 = BitVec.ofInt 64 (max bmaxI (c : Int)) := by
    have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
    have hxI : (BitVec.ofInt 64 bmaxI).toInt = bmaxI := t7_toInt_ofInt64 hbx.1 hbx.2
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
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    have hic' : cell2 < i + 1 := by omega
    exact .done _ ⟨Or.inr ⟨hic', rfl⟩, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩

end Track3.Refine
