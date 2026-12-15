import Track4.Fn.T3Refine.NcCountT1

/-!
# The iteration-7 count loops: the blocks (K4)

* `t7_split` (`.Ln_split`): `S_CELL1`, `S_NEXT`, `rdi = bucket`, `r10 = 0x7fffffff`, `r11 = -1`,
  the `S_MODE` test, to `.Ln_pelem` or `.Ln_welem`;
* `t7_pcount` (`.Ln_pelem` to the `count[i]` store `kNPst`): the pair bits;
* `t7_wcount` (`.Ln_welem` to `kNWst`): the window popcount (`t7_window`, the `.Ln_word` loop);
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
theorem t7_split (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 : Nat) (nx : Int) (ha : At t P s fr d) (hN : MapN P sp fr d) (hc1 : cell1 < 2147483648) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      st.pc = tA (if sp.pair then kNPelem else kNWelem) ∧
      At t P s (ncFr fr cell1 nx) st.data ∧ st.data.regs.rdi.toBitVec = P.pB ∧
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
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .bucket) ?_
    tsimp; exact slot_eq ha.rsp .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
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
  have hz : st.zf = decide (sp.pair = false) := by
    have hm := hN.mode
    unfold ModeRegs at hm
    cases hp : sp.pair <;> simp only [hp, ↓reduceIte] at hm <;>
      simp (config := {zetaDelta := true}) only [st, w, nc_ofInt8, setF, reduceCtorEq, ↓reduceIte, hm.1] <;> decide
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  have hfx := (ha.fix.set .cell1 rfl (cell1 : Int)).set .next rfl nx
  cases hp : sp.pair
  · simp only [hz, hp, decide_true, ↓reduceIte, Bool.false_eq_true]
    refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm, hfx⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    simp [nc_ofInt8, setF, ha.fix.bucket]
  · simp only [hz, hp, decide_false, Bool.true_eq_false, ↓reduceIte, Bool.not_false]
    refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm, hfx⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    simp [nc_ofInt8, setF, ha.fix.bucket]

abbrev kNPst : Nat := 345       -- pair mode: `movl %eax, (%r14,%r8,4)` (after the count)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_pcount (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (i v : Nat) (ha : At t P s fr d) (hN : MapN P sp fr d) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = true) (hi : i < P.n)
    (hvn : v < P.n) (hlv : s.lab i = v)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) :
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
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte] at hm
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
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .stride) ?_
    tsimp; exact slot_eq ha.rsp .stride rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hrd : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (s.lab i)).toNat).toNat *
      BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr SF.stride))) = BitVec.ofNat 64 (8 * (P.M * v)) := by
    simp only [Track4.Fn.ofNat_toNat_bv, nc_ofInt8, ha.fix.stride, hlv, BitVec.ofInt_natCast, nc_mul]
    congr 1; rw [Nat.mul_comm v, Nat.mul_assoc]
  simp only [hrd]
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
    · simp [h12]
      by_cases e1 : P.gw (P.M * v + sp.v1 / 64) &&& bit sp.v1 = 0#64 <;> simp [e1, beq_false_of_ne]
    · simp [h12]
      by_cases e1 : P.gw (P.M * v + sp.v1 / 64) &&& bit sp.v1 = 0#64 <;>
        by_cases e2 : P.gw (P.M * v + sp.v2 / 64) &&& bit sp.v2 = 0#64 <;>
        simp [e1, e2, beq_false_of_ne]
  clear_value w; subst hw
  exact .done _ ⟨rfl, rfl, NcKeep.refl d⟩

theorem t7_toInt_ofInt64 {y : Int} (h1 : -2^63 ≤ y) (h2 : y < 2^63) : (BitVec.ofInt 64 y).toInt = y := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

abbrev kNWst : Nat := 400       -- window mode: `movl %eax, (%r14,%r8,4)` (after `.Ln_word`)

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


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_word_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn sum : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j < wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 sum)
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) (hsum : sum ≤ 64 * j) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((j + 1 < wn ∧ st.pc = tA kNWord) ∨ (j + 1 = wn ∧ st.pc = tA kNWst)) ∧
      st.data.regs.rax.toBitVec =
        BitVec.ofNat 64 (sum + (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop.toNat) ∧
      st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - (j + 1)) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeep d st.data)
      ⟨d, tA kNWord⟩ := by
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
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
  sym =>
  kstep 3
  tactic =>
  rename_i _ w2 _ w1 _ w _
  have hw2 : w2 = (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop := by
    simp (config := {zetaDelta := true}) only [w2, nc_ofInt8, wd, BitVec.ofInt_toInt,
      Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  clear_value w2; subst hw2
  have hw1 : w1 = BitVec.ofNat 64 (sum + (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop.toNat) := by
    simp (config := {zetaDelta := true}) only [w1, hrax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    exact nc_addpop _ _ (by omega)
  clear_value w1; subst hw1
  have hw : w = -BitVec.ofNat 64 (wn - (j + 1)) := by
    simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [nc_negsucc _ (by omega) (by omega), Nat.sub_sub]
  clear_value w; subst hw
  rename_i st
  have hz : st.zf = decide (wn - (j + 1) = 0) := by
    simp (config := {zetaDelta := true}) only [st]; exact nc_neg_zero (by omega)
  clear_value st
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : wn - (j + 1) = 0
  · simp only [hz, decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨Or.inr ⟨by omega, rfl⟩, rfl, rfl, rfl, NcKeep.refl d⟩
  · simp only [hz, decide_eq_false h0, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, rfl, rfl, rfl, NcKeep.refl d⟩

theorem t7_window (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hF : Fx P) (v wlo wn : Nat)
    (hv : v < P.n) (hwin : wlo + wn ≤ P.M) :
    ∀ (k j : Nat) (d : MachineData), wn - j = k → j < wn → At t P s fr d →
      d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j) →
      d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)) →
      d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn)) →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNWst ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v wn) ∧
        st.data.regs.rdx = d.regs.rdx ∧ NcKeep d st.data)
      ⟨d, tA kNWord⟩ := by
  intro k
  induction k with
  | zero => intro j d hk hj; omega
  | succ k ih =>
    intro j d hk hj ha hrcx hrax hrdx h13
    refine eventually_trans _ _ _ _ (t7_word_step t P s fr d v j wlo wn _ ha hF hv hj hwin hrcx
      hrax hrdx h13 (ncPS7_le P s.ws wlo v j)) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk1⟩
    simp only at hax hcx hdx
    rw [← ncPS7_succ] at hax
    rcases hpc with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
    · obtain rfl : pc1 = tA kNWord := hpc
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) d1 (by omega) hlt (hk1.at ha) hcx hax
        (by rw [hdx]; exact hrdx) (by rw [hk1.2.2.2.2.2.2.2.1]; exact h13))
      rintro st ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3.trans hdx, hk1.trans h4⟩
    · obtain rfl : pc1 = tA kNWst := hpc
      subst heq
      exact .done _ ⟨rfl, hax, hdx, hk1⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_wcount (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (i v : Nat) (ha : At t P s fr d) (hN : MapN P sp fr d) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hi : i < P.n)
    (hvn : v < P.n) (hlv : s.lab i = v)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNWst ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp v) ∧ NcKeep d st.data)
      ⟨d, tA kNWelem⟩ := by
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte, Bool.false_eq_true] at hm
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
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .stride) ?_
    tsimp; exact slot_eq ha.rsp .stride rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 3
  tactic =>
  rename_i x _ w _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  have hw : w = P.g + BitVec.ofNat 64 (8 * (P.M * v + sp.wlo + sp.wn)) := by
    simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      nc_ofInt8, ha.fix.stride, hlv, BitVec.ofInt_natCast, hm.2.1, nc_mul, BitVec.add_assoc, nc_add]
    have e : v * (8 * P.M) = 8 * (P.M * v) := by rw [Nat.mul_comm v, Nat.mul_assoc]
    rw [e]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  clear_value w; subst hw
  refine eventually_weaken _ _ _ _ ?_ (t7_window t P s fr hF v sp.wlo sp.wn hvn hS.win
    (sp.wn - 0) 0 _ rfl (hS.wn hp) (ha.ncCongr rfl rfl rfl rfl) (by rw [Nat.sub_zero]; exact hm.2.2.2)
    rfl rfl hm.2.2.1)
  rintro st ⟨h1, h2, h3, h4⟩
  refine ⟨h1, ?_, NcKeep.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩ h4⟩
  rw [h2, ncPS7_win]; simp [vcount, hp]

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
