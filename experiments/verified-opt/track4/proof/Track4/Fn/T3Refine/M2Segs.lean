import Track4.Fn.T3Refine.RselLoop
import Track4.Fn.T3Refine.M2Disp
import Track4.Fn.T3Refine.NcSplitEntry
import Track4.Fn.T3Refine.NcELib

/-!
# The segments of `t3_m2` (iteration 16, M2)

Over `t3m2Prog` (`mA k`, directive `k`): `m2_entry` (`mA 0`, `r8 = r11 = 0`), `m2_re` (`.Lm_re`,
`rcx = S_LC`, `r15 = level`), `m2_head` (`.Lm_cell`: done / singleton / nonsingleton),
`m2_scanned` (`.Lm_scanned`, the singleton unlink), `m2_cnt0` / `m2_cnt1` (the two count blocks,
index `r8` resp. `rsi`), `m2_first`, `m2_eqtail` (`.Lm_eq`'s test), `m2_same` (`.Lm_same`: all
counts equal, the bucket, MASH and the cell-end stores), `m2_diff` (`.Lm_diff`, on to
`t3_rsel`'s `.Lrs_mm1`), `m2_done` (`.Lm_done`, `S_LC = rcx`, on to `.Ln_done`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList setF_ne)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem m2_ofNat64_toNat (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The state after `.Lm_same`. -/
def m2SameS (s : St) (cell1 cell2 c0 : Nat) (nx : Int) : St :=
  { s with bucket := upd s.bucket c0 ((cell2 + 1 - cell1 : Nat) : Int), count := upd (upd s.count cell1 nx) (cell1 + 1) cell2 }

section
variable [WellFormedLayout t3m2Prog]

/-- A label of `t3_m2` takes no space. -/
theorem m2_label (k : Nat) (l : String) (h : t3m2Prog[k]? = some (.label l)) : mA k = mA (k + 1) := by
  have hc : t3m2Prog.toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  show t3m2Prog.toExecutable.addrOf k = t3m2Prog.toExecutable.addrOf (k + 1)
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

theorem m2_l2 : mA 2 = mA 3 := m2_label 2 "L40bc06" (by decide)
theorem m2_l5 : mA 5 = mA 6 := m2_label 5 "L40bc10" (by decide)
theorem m2_l23 : mA 23 = mA 24 := m2_label 23 "L40bc57" (by decide)
theorem m2_l35 : mA 35 = mA 36 := m2_label 35 "L40bc7c" (by decide)
theorem m2_l49 : mA 49 = mA 50 := m2_label 49 "L40bcb3" (by decide)
theorem m2_l56 : mA 56 = mA 57 := m2_label 56 "L40bcc4" (by decide)
theorem m2_l66 : mA 66 = mA 67 := m2_label 66 "L40bcea" (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`t3_m2`'s entry** (`mA 0`): `xorl %r8d, %r8d; xorl %r11d, %r11d`. -/
theorem m2_entry (d : MachineData) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 2 ∧
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 0 ∧
      RegK [.r8, .r11] d st.data ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, mA 0⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, by regk, rfl, rfl, rfl⟩ <;>
    simp (config := { zetaDelta := true }) [BitVec.xor_self]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_re`** (`mA 2`): `rcx = S_LC`, `r15d = S_LEV`, on to `.Lm_cell`. -/
theorem m2_re (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (ha : At t P s fr d) (hlev : P.level < 2147483648) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 5 ∧
      st.data.regs.rcx.toBitVec = BitVec.ofInt 64 (fr .lc) ∧
      st.data.regs.r15.toBitVec = BitVec.ofNat 64 P.level ∧
      RegK [.rcx, .r15] d st.data ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, mA 2⟩ := by
  rw [m2_l2]
  have hfl0 := fr_load ha.mem .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl0 ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hfl1 := nc_low4 (fr_load ha.mem .lev)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl1 ?_
    tsimp; exact slot_eq ha.rsp .lev rfl
  case h_len => exact nc_low4_len _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, ?_, ?_, by regk, rfl, rfl, rfl⟩
  · simp only [nc_ofInt8]
  · simp only [nc_low4_val, ha.fix.lev]
    exact zx32_nat hlev

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_done`** (`mA 66`): `S_LC = rcx`, `jmp .Ln_done`. -/
theorem m2_done (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (lc : Nat) (ha : At t P s fr d) (hlc : lc < 2 ^ 62)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 lc) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 69 + -7233 ∧
      st.data.regs = d.regs ∧ At t P s (setF fr .lc (lc : Int)) st.data)
      ⟨d, mA 66⟩ := by
  rw [m2_l66]
  have hl0 := fr_load ha.mem .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl0 ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P s (setF fr .lc (lc : Int)) := by
    rw [← hdm]; tsimp; rw [hcx, toInt_ofNat64 (by omega)]
    exact fr_store' ha.mem ha.rsp .lc rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix.set .lc rfl _⟩⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_cell`'s head** (`mA 5`): `cell1 ≥ n` to `.Lm_done` (`mA 66`); else `r10 = count[cell1]`,
`rax = S_PTN`, at `mA 10`. -/
theorem m2_hd (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 : Nat) (ha : At t P s fr d) (hn : P.n < 1073741824)
    (hcI : ∀ i < P.n, I32 (s.count i)) (hc1 : cell1 < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st =>
      (¬ cell1 < P.n ∧ st.pc = mA 66 ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (cell1 < P.n ∧ st.pc = mA 10 ∧
        st.data.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
        st.data.regs.rax.toBitVec = P.pp ∧ RegK [.rax, .r10] d st.data ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, mA 5⟩ := by
  rw [m2_l5]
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
  have hfl2 := fr_load ha.mem .ptn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl2 ?_
    tsimp; exact slot_eq ha.rsp .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ (Or.inr ⟨hcl, rfl, rfl, ?_, by regk, rfl, rfl, rfl⟩)
  simp only [nc_ofInt8, ha.fix.ptn, BitVec.ofInt_toInt]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The `ptn[cell1]` test** (`mA 10`): `ptn[cell1] <= level` to `.Lm_scanned` (`mA 49`); else
`r9 = count[cell1+1]` and on to the first count block (`mA 13`). -/
theorem m2_ptn (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 : Nat) (ha : At t P s fr d) (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hc : cell1 < P.n) (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level)
    (hcI : ∀ i < P.n, I32 (s.count i))
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hax : d.regs.rax.toBitVec = P.pp)
    (h15 : d.regs.r15.toBitVec = BitVec.ofNat 64 P.level)
    (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st =>
      (s.ptn cell1 ≤ P.level ∧ st.pc = mA 49 ∧ st.data.regs = d.regs ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      ((P.level : Int) < s.ptn cell1 ∧ cell1 + 1 < P.n ∧ st.pc = mA 13 ∧
        st.data.regs = { d.regs with r9 := ⟨BitVec.ofInt 64 (s.count (cell1 + 1))⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, mA 10⟩ := by
  have hdx : d.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
    rw [h15, setWidth32_ofNat]
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hax, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hle : ((st.sf != st.of) || st.zf) = decide (s.ptn cell1 ≤ P.level) := by
    have := cond_le32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn cell1))))
      (BitVec.ofNat 32 P.level)
    rw [nc_toInt32 _ (hpI cell1 hc), toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hdx,
      nc_toInt32 _ (hpI cell1 hc), toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : s.ptn cell1 ≤ P.level
  · simp only [hle, decide_eq_true hp, ↓reduceIte]
    exact .done _ (Or.inl ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [hle, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
  have hc1 : cell1 + 1 < P.n := by
    rcases Nat.lt_or_ge (cell1 + 1) P.n with h | h
    · exact h
    · exfalso; apply hp; rw [show cell1 = P.n - 1 by omega]; exact hlast
  obtain ⟨F2, hF2⟩ := count_load ha.mem hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h8, addr_4p4 _ cell1 (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    nc_sx _ (hcI (cell1 + 1) hc1)]
  exact .done _ (Or.inr ⟨by omega, hc1, rfl, rfl, rfl, rfl, rfl⟩)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_scanned`** (`mA 49`, a singleton): `count[prev] = next` unless `cell1 = 0`,
`cell1 = next`, back to `.Lm_cell`. -/
theorem m2_scanned (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat) (next : Int) (ha : At t P s fr d) (hn : P.n < 1073741824)
    (hc1 : cell1 < P.n) (hp : prev < P.n) (hnx : I32 next)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 prev)
    (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st =>
      st.pc = mA 5 ∧ st.data.regs = { d.regs with r8 := d.regs.r10 } ∧
        At t P (if cell1 = 0 then s else { s with count := upd s.count prev next }) fr st.data)
      ⟨d, mA 49⟩ := by
  rw [m2_l49]
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 cell1 := by
    simp (config := {zetaDelta := true}) only [w, h8, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, BitVec.and_self]
  clear_value w; subst hw
  have hz := nc_zero (a := cell1) (by omega)
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : cell1 = 0
  · simp only [hz, decide_eq_true h0, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, rfl, by rw [if_pos h0]; exact ha.ncCongr rfl rfl rfl rfl⟩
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
    refine .done _ ⟨rfl, rfl, ?_⟩
    rw [if_neg h0]
    refine ⟨ha.rsp, ha.df, ha.rom, ?_, ha.fix⟩
    simp only
    rw [h14, h11, h10, idx_addrK 4 prev (by omega), ← cellAddr, nc_low32 _ hnx]
    exact count_store ha.mem hp next

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The first count block** (`mA 13`, index `r8`): `rax = popcnt(g[M lab[i] + w] & mask)`,
stored to `count[i]`. -/
theorem m2_cnt0 (t : MachineData) (P : TP) (s : St)
    (fr : SF → Int) (d : MachineData) (i v w : Nat) (mask : BitVec 64)
    (ha : At t P s fr d) (hF : Fx P) (hi : i < P.n) (hvn : v < P.n) (hlv : s.lab i = v) (hw : w < P.M)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h12 : d.regs.r12.toBitVec = P.pl)
    (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * w))
    (h13 : d.regs.r13.toBitVec = mask) (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M)) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 19 ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (P.gw (P.M * v + w) &&& mask).cpop.toNat ∧
      At t P { s with count := upd s.count i ((P.gw (P.M * v + w) &&& mask).cpop.toNat : Int) } fr st.data ∧
      RegK [.rax, .rdx] d st.data)
      ⟨d, mA 13⟩ := by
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
  sym =>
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
  exact .done _ ⟨rfl, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, by regk⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The `.Lm_eq` count block** (`mA 24`, index `rsi`): `rax = popcnt(g[M lab[i] + w] & mask)`,
stored to `count[i]`. -/
theorem m2_cnt1 (t : MachineData) (P : TP) (s : St)
    (fr : SF → Int) (d : MachineData) (i v w : Nat) (mask : BitVec 64)
    (ha : At t P s fr d) (hF : Fx P) (hi : i < P.n) (hvn : v < P.n) (hlv : s.lab i = v) (hw : w < P.M)
    (h8 : d.regs.rsi.toBitVec = BitVec.ofNat 64 i) (h12 : d.regs.r12.toBitVec = P.pl)
    (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * w))
    (h13 : d.regs.r13.toBitVec = mask) (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M)) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 30 ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (P.gw (P.M * v + w) &&& mask).cpop.toNat ∧
      At t P { s with count := upd s.count i ((P.gw (P.M * v + w) &&& mask).cpop.toNat : Int) } fr st.data ∧
      RegK [.rax, .rdx] d st.data)
      ⟨d, mA 24⟩ := by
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
  sym =>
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
  exact .done _ ⟨rfl, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, by regk⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- After the first count (`mA 19`): `rdi = c`, `rsi = i + 1`, on to `.Lm_eq` or `.Lm_same`. -/
theorem m2_first (d : MachineData) (i c cell2 : Nat) (hi : i ≤ cell2) (hc2 : cell2 < 2 ^ 62)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = mA 23) ∨ (cell2 < i + 1 ∧ st.pc = mA 35)) ∧
      st.data.regs.rdi.toBitVec = BitVec.ofNat 64 c ∧ st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      RegK [.rdi, .rsi] d st.data ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, mA 19⟩ := by
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hl : BitVec.ofNat 64 i + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 (i + 1) := by
    rw [show Int64.toInt 1 = 1 from by decide, show BitVec.ofInt 64 1 = 1#64 from rfl, ofNat64_add_one]
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hg : (!st.zf && (st.sf == st.of)) = decide (cell2 < i + 1) := by
    simp (config := {zetaDelta := true}) only [h9, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    tsimp
    rw [h8, hl, cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hic : cell2 < i + 1
  · simp only [hg, decide_eq_true hic, ↓reduceIte]
    refine .done _ ⟨Or.inr ⟨hic, rfl⟩, ?_, ?_, by regk, rfl, rfl, rfl⟩
    · simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using hax
    · tsimp; rw [h8, hl]
  · simp only [hg, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    refine .done _ ⟨Or.inl ⟨by omega, rfl⟩, ?_, ?_, by regk, rfl, rfl, rfl⟩
    · simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using hax
    · tsimp; rw [h8, hl]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_eq`'s test** (`mA 30`): a count equal to the first (`rdi`) goes on (`++i`, to
`.Lm_eq` or `.Lm_same`); a different count goes to `.Lm_diff` (`mA 56`). -/
theorem m2_eqtail (d : MachineData) (i c c0 cell2 : Nat) (hi : i ≤ cell2) (hc2 : cell2 < 2 ^ 62)
    (hc : c < 2 ^ 62) (hc0 : c0 < 2 ^ 62)
    (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 c0) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st =>
      ((c = c0 ∧ st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (i + 1) ∧
          ((i + 1 ≤ cell2 ∧ st.pc = mA 23) ∨ (cell2 < i + 1 ∧ st.pc = mA 35))) ∨
        (c ≠ c0 ∧ st.pc = mA 56 ∧ st.data.regs.rsi = d.regs.rsi)) ∧
      RegK [.rsi] d st.data ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, mA 30⟩ := by
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hc263 : cell2 < 2 ^ 63 := by omega
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hz : st.zf = decide (c0 = c) := by
    simp (config := {zetaDelta := true}) only [hdi, hax, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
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
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hsi]; exact nc_succ i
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
      exact .done _ ⟨Or.inl ⟨he.symm, rfl, Or.inl ⟨by omega, rfl⟩⟩, by regk, rfl, rfl, rfl⟩
    · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨he.symm, rfl, Or.inr ⟨Nat.lt_of_not_le (fun h => hic (Int.ofNat_le.mpr h)), rfl⟩⟩,
        by regk, rfl, rfl, rfl⟩
  · simp only [hz, decide_eq_false he, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨Or.inr ⟨fun e => he e.symm, rfl, rfl⟩, by regk, rfl, rfl, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_same`** (`mA 35`, all counts `c0`): `bucket[c0] = cell2 + 1 - cell1`,
`rcx = MASH(rcx, c0 + cell1)`, `count[cell1] = next`, `count[cell1+1] = cell2`, `prev = cell1`,
`cell1 = next`, back to `.Lm_cell`. -/
theorem m2_same (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 c0 lc : Nat) (nx : Int) (ha : At t P s fr d) (hn : P.n < 1073741824)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hc0 : c0 ≤ P.n + 1) (hnx : I32 nx)
    (hlc : lc < 2147483648)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 c0) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 lc) (h14 : d.regs.r14.toBitVec = P.pcnt) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 5 ∧
      At t P (m2SameS s cell1 cell2 c0 nx) fr st.data ∧
      st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (mash lc (c0 + cell1)) ∧
      st.data.regs.r8.toBitVec = BitVec.ofInt 64 nx ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 cell1 ∧
      RegK [.rax, .rcx, .rdx, .r8, .r11] d st.data)
      ⟨d, mA 35⟩ := by
  have hc1 : cell1 < P.n := by omega
  have hc1n : cell1 + 1 < P.n := by omega
  have hm := ha.mem
  rw [m2_l35]
  have hfl3 := fr_load hm .bucket
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl3 ?_
    tsimp; exact slot_eq ha.rsp .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_ofInt8, ha.fix.bucket,
    BitVec.ofInt_toInt]
  sym =>
  kstep 2
  tactic =>
  rename_i w2 _
  have hl9 : BitVec.ofNat 64 cell2 + BitVec.ofInt 64 (Int64.toInt 1) - BitVec.ofNat 64 cell1 =
      BitVec.ofNat 64 (cell2 + 1 - cell1) := by
    rw [show Int64.toInt 1 = 1 from by decide, show BitVec.ofInt 64 1 = 1#64 from rfl, ofNat64_add_one]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hw2 : w2 = BitVec.ofNat 64 (cell2 + 1 - cell1) := by
    simp (config := {zetaDelta := true}) only [w2, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    tsimp
    rw [h9, h8, hl9]
  clear_value w2; subst hw2
  obtain ⟨Fb, hFb⟩ := bucket_load hm (show c0 < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hdi, idx_addrK 4 c0 (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { s with bucket := upd s.bucket c0 ((cell2 + 1 - cell1 : Nat) : Int) } fr := by
    rw [← hdm]
    tsimp
    rw [hdi, idx_addrK 4 c0 (by omega), setWidth32_ofNat, toInt_ofNat32 (by omega)]
    exact bucket_store hm (show c0 < P.n + 2 by omega) _
  clear hdm
  sym =>
  kstep 4
  tactic =>
  rename_i x1 _ x2 _ x3 _
  have hv : BitVec.setWidth 64 x3 = BitVec.ofNat 64 (mash lc (c0 + cell1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, m2_ofNat64_toNat, hdi, h8, hcx, BitVec.ofInt_toInt]
    rw [lea1 c0 cell1 (by omega), ← BitVec.ofInt_natCast]
    exact mash_bv lc (c0 + cell1) (by omega) (by omega)
  clear_value x1 x2 x3
  rw [hv]
  obtain ⟨F, hF⟩ := count_load hm1 hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P { s with bucket := upd s.bucket c0 ((cell2 + 1 - cell1 : Nat) : Int), count := upd s.count cell1 nx } fr := by
    rw [← hdm]; tsimp
    rw [h14, h8, h10, idx_addrK 4 cell1 (by omega), ← cellAddr, nc_low32 _ hnx]
    exact count_store hm1 hc1 nx
  clear hdm
  obtain ⟨F2, hF2⟩ := count_load hm2 hc1n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h8, addr_4p4 _ cell1 (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ Body P (m2SameS s cell1 cell2 c0 nx) fr := by
    rw [← hdm]; tsimp
    rw [h14, h8, h9, ← addr_4p4 _ cell1 (by omega), nc_low32n (by omega)]
    exact count_store hm2 hc1n _
  clear hdm
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm3, ha.fix⟩, rfl, ?_, ?_, by regk⟩
  · simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using h10
  · simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using h8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_diff`** (`mA 56`): `S_LC = rcx`, `S_CELL1 = r8`, `S_NEXT = r10`, `r8 = rsi`,
`r10 = r11 = rdi`, `rsi = S_PTN`, `edx = S_LEV`, `jmp .Lrs_mm1`. -/
theorem m2_diff (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 lc : Nat) (nx : Int) (ha : At t P s fr d) (hlc : lc < 2 ^ 62) (hc1 : cell1 < 2 ^ 62)
    (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 lc) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 66 + -4230 ∧
      At t P s (ncFr (setF fr .lc (lc : Int)) cell1 nx) st.data ∧
      st.data.regs.r8 = d.regs.rsi ∧ st.data.regs.r10 = d.regs.rdi ∧ st.data.regs.r11 = d.regs.rdi ∧
      RegK [.rdx, .rsi, .r8, .r10, .r11] d st.data)
      ⟨d, mA 56⟩ := by
  have hm := ha.mem
  rw [m2_l56]
  have hfl4 := fr_load hm .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl4 ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P s (setF fr .lc (lc : Int)) := by
    rw [← hdm]; tsimp; rw [hcx, toInt_ofNat64 (by omega)]
    exact fr_store' hm ha.rsp .lc rfl _
  clear hdm
  have hfl5 := fr_load hm1 .cell1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl5 ?_
    tsimp; exact slot_eq ha.rsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P s (setF (setF fr .lc (lc : Int)) .cell1 (cell1 : Int)) := by
    rw [← hdm]; tsimp; rw [h8, toInt_ofNat64 (by omega)]
    exact fr_store' hm1 ha.rsp .cell1 rfl _
  clear hdm
  have hfl6 := fr_load hm2 .next
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl6 ?_
    tsimp; exact slot_eq ha.rsp .next rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ Body P s (ncFr (setF fr .lc (lc : Int)) cell1 nx) := by
    rw [← hdm]; tsimp; rw [h10, rs_toInt64 (by have := hnx.1; omega) (by have := hnx.2; omega)]
    exact fr_store' hm2 ha.rsp .next rfl _
  clear hdm
  sym =>
  kstep 3
  tactic =>
  have hfl7 := fr_load hm3 .ptn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl7 ?_
    tsimp; exact slot_eq ha.rsp .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hfl8 := nc_low4 (fr_load hm3 .lev)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfl8 ?_
    tsimp; exact slot_eq ha.rsp .lev rfl
  case h_len => exact nc_low4_len _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  have hfix : FrFix t P (ncFr (setF fr .lc (lc : Int)) cell1 nx) :=
    ((ha.fix.set .lc rfl _).set .cell1 rfl _).set .next rfl _
  refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm3, hfix⟩, rfl, rfl, rfl, by regk⟩

end

end Track3.Refine.Nc
