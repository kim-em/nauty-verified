import Track4.Fn.T3Refine.WeMm
import Track4.Fn.T3Refine.PwDiff

/-!
# `t3_we` (D16-WE2): `.Lwe_diff` (84..91) and `.Lwe_done` (114..116)

`we_diff`: the first count `c ≠ b` was stored; `S_LC := rdi` (the longcode), `rdi = b`,
`S_CELL1 := cell1`, `S_NEXT := next`, `r8 = i`, `r10 = r11 = b`, on to `.Lwe_mm` (92).
`we_done`: `S_LC := rdi`, `jmp .Ln_done`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine.Nc (RegK)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable [WellFormedLayout weProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lwe_diff`** (84..91). -/
theorem we_diff (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 b lc : Nat) (nx : Int) (ha : At t P s fr d) (hF : Fx P) (hc1 : cell1 < P.n)
    (hcb : s.count cell1 = b) (hb : b < 2 ^ 31) (hlc : lc < 2 ^ 31) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx)
    (h14 : d.regs.r14.toBitVec = P.pcnt) (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lc) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 92 ∧
      At t P s (ncFr (setF fr .lc (lc : Int)) cell1 nx) st.data ∧
      st.data.regs.r8 = d.regs.rsi ∧
      st.data.regs.r10.toBitVec = BitVec.ofNat 64 b ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 b ∧
      RegK [.rdi, .r8, .r10, .r11] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, wA 84⟩ := by
  have hnl := hF.nlt
  have hbI : I32 (s.count cell1) := by rw [hcb]; constructor <;> omega
  rw [we_label 84 "L40be69" (by decide)]
  have h1 := fr_load ha.mem .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hdi, toInt_ofNat64 (by omega)]
  have hm1 := fr_store' ha.mem ha.rsp .lc (k := 8) rfl (lc : Int)
  obtain ⟨F, hF1⟩ := count_load hm1 hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx _ hbI]
  simp only [hcb, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .cell1) ?_
    tsimp; exact slot_eq ha.rsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h8, toInt_ofNat64 (by omega)]
  have hm2 := fr_store' hm1 ha.rsp .cell1 (k := 104) rfl (cell1 : Int)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 .next) ?_
    tsimp; exact slot_eq ha.rsp .next rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h10, BitVec.toInt_ofInt, show nx.bmod (2 ^ 64) = nx by
    rw [Int.bmod_def]; obtain ⟨h1, h2⟩ := hnx; split <;> omega]
  have hm3 := fr_store' hm2 ha.rsp .next (k := 112) rfl nx
  have hfx := ((ha.fix.set .lc rfl (lc : Int)).set .cell1 rfl (cell1 : Int)).set .next rfl nx
  sym =>
  kstep 3
  tactic =>
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm3, hfx⟩, rfl,
    by simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv],
    by simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv], by regk, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lwe_done`** (114..116): `S_LC := rdi`, `jmp .Ln_done`. -/
theorem we_done (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (lc : Nat)
    (ha : At t P s fr d) (hlc : lc < 2 ^ 31) (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lc) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 117 + -7718 ∧
      At t P s (setF fr .lc (lc : Int)) st.data ∧ st.data.regs = d.regs)
      ⟨d, wA 114⟩ := by
  rw [we_label 114 "L40becf" (by decide)]
  have h1 := fr_load ha.mem .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hdi, toInt_ofNat64 (by omega)]
  have hm1 := fr_store' ha.mem ha.rsp .lc (k := 8) rfl (lc : Int)
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix.set .lc rfl _⟩, rfl⟩

end Track3.Refine
