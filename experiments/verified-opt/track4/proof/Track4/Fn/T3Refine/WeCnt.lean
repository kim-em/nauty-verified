import Track4.Fn.T3Refine.WeHead
import Track4.Fn.T3Refine.WePure
import Track4.Fn.T3Refine.RcntWg
import Track4.Fn.T3Refine.NcRelink

/-!
# `t3_we` (D16-WE2): the two-word count block

`we_blk k` (31..41 and 100..110 with `j` in `r8`, 46..56 with `j` in `rsi`): with the window map
(`rbx = g + 8 (wlo + wn)`, `r13 = workset + 8 (wlo + wn)`, `r15 = -wn`, `rbp = 8 M`), the count of
`v = lab[j]` from the two end words of the window, stored at `count[j]`. With zero interior words
it is `vcount` (`we_vcount`).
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The two-word count block and store** (`k = 31, 46, 100`). -/
theorem we_blk (k : Nat) (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (d : MachineData) (j v : Nat) (hF : Fx P) (hS : SpOk P sp) (hp : sp.pair = false)
    (hw : 2 ≤ sp.wn) (hz : WeZero s.ws sp.wlo sp.wn) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d)
    (hj : j < P.n) (hvn : v < P.n) (hlv : s.lab j = v)
    (hk : (k = 31 ∧ d.regs.r8.toBitVec = BitVec.ofNat 64 j) ∨
      (k = 100 ∧ d.regs.r8.toBitVec = BitVec.ofNat 64 j) ∨
      (k = 46 ∧ d.regs.rsi.toBitVec = BitVec.ofNat 64 j)) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA (k + 11) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp v) ∧
      At t P { s with count := upd s.count j (vcount P.par s.ws sp v : Int) } fr st.data ∧
      RegK [.rax, .rcx, .rdx] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, wA k⟩ := by
  have hlab : 0 ≤ s.lab j ∧ s.lab j < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab j < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  unfold ModeRegs at hm
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm
  rw [if_neg (by omega)] at hm
  obtain ⟨_, hbx, h13, h15, hbp⟩ := hm
  have hwin := hS.win
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hvc := we_vcount P s.ws sp v hp hw hz
  have hvl : vcount P.par s.ws sp v ≤ 128 := by rw [hvc]; exact we_two_le _ _
  obtain ⟨F, hF1⟩ := lab_load ha.mem hj
  obtain ⟨G0, hG0⟩ := g_load ha.mem (i := P.M * v + sp.wlo) (by omega)
  obtain ⟨W0, hW0⟩ := ws_load ha.mem (i := sp.wlo) (by omega)
  obtain ⟨G1, hG1⟩ := g_load ha.mem (i := P.M * v + sp.wlo + (sp.wn - 1)) (by omega)
  obtain ⟨W1, hW1⟩ := ws_load ha.mem (i := sp.wlo + (sp.wn - 1)) (by omega)
  have hm1 := count_store ha.mem hj (vcount P.par s.ws sp v)
  obtain ⟨F2, hF2⟩ := count_load ha.mem hj
  rcases hk with ⟨rfl, h8⟩ | ⟨rfl, h8⟩ | ⟨rfl, h8⟩ <;> simp only [Nat.reduceAdd] <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hN.r12, h8, idx_addrK 4 j (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab j) ⟨by omega, hl2⟩]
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
    tactic =>
    rename_i w _
    have hw' : w = P.g + BitVec.ofNat 64 (8 * (P.M * v + sp.wlo + sp.wn)) := by
      simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hbx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
    clear_value w; subst hw'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG0 ?_
      tsimp
      rw [h15, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW0 ?_
      tsimp
      rw [h13, h15, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG1 ?_
      tsimp
      rw [rc_daddr _ _ 8 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW1 ?_
      tsimp
      rw [h13, rc_daddr _ _ 8 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 2
    tactic =>
    rename_i w _
    have hw' : w = BitVec.ofNat 64 (vcount P.par s.ws sp v) := by
      simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        nc_ofInt8, wd, BitVec.ofInt_toInt]
      rw [hvc, rc_pop2, BitVec.and_comm (P.gw _), BitVec.and_comm (P.gw _)]
      congr 1; omega
    clear_value w; subst hw'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp; rw [hN.r14, h8, idx_addrK 4 j (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hN.r14, h8, idx_addrK 4 j (by omega), ← cellAddr, nc_low32n (by omega)]
    exact .done _ ⟨rfl, rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, by regk, rfl, rfl⟩

end Track3.Refine
