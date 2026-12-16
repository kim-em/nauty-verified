import Track4.Fn.T3Refine.PwHead
import Track4.Fn.T3Refine.RcntBlk
import Track4.Fn.T3Refine.NcSplitBase

/-!
# `t3_pw` (D16-PW2): the pair count blocks

The two copies (at 12, index `r8`, and at 26, index `rsi`) of `t3_rcnt`'s pair block, with the
stride read from `S_STRIDE` (PW2) instead of `rdi`: `rax = [row bit v1] + [row bit v2]`, which is
`vcount` in pair mode with `v1`, `v2` in different words; then the store `count[j] = rax`.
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

variable [WellFormedLayout pwProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The pair count block and store** (12..21 with `j` in `r8`, 26..35 with `j` in `rsi`):
`count[j] = vcount (lab[j])`; only `rax`, `rcx`, `rdx` written. -/
theorem pw_blk (k : Nat) (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (d : MachineData) (j v : Nat) (hF : Fx P) (hS : SpOk P sp) (hp : sp.pair = true)
    (hm2 : ncMode sp ≠ 2) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d)
    (hj : j < P.n) (hvn : v < P.n) (hlv : s.lab j = v)
    (hk : (k = 12 ∧ d.regs.r8.toBitVec = BitVec.ofNat 64 j) ∨
      (k = 26 ∧ d.regs.rsi.toBitVec = BitVec.ofNat 64 j)) :
    Eventually (step1 pwProg.toExecutable) (fun st => st.pc = pA (k + 10) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp v) ∧
      At t P { s with count := upd s.count j (vcount P.par s.ws sp v : Int) } fr st.data ∧
      RegK [.rax, .rcx, .rdx] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, pA k⟩ := by
  have hlab : 0 ≤ s.lab j ∧ s.lab j < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab j < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  have hw : ¬ sp.v1 / 64 = sp.v2 / 64 := fun e => hm2 (by simp [ncMode, hp, e])
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte] at hm
  rw [if_neg hw] at hm
  have hvc : vcount P.par s.ws sp v ≤ 2 := by
    simp only [vcount, hp, ↓reduceIte]; split <;> split <;> omega
  obtain ⟨F, hF1⟩ := lab_load ha.mem hj
  have hMv : P.M * v + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  have hv1 : sp.v1 / 64 < P.M := by have := hS.v1; have := hF.nM; omega
  have hv2 : sp.v2 / 64 < P.M := by have := hS.v2; have := hF.nM; omega
  obtain ⟨G1, hG1⟩ := g_load ha.mem (i := P.M * v + sp.v1 / 64) (by omega)
  obtain ⟨G2, hG2⟩ := g_load ha.mem (i := P.M * v + sp.v2 / 64) (by omega)
  have hst := fr_load ha.mem .stride
  have hm1 := count_store ha.mem hj (vcount P.par s.ws sp v)
  obtain ⟨F2, hF2⟩ := count_load ha.mem hj
  rcases hk with ⟨rfl, h8⟩ | ⟨rfl, h8⟩ <;> simp only [Nat.reduceAdd] <;>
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
    case h_mem => tactic =>
      refine at_eq hst ?_
      tsimp; exact slot_eq ha.rsp .stride rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    intro _ _ _ _
    have hrd : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (s.lab j)).toNat).toNat *
        BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr SF.stride))) = BitVec.ofNat 64 (8 * (P.M * v)) := by
      simp only [Track4.Fn.ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.stride,
        BitVec.ofInt_natCast, hlv, nc_mul]
      congr 1
      first
      | (rw [Nat.mul_comm v, Nat.mul_assoc]; done)
      | (simp only [BitVec.toNat_ofNat]
         rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm v, Nat.mul_assoc]; done)
      | (simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm v, Nat.mul_assoc]; done)
      | (trace_state; omega)
    simp only [hrd]
    sym =>
    kstep 2
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG1 ?_
      tsimp
      rw [hm.2.1, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
      congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG2 ?_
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
