import Track4.Fn.T3Refine.NcCountW

/-!
# The iteration-7 count loops: the blocks (K4)

* `t7_split` (`.Ln_split`): `S_CELL1`, `S_NEXT`, `r10 = 0x7fffffff`, `r11 = -1`,
  the `S_MODE` test, to `.Ln_pelem` (after `rdi = stride`) or `.Ln_welem`;
  since iteration 13 (DN-EQ) on to `t3_rcnt` (`jmp .Lrc_p` / `jmp .Lrc_w`, both stepped here) or
  (mode 2) `t3_rsel`.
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
    (cell1 : Nat) (nx : Int) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d) (hm3 : fr .mode ≠ 3)
    (hc1 : cell1 < 2147483648) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ((ncMode sp ≠ 2 ∧ st.pc = (if sp.pair then tA 328 + 4019 else tA 351 + 4107)) ∨
        (ncMode sp = 2 ∧ st.pc = tA 349 + 3630)) ∧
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
  have hmo : fr .mode = (ncMode sp : Int) := hN.mode.mode_eq.resolve_right fun h => hm3 h.1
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
    sym =>
    kstep 1
    tactic =>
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
    sym =>
    kstep 1
    tactic =>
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

end Track3.Refine
