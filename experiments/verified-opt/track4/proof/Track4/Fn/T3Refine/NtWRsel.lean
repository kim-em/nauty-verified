import Track4.Fn.T3Refine.NtWEnd
import Track4.Fn.T3Refine.RselLayout

/-!
# `SegNtW`, part 4 (iteration 12, DM-S1): the single-word mode's setup in `t3_rsel`

* `rsel_p` (`.Lrs_p`, `sA 0`): from the pair setup (`PairJ`): if `v1`, `v2` are in one word
  (`r15 = rbx`), `r13 = bit v1 | bit v2`, `S_MODE = 2`, `rbp = stride`; else mode 1 unchanged.
  Then (iteration 16) `.Lrs_p` to `t3_pw` (`sA 3 + 4918`), `.Lrs_same` to `t3_m2` (`sA 8 + 4125`).
* `rsel_w` (`.Lrs_w`, `sA 8`): from the window setup with `wn = 1` (`WinJ`): `r13 = workset[wlo]`,
  `rbx = g + 8 wlo`, `S_MODE = 2`. Then (iteration 16) to `t3_m2` (`sA 12 + 4100`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

theorem rs_word_eq (g : BitVec 64) (a b : Nat) (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    (g + BitVec.ofNat 64 (8 * b) = g + BitVec.ofNat 64 (8 * a)) ↔ a = b := by
  constructor
  · intro h
    have h0 : BitVec.ofNat 64 (8 * b) = BitVec.ofNat 64 (8 * a) := by
      have := congrArg (fun z => z - g) h
      simpa using this
    have h' := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at h'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rintro rfl; rfl

theorem rs_addr_m8 (p : BitVec 64) (j : Nat) (hj : j + 1 < 2 ^ 60) :
    p + BitVec.ofNat 64 (8 * (j + 1)) + BitVec.ofInt 64 (-8 : Int64).toInt = cellAddr 8 p j := by
  rw [show (-8 : Int64).toInt = -8 from by decide,
    show BitVec.ofInt 64 (-8 : Int) = -8#64 from by decide, cellAddr,
    Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + -8#64 = 0#64 from rfl, BitVec.add_zero]

theorem rs_sub8 (p : BitVec 64) (j : Nat) :
    p + BitVec.ofNat 64 (8 * (j + 1)) - 8#64 = p + BitVec.ofNat 64 (8 * j) := by
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

section
variable [WellFormedLayout t3rselProg]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lrs_p`**: the pair setup's mode choice. -/
theorem rsel_p (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo wn v1 v2 : Nat)
    (hv1 : v1 / 64 < P.M) (hv2 : v2 / 64 < P.M) (hM : P.M < 33554432) (d : MachineData)
    (h : PairJ t P s fr v1 v2 d) :
    Eventually (step1 t3rselProg.toExecutable)
      (fun st => ((v1 / 64 ≠ v2 / 64 ∧ st.pc = sA 3 + 4918) ∨ (v1 / 64 = v2 / 64 ∧ st.pc = sA 8 + 4125)) ∧
        ∃ fr', NtWB t P s fr' st.data ∧
        ModeRegs P ⟨wlo, wn, true, v1, v2⟩ s.ws fr' st.data)
      ⟨d, sA 0⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : st.zf = decide (v1 / 64 = v2 / 64) := by
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [h.r15, h.rbx, cond_z64]
    simp only [rs_word_eq _ _ _ (by omega : v1 / 64 < 2 ^ 60) (by omega : v2 / 64 < 2 ^ 60)]
  clear_value st v
  by_cases he : v1 / 64 = v2 / 64
  · rw [decide_eq_true he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    have hm0 := fr_load h.b.ha.mem .mode
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hm0 ?_
      tsimp; exact slot_eq h.b.ha.rsp .mode rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [show (2#64).toInt = 2 from rfl]
    have hm := fr_store' h.b.ha.mem h.b.ha.rsp .mode (k := 128) rfl 2
    generalize Mem.storeInt d.dmem (d.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 128)) 8 2 = dm at hm ⊢
    have hst := fr_load hm .stride
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hst ?_
      tsimp; exact slot_eq h.b.ha.rsp .stride rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    rw [ofInt_ofBytes_toBytes 64 8 rfl, show setF fr .mode 2 .stride = fr .stride from rfl,
      h.b.ha.fix.stride, BitVec.ofInt_natCast]
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨Or.inr ⟨he, rfl⟩, setF fr .mode 2,
      ⟨⟨h.b.ha.rsp, h.b.ha.df, h.b.ha.rom, hm, h.b.ha.fix.set .mode rfl 2⟩,
        ⟨h.b.loc.lc, h.b.loc.hint, h.b.loc.maxpos⟩, h.b.r12, h.b.r14⟩, ?_⟩
    rw [ModeRegs, if_pos rfl, if_pos he]
    refine ⟨by simp [setF], ?_, ?_, ?_⟩
    · exact h.rbx
    · simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      rw [h.r13, h.rbp]
    · first | rfl | simp
  · rw [decide_eq_false he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨Or.inl ⟨he, rfl⟩, fr, h.b.congr rfl rfl rfl rfl rfl rfl, ?_⟩
    rw [ModeRegs, if_pos rfl, if_neg he]
    exact ⟨h.mode, h.rbx, h.r13, h.r15, h.rbp⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`.Lrs_w`**: the window setup with `wn = 1`. -/
theorem rsel_w (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo v1 v2 : Nat)
    (hw : wlo < P.M) (hM : P.M < 33554432) (d : MachineData) (h : WinJ t P s fr wlo d) :
    Eventually (step1 t3rselProg.toExecutable)
      (fun st => st.pc = sA 12 + 4100 ∧ ∃ fr', NtWB t P s fr' st.data ∧
        ModeRegs P ⟨wlo, 1, false, v1, v2⟩ s.ws fr' st.data)
      ⟨d, sA 8⟩ := by
  obtain ⟨F, hF⟩ := ws_load h.b.ha.mem (i := wlo) hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [h.r13, rs_addr_m8 _ _ (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [nw_ws_val]
  sym =>
  kstep 1
  tactic =>
  have hm0 := fr_load h.b.ha.mem .mode
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm0 ?_
    tsimp; exact slot_eq h.b.ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [show (2#64).toInt = 2 from rfl]
  have hm := fr_store' h.b.ha.mem h.b.ha.rsp .mode (k := 128) rfl 2
  generalize Mem.storeInt d.dmem (d.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 128)) 8 2 = dm at hm ⊢
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, setF fr .mode 2,
    ⟨⟨h.b.ha.rsp, h.b.ha.df, h.b.ha.rom, hm, h.b.ha.fix.set .mode rfl 2⟩,
      ⟨h.b.loc.lc, h.b.loc.hint, h.b.loc.maxpos⟩, h.b.r12, h.b.r14⟩, ?_⟩
  rw [ModeRegs, if_neg Bool.false_ne_true, if_pos rfl]
  refine ⟨by simp [setF], ?_, ?_, h.rbp⟩
  · simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [h.rbx, rs_sub8]
  · first | rfl | simp

end

end Track3.Refine
