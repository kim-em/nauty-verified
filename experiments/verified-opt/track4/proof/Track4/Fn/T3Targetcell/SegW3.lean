import Track4.Fn.T3Targetcell.SegWLib

/-!
# `SegW3`: `.Ltc_W3` (`ADDELEMENT(workset, lab[j])` over the cell) to `.Ltc_W4`
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq cond_g64 cond_l64 cond_g32 toInt_ofNat64 toInt_ofNat32 idx_addrK
  ofNat64_add_one ofInt_ofBytes_toBytes setWidth32_ofNat)

variable [WellFormedLayout t3tcProg]

/-- Where one W3 iteration goes: back to the head (`ptn[j] > level`) or to `.Ltc_W4`. -/
private def W3Post (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (nnt st v2 j lo hi : Nat)
    (st' : MachineState) : Prop :=
  (P.ptn j > P.level ∧ st'.pc = tA kW3 ∧
      At t P { s with ws := addElt s.ws (P.lab j).toNat } fr st'.data ∧
      MapW3 P st v2 (j + 1) lo hi st'.data) ∨
    (¬ P.ptn j > P.level ∧ st'.pc = tA kW4 ∧
      At t P { s with ws := addElt s.ws (P.lab j).toNat } fr st'.data ∧
      MapW4 P nnt lo hi v2 0 0 st'.data)

set_option maxHeartbeats 1000000 in
/-- From `shrq $6, %rcx` (index 168, `rcx` = c = lab[j], `r9` = bit c) to the end of the
iteration. -/
private theorem w3_or (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (nnt st v2 j lo hi : Nat) (ha : At t P s fr d) (hfn : FrNnt P fr nnt)
    (hm : MapW3 P st v2 j lo hi d) (hj : j < P.n)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (P.lab j).toNat)
    (hr9 : d.regs.r9.toBitVec = bit (P.lab j).toNat) :
    Eventually (step1 t3tcProg.toExecutable) (W3Post t P s fr nnt st v2 j lo hi)
      ⟨d, tA 166⟩ := by
  have hn := hfx.nlt
  have hMl := hfx.Mlt
  have hnM := hfx.nM
  have hl := hfx.lab j hj
  have hc : (P.lab j).toNat / 64 < P.M := by omega
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Track4.Fn.ofNat_toNat_bv,
    BitVec.ofNat_toNat, Kraken.Effects.All]
  intro af
  rw [hrcx, kcw_ushr6 _ (by omega)]
  obtain ⟨F, hF⟩ := ws_load ha.mem (i := (P.lab j).toNat / 64) hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.r10, idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.r10, idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  tsimp
  rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hr9, hm.r10,
    idx_addrK 8 _ (by omega), ← cellAddr]
  have hmem := ws_store ha.mem hc (s.ws ((P.lab j).toNat / 64) ||| bit (P.lab j).toNat)
  generalize Mem.storeInt d.dmem (cellAddr 8 P.pS ((P.lab j).toNat / 64)) 8
    (s.ws ((P.lab j).toNat / 64) ||| bit (P.lab j).toNat).toInt = dm at hmem ⊢
  have ha2 : At t P { s with ws := addElt s.ws (P.lab j).toNat } fr
      { d with dmem := dm } := ha.kcCongr rfl rfl rfl hmem
  have hp := hfx.ptn j hj
  obtain ⟨F, hF⟩ := ptn_load hmem (i := j) hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.c.r13, hm.rsi, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v sf
  have hcd : (!sf.zf && (sf.sf == sf.of)) = decide ((P.level : Int) < P.ptn j) := by
    simp (config := {zetaDelta := true}) only [Track3.Refine.ofNat32_toNat, hm.c.r11,
      setWidth32_ofNat, ofInt_ofBytes_toBytes 32 4 rfl]
    rw [cond_g32, Track3.Refine.toInt_ofInt32 (by omega) (by omega),
      toInt_ofNat32 (by have := hfx.levlt; omega)]
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  by_cases hpt : (P.level : Int) < P.ptn j
  · have hd : decide ((P.level : Int) < P.ptn j) = true := decide_eq_true hpt
    sym =>
    kstep 1
    tactic =>
    simp only [hcd, hd, ↓reduceIte]
    refine .done _ (Or.inl ⟨hpt, rfl, ha2.kcCongr rfl rfl rfl ha2.mem,
      ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, ?_, hm.rdi, hm.r8, hm.r10⟩⟩)
    tsimp
    rw [hm.rsi, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    exact ofNat64_add_one j
  · have hd : decide ((P.level : Int) < P.ptn j) = false := decide_eq_false hpt
    sym =>
    kstep 1
    tactic =>
    simp only [hcd, hd, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hmem .wpc) ?_
      tsimp; exact slot_eq ha.rsp .wpc rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hmem .m) ?_
      tsimp; exact slot_eq ha.rsp .m rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
    clear_value x; subst hx
    refine .done _ (Or.inr ⟨hpt, rfl, ha2.kcCongr rfl rfl rfl ha2.mem,
      ⟨rfl, hm.c.rdx.trans rfl, hm.rdi, hm.r8, ?_, hm.r10, ?_, hm.c.rbx, hm.c.r15⟩⟩)
    · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr SF.wpc))) = _
      rw [ofInt_ofBytes_toBytes 64 8 rfl, hfn.wpc, BitVec.ofInt_toInt]
    · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr SF.m))) = _
      rw [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.m, BitVec.ofInt_natCast]

private theorem w_bit_eq (h : Nat) : (9223372036854775808#64).ushiftRight (h % 64) = bit h := rfl

set_option maxHeartbeats 1000000 in
/-- One W3 iteration (head `.Ltc_W3`, `rsi` = j). -/
private theorem w3_body (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hfx : Fx P) (nnt st v2 j lo hi : Nat) (ha : At t P s fr d) (hfn : FrNnt P fr nnt)
    (hm : MapW3 P st v2 j lo hi d) (hj : j < P.n) :
    Eventually (step1 t3tcProg.toExecutable) (W3Post t P s fr nnt st v2 j lo hi)
      ⟨d, tA kW3⟩ := by
  have hn := hfx.nlt
  have hl := hfx.lab j hj
  have hl1 : P.lab j < 2 ^ 31 := by omega
  obtain ⟨F, hF⟩ := lab_load ha.mem (i := j) hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.c.r12, hm.rsi, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [kcw_sx_nat hl.1 hl1]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = (P.lab j).toNat % 64 := by
    simp only [cnt, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcnt
  have hlt : (P.lab j).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases h0 : (P.lab j).toNat % 64 = 0
  · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
    refine w3_or t P s fr _ hfx nnt st v2 j lo hi (ha.kcCongr rfl rfl rfl ha.mem) hfn ?_ hj rfl ?_
    · exact ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, hm.rsi, hm.rdi, hm.r8, hm.r10⟩
    · show 9223372036854775808#64 = bit (P.lab j).toNat
      rw [← w_bit_eq, h0]; rfl
  · have h0' : ((P.lab j).toNat % 64 == 0) = false := by simp [h0]
    simp only [h0', hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af2
    split
    all_goals
      try intro _
      refine w3_or t P s fr _ hfx nnt st v2 j lo hi (ha.kcCongr rfl rfl rfl ha.mem) hfn ?_ hj rfl ?_
      · exact ⟨hm.c.kcCongr rfl rfl rfl rfl rfl rfl rfl, hm.rsi, hm.rdi, hm.r8, hm.r10⟩
      · exact w_bit_eq _

private theorem wFill_succ (P : TP) (k j : Nat) (ws : Nat → BitVec 64) :
    wFill P.par (k + 1) j ws = if P.ptn j > P.level then
      wFill P.par k (j + 1) (addElt ws (P.lab j).toNat) else some (addElt ws (P.lab j).toNat) :=
  rfl

private theorem w3_loop (t : MachineData) (P : TP) (fr : SF → Int) (hfx : Fx P)
    (nnt st v2 lo hi : Nat) (hfn : FrNnt P fr nnt) :
    ∀ (k j : Nat) (s : St) (ws' : Nat → BitVec 64) (d : MachineData), At t P s fr d →
      MapW3 P st v2 j lo hi d → j < P.n → wFill P.par k j s.ws = some ws' →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st' => st'.pc = tA kW4 ∧ At t P { s with ws := ws' } fr st'.data ∧
        MapW4 P nnt lo hi v2 0 0 st'.data)
      ⟨d, tA kW3⟩ := by
  intro k
  induction k with
  | zero => intro j s ws' d _ _ _ hw; simp [wFill] at hw
  | succ k ih =>
    intro j s ws' d ha hm hj hw
    rw [wFill_succ] at hw
    refine eventually_trans _ _ _ _ (w3_body t P s fr d hfx nnt st v2 j lo hi ha hfn hm hj) ?_
    rintro st' (⟨hpt, hpc, ha', hm'⟩ | ⟨hpt, hpc, ha', hm'⟩)
    · rw [if_pos hpt] at hw
      have hj2 : j + 1 < P.n := by
        have hlast := hfx.ptnLast
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · rw [show P.n - 1 = j by omega] at hlast; omega
      have := ih (j + 1) { s with ws := addElt s.ws (P.lab j).toNat } ws' st'.data ha' hm' hj2 hw
      rw [← hpc] at this
      exact this
    · rw [if_neg hpt] at hw
      cases hw
      exact .done _ ⟨hpc, ha', hm'⟩

/-- **`SegW3`** proved. -/
theorem segW3_ok : SegW3 := by
  intro t P s fr d k nnt st v2 j lo hi ws' hfx ha hfn hm hj hw
  exact w3_loop t P fr hfx nnt st v2 lo hi hfn k j s ws' d ha hm hj hw

end Track3.Targetcell
