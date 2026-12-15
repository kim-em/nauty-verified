import Track4.Fn.T3Refine.NtWBase

/-!
# `SegNtW`, part 2: `.Lnt_add` (`wsFill`), `.Lnt_wlo` (`wsLo`), `.Lnt_wn` (`wsHi`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

theorem nw_sx_nat {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) =
      BitVec.ofNat 64 x.toNat := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sx32 (by omega) h1, toInt_ofNat64 (by omega)]; omega

theorem nw_bit_eq (h : Nat) : (9223372036854775808#64).ushiftRight (h % 64) = bit h := rfl

theorem nw_ushr6 (h : Nat) (hh : h < 2 ^ 64) :
    (BitVec.ofNat 64 h).ushiftRight 6 = BitVec.ofNat 64 (h / 64) := by
  show (BitVec.ofNat 64 h) >>> 6 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem nw_r9 (p : BitVec 64) (c : Nat) (hc : c < 2 ^ 60) :
    p + BitVec.ofInt 64 (((BitVec.ofNat 64 c).ushiftRight 6).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 p (c / 64) := by
  rw [nw_ushr6 c (by omega), idx_addrK 8 _ (by omega), cellAddr]

theorem nw_ws_val (ws : Nat → BitVec 64) (j : Nat) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (wd ws j))) = ws j := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt]

theorem nw_zero_beq : ((0#64) == BitVec.zero 64) = true := rfl

theorem nw_addr_m8 (p : BitVec 64) (j : Nat) (hj : j + 1 < 2 ^ 60) :
    cellAddr 8 p j =
      p + BitVec.ofInt 64 ((BitVec.ofNat 64 (j + 1)).toInt * ((8 : Nat) : Int)) +
        BitVec.ofInt 64 (-8 : Int64).toInt := by
  rw [idx_addrK 8 _ (by omega), show (-8 : Int64).toInt = -8 from by decide,
    show BitVec.ofInt 64 (-8 : Int) = -8#64 from by decide, cellAddr,
    Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + -8#64 = 0#64 from rfl, BitVec.add_zero]

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
theorem ntw_add_or (t : MachineData) (P : TP) (fr : SF → Int) (split1 split2 : Nat)
    (hM : P.M < 33554432) (c i : Nat) (hc : c / 64 < P.M)
    (s : St) (d : MachineData) (h : NtWI t P s fr split1 split2 d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr9 : d.regs.r9.toBitVec = cellAddr 8 P.pS (c / 64))
    (hrax : d.regs.rax.toBitVec = bit c) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 241 ∧ NtWI t P { s with ws := addElt s.ws c } fr split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1))
      ⟨d, tA 250⟩ := by
  obtain ⟨F, hF⟩ := ws_load h.ha.mem (i := c / 64) hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hr9]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hr9]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  tsimp
  rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrax, hr9]
  have hm := ws_store h.ha.mem hc (s.ws (c / 64) ||| bit c)
  generalize Mem.storeInt d.dmem (cellAddr 8 P.pS (c / 64)) 8 (s.ws (c / 64) ||| bit c).toInt = dm at hm ⊢
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ⟨⟨h.ha.rsp, h.ha.df, h.ha.rom, hm, h.ha.fix⟩, ⟨h.loc.lc, h.loc.hint, h.loc.maxpos⟩,
    h.mapT.congr rfl rfl rfl rfl rfl, h.rdx, h.rsi, h.rdi⟩, ?_⟩
  simp (config := {zetaDelta := true}) only [hr8, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  exact ofNat64_add_one i

set_option maxHeartbeats 1000000 in
theorem ntw_add_step (t : MachineData) (P : TP) (fr : SF → Int) (split1 split2 : Nat)
    (hn : P.n < 1073741824) (hs2 : split2 < P.n) (i : Nat) (hi : i ≤ split2)
    (s : St) (d : MachineData) (h : NtWI t P s fr split1 split2 d)
      (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i)
      (hlab : ∀ j < P.n, 0 ≤ s.lab j ∧ s.lab j < P.n) (hM : P.M < 33554432) (hnM : P.n ≤ 64 * P.M) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 241 ∧
        NtWI t P { s with ws := addElt s.ws (s.lab i).toNat } fr split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1))
      ⟨d, tA 241⟩ := by
  have hl0 := (hlab i (by omega)).1
  have hl1 : s.lab i < 2 ^ 31 := by have := (hlab i (by omega)).2; omega
  have hl2 : (s.lab i).toNat < P.n := by have := (hlab i (by omega)).2; omega
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : (!st.zf && (st.sf == st.of)) = false := by
    simp (config := {zetaDelta := true}) only [hr8, h.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F, hF⟩ := lab_load h.ha.mem (i := i) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [h.mapT.r12, hr8, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hl := h.ha
  rw [nw_sx_nat hl0 hl1]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Track4.Fn.ofNat_toNat_bv,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Kraken.Effects.All]
  intro af
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = (s.lab i).toNat % 64 := by
    simp only [cnt, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcnt
  have hlt : (s.lab i).toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcM : (s.lab i).toNat / 64 < P.M := by omega
  by_cases h0 : (s.lab i).toNat % 64 = 0
  · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
    refine ntw_add_or t P fr split1 split2 hM ((s.lab i).toNat) i hcM s _ ?_ ?_ ?_ ?_
    · exact h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact hr8
    · tsimp
      rw [h.rdi, nw_r9 _ _ (by omega)]
    · show 9223372036854775808#64 = bit (s.lab i).toNat
      rw [← nw_bit_eq, h0]; rfl
  · have h0' : ((s.lab i).toNat % 64 == 0) = false := by simp [h0]
    simp only [h0', hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af2
    split
    all_goals
      try intro _
      refine ntw_add_or t P fr split1 split2 hM ((s.lab i).toNat) i hcM s _ ?_ ?_ ?_ ?_
      · exact h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · exact hr8
      · tsimp
        rw [h.rdi, nw_r9 _ _ (by omega)]
      · exact nw_bit_eq _

set_option maxHeartbeats 1000000 in
theorem ntw_add_exit (t : MachineData) (P : TP) (fr : SF → Int) (split1 split2 : Nat)
    (hn : P.n < 1073741824) (hs2 : split2 < P.n)
    (s : St) (d : MachineData) (h : NtWI t P s fr split1 split2 d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 (split2 + 1)) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 253 ∧ NtWI t P s fr split1 split2 st.data)
      ⟨d, tA 241⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : (!st.zf && (st.sf == st.of)) = true := by
    simp (config := {zetaDelta := true}) only [hr8, h.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_true_eq]; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hc, ↓reduceIte]
  exact .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- `.Lnt_add` (index 230, `r8 = i`, `k = split2 + 1 - i` members left): `wsFill`. -/
theorem ntw_add (t : MachineData) (P : TP) (fr : SF → Int) (split1 split2 : Nat)
    (hn : P.n < 1073741824) (hs2 : split2 < P.n) (hM : P.M < 33554432) (hnM : P.n ≤ 64 * P.M) :
    ∀ (k i : Nat) (s : St) (d : MachineData), i + k = split2 + 1 →
      (∀ j < P.n, 0 ≤ s.lab j ∧ s.lab j < P.n) → NtWI t P s fr split1 split2 d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 i →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 253 ∧
        NtWI t P { s with ws := wsFill s.lab k i s.ws } fr split1 split2 st.data)
      ⟨d, tA 241⟩
  | 0, i, s, d, hik, _, h, hr8 => by
    rw [show { s with ws := wsFill s.lab 0 i s.ws } = s from rfl]
    exact ntw_add_exit t P fr split1 split2 hn hs2 s d h (by rw [hr8, show i = split2 + 1 by omega])
  | k + 1, i, s, d, hik, hlab, h, hr8 => by
    refine eventually_trans _ _ _ _
      (ntw_add_step t P fr split1 split2 hn hs2 i (by omega) s d h hr8 hlab hM hnM) ?_
    rintro st ⟨hpc, h', hr8'⟩
    have := ntw_add t P fr split1 split2 hn hs2 hM hnM k (i + 1)
      { s with ws := addElt s.ws (s.lab i).toNat } st.data (by omega) hlab h' hr8'
    rw [← hpc] at this
    exact this



set_option maxHeartbeats 1000000 in
/-- `.Lnt_wlo` (index 244, `r8 = j`): `wsLo`, ending before the nonzero word `j0`. -/
theorem ntw_wlo (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 j0 : Nat)
    (hM : P.M < 33554432) (hj0 : j0 < P.M) (hw : s.ws j0 ≠ 0) :
    ∀ (k j : Nat) (d : MachineData), j + k = P.M → j ≤ j0 → NtWI t P s fr split1 split2 d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 j →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 260 ∧ NtWI t P s fr split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (wsLo s.ws k j))
      ⟨d, tA 255⟩
  | 0, j, d, hjk, hj, _, _ => by omega
  | k + 1, j, d, hjk, hj, h, hr8 => by
    obtain ⟨F, hF⟩ := ws_load h.ha.mem (i := j) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF ?_
      tsimp
      rw [h.rdi, hr8, idx_addrK 8 j (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    rw [nw_ws_val, BitVec.sub_zero]
    by_cases hz : s.ws j = 0
    · have hj' : j + 1 ≤ j0 := by
        rcases Nat.lt_or_ge j j0 with h' | h'
        · omega
        · exact absurd (show j = j0 by omega ▸ hz) hw
      have hz' : (s.ws j == BitVec.zero 64) = true := by rw [hz]; rfl
      sym =>
      kstep 1
      tactic =>
      simp only [hz', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      rw [show wsLo s.ws (k + 1) j = wsLo s.ws k (j + 1) by rw [wsLo, if_pos hz]]
      refine ntw_wlo t P s fr split1 split2 j0 hM hj0 hw k (j + 1) _ (by omega) hj'
        (h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
      simp (config := {zetaDelta := true}) only [hr8, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      exact ofNat64_add_one j
    · have hz' : (s.ws j == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
      sym =>
      kstep 1
      tactic =>
      simp only [hz', Bool.not_false, ↓reduceIte]
      rw [show wsLo s.ws (k + 1) j = j by rw [wsLo, if_neg hz]]
      exact .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr8⟩

set_option maxHeartbeats 1000000 in
/-- `.Lnt_wn` (index 251, `r9 = j`): `wsHi`, ending after the nonzero word `j0`. -/
theorem ntw_wn (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 j0 : Nat)
    (hM : P.M < 33554432) (hw : s.ws j0 ≠ 0) (r8 : BitVec 64) :
    ∀ (j : Nat) (d : MachineData), j0 < j → j ≤ P.M → NtWI t P s fr split1 split2 d →
      d.regs.r9.toBitVec = BitVec.ofNat 64 j → d.regs.r8.toBitVec = r8 →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 267 ∧ NtWI t P s fr split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = r8 ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64 (wsHi s.ws j j))
      ⟨d, tA 262⟩
  | 0, d, hj, _, _, _, _ => by omega
  | j + 1, d, hj, hjM, h, hr9, hr8 => by
    obtain ⟨F, hF⟩ := ws_load h.ha.mem (i := j) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF ?_
      tsimp
      rw [h.rdi, hr9, nw_addr_m8 _ _ (by omega)]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    rw [nw_ws_val, BitVec.sub_zero]
    by_cases hz : s.ws j = 0
    · have hj' : j0 < j := by
        rcases Nat.lt_or_ge j0 j with h' | h'
        · omega
        · exact absurd (show j = j0 by omega ▸ hz) hw
      have hz' : (s.ws j == BitVec.zero 64) = true := by rw [hz]; rfl
      sym =>
      kstep 1
      tactic =>
      simp only [hz', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      rw [show wsHi s.ws (j + 1) (j + 1) = wsHi s.ws j j by rw [wsHi, Nat.add_sub_cancel, if_pos hz]]
      refine ntw_wn t P s fr split1 split2 j0 hM hw r8 j _ hj' (by omega)
        (h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ hr8
      simp (config := {zetaDelta := true}) only [hr9, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      exact nw_succ_sub_one j (by omega)
    · have hz' : (s.ws j == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
      sym =>
      kstep 1
      tactic =>
      simp only [hz', Bool.not_false, ↓reduceIte]
      rw [show wsHi s.ws (j + 1) (j + 1) = j + 1 by rw [wsHi, Nat.add_sub_cancel, if_neg hz]]
      exact .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr8, hr9⟩

end Track3.Refine
