import Track4.Fn.T3Refine.NtWLoop

/-!
# `SegNtW`, part 3: `MASH(longcode, split2 - split1 + 1)`, the counting mode (Map N), `.Lnt_go`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

theorem nw_mash_val (l b : Nat) (hl : l < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 b + (BitVec.ofNat 64 l ^^^ 27421#64)).toNat
      &&& 32767#32) = BitVec.ofNat 64 (mash l b) := by
  have hx : l ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_xor, mash]
  rw [show (32767 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (a := l) (by omega),
    Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := 27421) (by omega)]
  omega
/-- The body with `lab`, `count` in Map N's registers (no mode registers). -/
structure NtWB (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) : Prop where
  ha : At t P s fr d
  loc : Loc s fr
  r12 : d.regs.r12.toBitVec = P.pl
  r14 : d.regs.r14.toBitVec = P.pcnt

theorem NtWB.congr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : NtWB t P s fr d) (hsp : d'.regs.rsp = d.regs.rsp) (h12 : d'.regs.r12 = d.regs.r12)
    (h14 : d'.regs.r14 = d.regs.r14) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) : NtWB t P s fr d' :=
  ⟨⟨hsp ▸ h.ha.rsp, hdf ▸ h.ha.df, hrom ▸ h.ha.rom, hm ▸ h.ha.mem, h.ha.fix⟩, h.loc,
    h12 ▸ h.r12, h14 ▸ h.r14⟩

theorem nw_mode_congr {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : ModeRegs P sp ws fr d) (hbx : d'.regs.rbx = d.regs.rbx) (h13 : d'.regs.r13 = d.regs.r13)
    (h15 : d'.regs.r15 = d.regs.r15) (hbp : d'.regs.rbp = d.regs.rbp) : ModeRegs P sp ws fr d' := by
  unfold ModeRegs at h ⊢
  rw [hbx, h13, h15, hbp]; exact h

theorem nw_win_addr (p : BitVec 64) (a b : Nat) (h : a + b < 2 ^ 60) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 a + BitVec.ofInt 64 ((BitVec.ofNat 64 b).toInt *
      ((1 : Nat) : Int))).toInt * ((8 : Nat) : Int)) = p + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [idx_addrK 1 b (by omega), Nat.one_mul, ← BitVec.ofNat_add, idx_addrK 8 (a + b) (by omega)]

variable [WellFormedLayout t3Prog]


set_option maxHeartbeats 1000000 in
/-- Index 256 (`.Lnt_wn_done`): `wn -= wlo`, `v1`, `v2`, `MASH`. -/
theorem ntw_mash (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 wlo hi : Nat)
    (hn : P.n < 1073741824) (h12 : split1 < split2) (hs2 : split2 < P.n) (hwh : wlo ≤ hi)
    (hhi : hi < 2 ^ 32) (hlc : s.longcode < 2147483648)
    (hl1 : 0 ≤ s.lab split1 ∧ s.lab split1 < 2 ^ 31) (hl2 : 0 ≤ s.lab split2 ∧ s.lab split2 < 2 ^ 31)
    (d : MachineData) (h : NtWI t P s fr split1 split2 d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 wlo) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 hi) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 278 ∧
        NtWI t P { s with longcode := mash s.longcode (split2 - split1 + 1) }
          (setF fr .lc (mash s.longcode (split2 - split1 + 1) : Nat)) split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 wlo ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64 (hi - wlo) ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 (s.lab split1).toNat ∧
        st.data.regs.r11.toBitVec = BitVec.ofNat 64 (s.lab split2).toNat)
      ⟨d, tA 267⟩ := by
  obtain ⟨F1, hF1⟩ := lab_load h.ha.mem (i := split1) (by omega)
  obtain ⟨F2, hF2⟩ := lab_load h.ha.mem (i := split2) (by omega)
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (hi - wlo) := by
    simp (config := {zetaDelta := true}) only [hr8, hr9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp
    rw [h.mapT.r12, h.rdx, idx_addrK 4 split1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [nw_sx_nat hl1.1 hl1.2]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp
    rw [h.mapT.r12, h.rsi, idx_addrK 4 split2 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [nw_sx_nat hl2.1 hl2.2]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (split2 - split1 + 1) := by
    simp (config := {zetaDelta := true}) only [h.rdx, h.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    tsimp
    rw [h.rsi, show Int64.toInt 1 = 1 from by decide, show BitVec.ofInt 64 1 = 1#64 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      BitVec.toNat_ofInt]
    omega
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load h.ha.mem .lc) ?_
    tsimp; exact slot_eq h.ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, h.loc.lc]
  sym =>
  kstep 3
  tactic =>
  rename_i v1 _ v2 _ v3 _
  have hv : BitVec.setWidth 64 v3 = BitVec.ofNat 64 (mash s.longcode (split2 - split1 + 1)) := by
    simp only [v3, v2, v1, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofInt_natCast]
    exact nw_mash_val _ _ (by omega) (by omega)
  clear_value v1 v2 v3
  rw [hv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load h.ha.mem .lc) ?_
    tsimp; exact slot_eq h.ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  have hmv : (mash s.longcode (split2 - split1 + 1)) < 32768 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [toInt_ofNat64 (by omega)]
  have hm := fr_store' h.ha.mem h.ha.rsp .lc (k := 8) rfl ((mash s.longcode (split2 - split1 + 1) : Nat) : Int)
  refine .done _ ⟨rfl, ⟨⟨h.ha.rsp, h.ha.df, h.ha.rom, hm, h.ha.fix.set .lc rfl _⟩,
    ⟨by simp [setF], by simp [setF, h.loc.hint], by simp [setF, h.loc.maxpos]⟩,
    h.mapT.congr rfl rfl rfl rfl rfl, h.rdx, h.rsi, h.rdi⟩, hr8, rfl, rfl, rfl⟩



/-- At the pair setup's `jmp .Lrs_p` (iteration 12): pair mode's registers, `S_MODE = 1`. -/
structure PairJ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (v1 v2 : Nat) (d : MachineData) : Prop where
  b : NtWB t P s fr d
  mode : fr .mode = 1
  rbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (v1 / 64))
  r13 : d.regs.r13.toBitVec = bit v1
  r15 : d.regs.r15.toBitVec = P.g + BitVec.ofNat 64 (8 * (v2 / 64))
  rbp : d.regs.rbp.toBitVec = bit v2

/-- At the window setup's `jmp .Lrs_w` (`wn = 1`, iteration 12): window mode's registers,
`S_MODE = 0`. -/
structure WinJ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo : Nat) (d : MachineData) : Prop where
  b : NtWB t P s fr d
  mode : fr .mode = 0
  rbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (wlo + 1))
  r13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + 1))
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M)

set_option maxHeartbeats 1000000 in
/-- Index 309 (`.Lnt_go`): `cell1 = prev = 0`. -/
theorem ntw_go (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (sp : Spl) {ws : Nat → BitVec 64}
    (d : MachineData)
    (h : NtWB t P s fr d) (hm : ModeRegs P sp ws fr d) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 312 ∧ NtWB t P s fr st.data ∧ ModeRegs P sp ws fr st.data ∧
        st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.r11.toBitVec = 0#64)
      ⟨d, tA 309⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl, nw_mode_congr hm rfl rfl rfl rfl, ?_, ?_⟩
  · simp (config := {zetaDelta := true}) only [BitVec.xor_self]; rfl
  · simp (config := {zetaDelta := true}) only [BitVec.xor_self]; rfl

set_option maxHeartbeats 1000000 in
/-- Index 306 (iteration 12): `cmpq $1, %r9; jne .Lnt_go; jmp .Lrs_w`: window mode (`S_MODE = 0`)
to `.Lnt_go` unless `wn = 1`, else to `t3_rsel`'s `.Lrs_w`. -/
theorem ntw_wtest (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo wn v1 v2 : Nat)
    (pr : Bool) (hpr : pr = false) (hwn : wn < 2 ^ 31) (d : MachineData)
    (h : NtWB t P s fr d) (hmode : fr .mode = 0)
    (hbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn)))
    (h15 : d.regs.r15.toBitVec = -BitVec.ofNat 64 wn)
    (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M))
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 wn) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => (wn ≠ 1 ∧ st.pc = tA 312 ∧ NtWB t P s fr st.data ∧
          ModeRegs P ⟨wlo, wn, pr, v1, v2⟩ s.ws fr st.data ∧
          st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.r11.toBitVec = 0#64) ∨
        (wn = 1 ∧ st.pc = tA 309 + 3761 ∧ WinJ t P s fr wlo st.data))
      ⟨d, tA 306⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : st.zf = decide (wn = 1) := by
    tsimp
    rw [cond_z64]
    by_cases he : wn = 1
    · simp [he, hr9]
    · have : BitVec.ofNat 64 wn ≠ 1#64 := by
        intro h'; have := congrArg BitVec.toNat h'; simp at this; omega
      simp [he, this, hr9]
  clear_value st v
  by_cases he : wn = 1
  · rw [decide_eq_true he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    subst he
    exact .done _ (Or.inr ⟨rfl, rfl, ⟨h.congr rfl rfl rfl rfl rfl rfl, hmode, hbx, h13, hbp⟩⟩)
  · rw [decide_eq_false he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, Bool.not_false, ↓reduceIte]
    refine eventually_weaken _ _ _ _ (fun st hst => Or.inl ⟨he, hst⟩)
      (ntw_go t P s fr ⟨wlo, wn, pr, v1, v2⟩ _ (h.congr rfl rfl rfl rfl rfl rfl) ?_)
    simp only [ModeRegs, hpr, Bool.false_eq_true, ↓reduceIte, he]
    exact ⟨hmode, hbx, h13, h15, hbp⟩

set_option maxHeartbeats 1000000 in
/-- Index 297 (`.Lnt_window`): window mode, to `ntw_wtest`. -/
theorem ntw_window (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo wn v1 v2 : Nat)
    (pr : Bool) (hpr : pr = false) (hwM : wlo + wn ≤ P.M) (hM : P.M < 33554432) (d : MachineData)
    (h : NtWB t P s fr d) (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 wlo)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 wn) (hdi : d.regs.rdi.toBitVec = P.pS) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => (wn ≠ 1 ∧ st.pc = tA 312 ∧ NtWB t P s (setF fr .mode 0) st.data ∧
          ModeRegs P ⟨wlo, wn, pr, v1, v2⟩ s.ws (setF fr .mode 0) st.data ∧
          st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.r11.toBitVec = 0#64) ∨
        (wn = 1 ∧ st.pc = tA 309 + 3761 ∧ WinJ t P s (setF fr .mode 0) wlo st.data))
      ⟨d, tA 297⟩ := by
  have hfm := fr_load h.ha.mem .mode
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfm ?_
    tsimp; exact slot_eq h.ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [show (0#64).toInt = 0 from rfl]
  have hm := fr_store' h.ha.mem h.ha.rsp .mode (k := 128) rfl 0
  generalize Mem.storeInt d.dmem (d.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 128)) 8 0 = dm at hm ⊢
  have hg := fr_load hm .g
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp; exact slot_eq h.ha.rsp .g rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, show setF fr .mode 0 .g = fr .g from rfl, h.ha.fix.g,
    BitVec.ofInt_toInt]
  have hst := fr_load hm .stride
  sym =>
  kstep 4
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hst ?_
    tsimp; exact slot_eq h.ha.rsp .stride rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, show setF fr .mode 0 .stride = fr .stride from rfl,
    h.ha.fix.stride, BitVec.ofInt_natCast]
  refine ntw_wtest t P s _ wlo wn v1 v2 pr hpr (by omega) _
    ⟨⟨h.ha.rsp, h.ha.df, h.ha.rom, hm, h.ha.fix.set .mode rfl 0⟩,
      ⟨h.loc.lc, h.loc.hint, h.loc.maxpos⟩, h.r12, h.r14⟩ (by simp [setF]) ?_ ?_ ?_ ?_ ?_
  · tsimp
    rw [hr8, hr9, nw_win_addr _ _ _ (by omega)]
  · tsimp
    rw [hr8, hr9, hdi, nw_win_addr _ _ _ (by omega)]
  · tsimp
    rw [hr9]
  · tsimp
  · tsimp
    rw [hr9]

set_option maxHeartbeats 1000000 in
/-- Index 296 (iteration 12): `jmp .Lrs_p` (to `t3_rsel`, which picks mode 1 or 2). -/
theorem ntw_pair_j (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (v1 v2 : Nat) (d : MachineData)
    (h : NtWB t P s fr d) (hmode : fr .mode = 1)
    (hbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (v1 / 64)))
    (h13 : d.regs.r13.toBitVec = bit v1)
    (h15 : d.regs.r15.toBitVec = P.g + BitVec.ofNat 64 (8 * (v2 / 64)))
    (hbp : d.regs.rbp.toBitVec = bit v2) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 297 + 3777 ∧ PairJ t P s fr v1 v2 st.data)
      ⟨d, tA 296⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨h.congr rfl rfl rfl rfl rfl rfl, hmode, hbx, h13, h15, hbp⟩⟩

set_option maxHeartbeats 1000000 in
/-- Index 289: `r15 = g + 8 (v2 >> 6)`, `rbp = bit v2`. -/
theorem ntw_pair_b (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo wn v1 v2 : Nat)
    (pr : Bool) (hpr : pr = true) (hv1 : v1 < 2 ^ 31) (hv2 : v2 < 2 ^ 31) (d : MachineData)
    (h : NtWB t P s fr d) (hmode : fr .mode = 1)
    (hbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (v1 / 64)))
    (h13 : d.regs.r13.toBitVec = bit v1)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 v1)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 v2) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 297 + 3777 ∧ PairJ t P s fr v1 v2 st.data)
      ⟨d, tA 289⟩ := by
  have hg := fr_load h.ha.mem .g
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Track4.Fn.ofNat_toNat_bv,
    BitVec.ofNat_toNat, Kraken.Effects.All]
  intro af
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp; exact slot_eq h.ha.rsp .g rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, h.ha.fix.g, BitVec.ofInt_toInt]
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = v2 % 64 := by
    simp (config := {zetaDelta := true}) only [cnt, hr11, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcnt
  have hlt : v2 % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases h0 : v2 % 64 = 0
  · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
    refine ntw_pair_j t P s fr v1 v2 _
      (h.congr rfl rfl rfl rfl rfl rfl) hmode hbx h13 ?_ ?_
    · tsimp
      rw [hr11, nw_r9 _ _ (by omega), cellAddr]
    · show 9223372036854775808#64 = bit v2
      rw [← nw_bit_eq, h0]; rfl
  · have h0' : (v2 % 64 == 0) = false := by simp [h0]
    simp only [h0', hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af2
    split
    all_goals
      try intro _
      refine ntw_pair_j t P s fr v1 v2 _
        (h.congr rfl rfl rfl rfl rfl rfl) hmode hbx h13 ?_ ?_
      · tsimp
        rw [hr11, nw_r9 _ _ (by omega), cellAddr]
      · exact nw_bit_eq _

set_option maxHeartbeats 1000000 in
/-- Index 281: pair mode, `S_MODE = 1`, `rbx = g + 8 (v1 >> 6)`, `r13 = bit v1`. -/
theorem ntw_pair (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (wlo wn v1 v2 : Nat)
    (pr : Bool) (hpr : pr = true) (hv1 : v1 < 2 ^ 31) (hv2 : v2 < 2 ^ 31) (d : MachineData)
    (h : NtWB t P s fr d)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 v1)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 v2) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 297 + 3777 ∧ PairJ t P s (setF fr .mode 1) v1 v2 st.data)
      ⟨d, tA 281⟩ := by
  have hfm := fr_load h.ha.mem .mode
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfm ?_
    tsimp; exact slot_eq h.ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [show (1#64).toInt = 1 from rfl]
  have hm := fr_store' h.ha.mem h.ha.rsp .mode (k := 128) rfl 1
  generalize Mem.storeInt d.dmem (d.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 128)) 8 1 = dm at hm ⊢
  have hg := fr_load hm .g
  have hB : NtWB t P s (setF fr .mode 1)
      { d with dmem := dm } :=
    ⟨⟨h.ha.rsp, h.ha.df, h.ha.rom, hm, h.ha.fix.set .mode rfl 1⟩,
      ⟨h.loc.lc, h.loc.hint, h.loc.maxpos⟩, h.r12, h.r14⟩
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Track4.Fn.ofNat_toNat_bv,
    BitVec.ofNat_toNat, Kraken.Effects.All]
  intro af
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp; exact slot_eq h.ha.rsp .g rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, show setF fr .mode 1 .g = fr .g from rfl, h.ha.fix.g,
    BitVec.ofInt_toInt]
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = v1 % 64 := by
    simp (config := {zetaDelta := true}) only [cnt, hr10, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcnt
  have hlt : v1 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hmo : setF fr .mode 1 .mode = 1 := by simp [setF]
  by_cases h0 : v1 % 64 = 0
  · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
    refine ntw_pair_b t P s _ wlo wn v1 v2 pr hpr hv1 hv2 _
      (hB.congr rfl rfl rfl rfl rfl rfl) hmo ?_ ?_ hr10 hr11
    · tsimp
      rw [hr10, nw_r9 _ _ (by omega), cellAddr]
    · show 9223372036854775808#64 = bit v1
      rw [← nw_bit_eq, h0]; rfl
  · have h0' : (v1 % 64 == 0) = false := by simp [h0]
    simp only [h0', hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af2
    split
    all_goals
      try intro _
      refine ntw_pair_b t P s _ wlo wn v1 v2 pr hpr hv1 hv2 _
        (hB.congr rfl rfl rfl rfl rfl rfl) hmo ?_ ?_ hr10 hr11
      · tsimp
        rw [hr10, nw_r9 _ _ (by omega), cellAddr]
      · exact nw_bit_eq _

set_option maxHeartbeats 1000000 in
/-- Index 278: the mode test `split2 == split1 + 1` and the mode setup: pair mode to the `jmp
.Lrs_p`, window mode to `.Ln_cell` (`wn ≠ 1`) or to the `jmp .Lrs_w` (`wn = 1`). -/
theorem ntw_mode (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 : Nat)
    (wlo wn v1 v2 : Nat) (h12 : split1 < split2) (hs2 : split2 < 2 ^ 31) (hwM : wlo + wn ≤ P.M) (hM : P.M < 33554432)
    (hv1 : v1 < 2 ^ 31) (hv2 : v2 < 2 ^ 31) (d : MachineData)
    (h : NtWI t P s fr split1 split2 d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 wlo)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 wn)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 v1)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 v2) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => (split2 = split1 + 1 ∧ st.pc = tA 297 + 3777 ∧
          PairJ t P s (setF fr .mode 1) v1 v2 st.data) ∨
        (split2 ≠ split1 + 1 ∧ wn ≠ 1 ∧ st.pc = tA 312 ∧ NtWB t P s (setF fr .mode 0) st.data ∧
          ModeRegs P ⟨wlo, wn, decide (split2 = split1 + 1), v1, v2⟩ s.ws (setF fr .mode 0) st.data ∧
          st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.r11.toBitVec = 0#64) ∨
        (split2 ≠ split1 + 1 ∧ wn = 1 ∧ st.pc = tA 309 + 3761 ∧
          WinJ t P s (setF fr .mode 0) wlo st.data))
      ⟨d, tA 278⟩ := by
  have hB : NtWB t P s fr d := ⟨h.ha, h.loc, h.mapT.r12, h.mapT.r14⟩
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hc : st.zf = decide (split2 = split1 + 1) := by
    simp (config := {zetaDelta := true}) only [h.rdx, h.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    tsimp
    rw [h.rdx, show Int64.toInt 1 = 1 from by decide, show BitVec.ofInt 64 1 = 1#64 from rfl,
      ofNat64_add_one, cond_z64]
    by_cases he : split2 = split1 + 1
    · simp [he]
    · have : BitVec.ofNat 64 split2 ≠ BitVec.ofNat 64 (split1 + 1) := by
        intro h'; have := congrArg BitVec.toNat h'; simp at this; omega
      simp [he, this]
  clear_value st v
  by_cases he : split2 = split1 + 1
  · rw [decide_eq_true he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine eventually_weaken _ _ _ _ (fun st hst => Or.inl ⟨he, hst⟩)
      (ntw_pair t P s fr wlo wn v1 v2 _ (decide_eq_true he) hv1 hv2 _
        (hB.congr rfl rfl rfl rfl rfl rfl) hr10 hr11)
  · rw [decide_eq_false he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, Bool.not_false, ↓reduceIte]
    refine eventually_weaken _ _ _ _
      (fun st hst => Or.inr (hst.elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩)))
      (ntw_window t P s fr wlo wn v1 v2 _ (decide_eq_false he) hwM hM _
        (hB.congr rfl rfl rfl rfl rfl rfl) hr8 hr9 h.rdi)

end Track3.Refine
