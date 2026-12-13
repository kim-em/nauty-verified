import Track4.Fn.T3Targetcell.SegRLib

/-!
# The rows loop's head, pieces (KB)

* `rh_head` (`.Ltc_R` to `.Ltc_A0`, or to directive 107 with the row's start loaded, `MapWc`);
* `rh_w` (`.Ltc_W` to `.Ltc_W1`);
* `rh_p1`, `rh_p2`, `rh_p3` (the pair setup, directives 109, 113, 118, to `.Ltc_P`; split at
  the two `shrq %cl`, whose flags differ by the count);
* `rh_cmp` (directive 107, `ptn[s+1] > level`, to `.Ltc_P` or `.Ltc_W1`).
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g32 toInt_ofNat64 ofInt_ofBytes_toBytes)

variable [WellFormedLayout t3tcProg]
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000 in
theorem rh_head (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hR : MapR P v2 d) (hI : RInv P nnt v2 s) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (nnt ≤ v2 ∧ st.pc = tA kA0 ∧ At t P s fr st.data ∧ MapR P v2 st.data) ∨
        (v2 < nnt ∧ st.pc = tA 107 ∧ At t P s fr st.data ∧
          MapWc P (s.workperm v2).toNat v2 st.data))
      ⟨d, tA kR⟩ := by
  have hnl := hF.nlt
  have hv2 : v2 < 2^62 := by have := hI.v2n; have := hI.nnt2; omega
  have hnn : nnt < 2^62 := by have := hI.nnt2; omega
  have h1 := fr_load ha.mem .nnt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .nnt rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hge : (st.sf == st.of) = decide ((nnt : Int) ≤ v2) := by
    have := cond_ge64 (BitVec.ofNat 64 v2) (BitVec.ofNat 64 nnt)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofInt_ofBytes_toBytes 64 8 rfl, hN.cnt, hR.rbx,
      BitVec.ofInt_natCast, toInt_ofNat64 (show v2 < 2^63 by omega),
      toInt_ofNat64 (show nnt < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (nnt : Int) ≤ v2
  · simp only [hge, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, ha.kbCongr rfl rfl rfl rfl, hR.kbCongr rfl rfl⟩)
  simp only [hge, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hvn : v2 < nnt := by omega
  have hw := hI.wpS v2 hvn
  have hn2 := hI.nnt2
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hw2 : s.workperm v2 < 2147483648 := by omega
  have h2 := fr_load ha.mem .wp
  obtain ⟨F, h3⟩ := wp_load ha.mem (i := v2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact slot_eq ha.rsp .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, ha.fix.wp,
    BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_bv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hR.rbx, idx_addrK 4 v2 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    rb_sxN _ hw.1 hw2]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .lab) ?_
    tsimp; exact slot_eq ha.rsp .lab rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .ptn) ?_
    tsimp; exact slot_eq ha.rsp .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .lev) ?_
    tsimp; exact slot_eq ha.rsp .lev rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, ha.fix.lab,
    ha.fix.ptn, ha.fix.lev, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rename_i x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  exact .done _ (Or.inr ⟨hvn, rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, hR.rbx, hR.r15⟩⟩)

set_option maxHeartbeats 1000000 in
theorem rh_w (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (st v2 : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hc : MapWc P st v2 d) (hst : st < P.n) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tA kW1 ∧ At t P s fr q.data ∧
          MapW1 P st v2 st ((P.lab st).toNat / 64) ((P.lab st).toNat / 64) q.data)
      ⟨d, tA kW⟩ := by
  have hnl := hF.nlt
  have hl := hF.lab st hst
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hl2 : P.lab st < 2147483648 := by omega
  obtain ⟨F, h3⟩ := lab_load ha.mem hst
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hc.r12, hc.rax, idx_addrK 4 st (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    rb_sxN _ hl.1 hl2]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All,
    Track4.Fn.ofNat_toNat_bv, rb_ushr6 _ (show (P.lab st).toNat < 2^64 by omega)]
  intro af
  sym =>
  kstep 2
  tactic =>
  simp only [Track4.Fn.ofNat_toNat_bv]
  exact .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl, ⟨hc.rax, hc.r11, hc.r12, hc.r13, hc.rdx, hc.rbx, hc.r15⟩,
    hc.rax, rfl, rfl⟩

/-- Directive 118 of the pair setup (`b` loaded, its mask made). -/
structure KbRP3 (P : TP) (a b v2 : Nat) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 b
  rsi : d.regs.rsi.toBitVec = bit a
  rdi : d.regs.rdi.toBitVec = P.g + BitVec.ofNat 64 (8 * (a / 64))
  r8 : d.regs.r8.toBitVec = bit b
  r10 : d.regs.r10.toBitVec = P.g
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB
  rdx : d.regs.rdx.toBitVec = 0#64

theorem rb_lea8 (a : BitVec 64) {q : Nat} (hq : q < 2 ^ 40) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 q).toInt * ((8 : Nat) : Int)) = a + BitVec.ofNat 64 (8 * q) := by
  rw [Track3.Refine.toInt_ofNat64 (by omega)]
  have e : ((q : Int) * ((8 : Nat) : Int)) = ((8 * q : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]

set_option maxHeartbeats 1000000 in
theorem rh_p3 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (a b v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hc : KbRP3 P a b v2 d) (hb : b < P.n) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tA kP ∧ At t P s fr q.data ∧ MapP P nnt a b v2 0 0 q.data)
      ⟨d, tA 118⟩ := by
  have hnl := hF.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All,
    Track4.Fn.ofNat_toNat_bv, hc.rcx, rb_ushr6 _ (show b < 2^64 by omega)]
  intro af
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .wpc) ?_
    tsimp; exact slot_eq ha.rsp .wpc rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .m) ?_
    tsimp; exact slot_eq ha.rsp .m rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, hN.wpc,
    ha.fix.m, BitVec.ofInt_toInt, BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_u64,
    Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, BitVec.setWidth_eq,
    hc.r10, rb_lea8 _ (show b / 64 < 2^40 by omega)]
  rename_i x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  exact .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨rfl, hc.rdx, hc.rsi, hc.rdi, hc.r8, rfl, rfl, rfl, hc.rbx, hc.r15⟩⟩

/-- Directive 113 of the pair setup (`a` loaded, its mask made). -/
structure KbRP2 (P : TP) (st a v2 : Nat) (d : MachineData) : Prop where
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 st
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 a
  rsi : d.regs.rsi.toBitVec = bit a
  r10 : d.regs.r10.toBitVec = P.g
  r12 : d.regs.r12.toBitVec = P.pl
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB
  rdx : d.regs.rdx.toBitVec = 0#64

set_option maxHeartbeats 1000000 in
theorem rh_p2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (st a v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hc : KbRP2 P st a v2 d) (ha' : a < P.n)
    (hst : st + 1 < P.n) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tA kP ∧ At t P s fr q.data ∧
        MapP P nnt a (P.lab (st + 1)).toNat v2 0 0 q.data)
      ⟨d, tA 113⟩ := by
  have hnl := hF.nlt
  have hl' := hF.lab (st + 1) hst
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hl2' : P.lab (st + 1) < 2147483648 := by omega
  obtain ⟨F', h4⟩ := lab_load ha.mem hst
  have hbn : (P.lab (st + 1)).toNat < P.n := (Int.toNat_lt hl'.1).mpr hl'.2
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All,
    Track4.Fn.ofNat_toNat_bv, hc.rcx, rb_ushr6 _ (show a < 2^64 by omega)]
  intro af
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    tsimp; rw [hc.r12, hc.rax, idx_addrK 4 st (by omega)]; exact rb_addr4 _ _
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    rb_sxN _ hl'.1 hl2']
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcn : cnt = (P.lab (st + 1)).toNat % 64 := by
    simp only [cnt, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcn
  simp only [Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hc.r10,
    rb_lea8 _ (show a / 64 < 2^40 by omega)]
  have key : ∀ q : MachineData, q.regs.rsp = d.regs.rsp → q.df = d.df → q.rom = d.rom →
      q.dmem = d.dmem → KbRP3 P a (P.lab (st + 1)).toNat v2 q →
      Eventually (step1 t3tcProg.toExecutable)
        (fun q => q.pc = tA kP ∧ At t P s fr q.data ∧
          MapP P nnt a (P.lab (st + 1)).toNat v2 0 0 q.data) ⟨q, tA 118⟩ :=
    fun q h1 h2 h3 h4 hq => rh_p3 t P s fr q a _ v2 nnt hF (ha.kbCongr h1 h2 h3 h4) hN hq hbn
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    refine key _ rfl rfl rfl rfl ⟨rfl, hc.rsi, rfl, ?_, hc.r10, hc.rbx, hc.r15, hc.rdx⟩
    show _ = (1#64 <<< 63) >>> ((P.lab (st + 1)).toNat % 64)
    rw [hz]; rfl
  simp only [Kraken.Effects.All]; intro af2
  split
  · split
    · exact key _ rfl rfl rfl rfl ⟨rfl, hc.rsi, rfl, rfl, hc.r10, hc.rbx, hc.r15, hc.rdx⟩
    · simp only [Kraken.Effects.All]; intro of
      exact key _ rfl rfl rfl rfl ⟨rfl, hc.rsi, rfl, rfl, hc.r10, hc.rbx, hc.r15, hc.rdx⟩
  · exfalso; omega

set_option maxHeartbeats 1000000 in
theorem rh_p1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (st v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hc : MapWc P st v2 d) (hst : st + 1 < P.n) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tA kP ∧ At t P s fr q.data ∧
          MapP P nnt (P.lab st).toNat (P.lab (st + 1)).toNat v2 0 0 q.data)
      ⟨d, tA 109⟩ := by
  have hnl := hF.nlt
  have hl := hF.lab st (by omega)
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hl2 : P.lab st < 2147483648 := by omega
  have han : (P.lab st).toNat < P.n := (Int.toNat_lt hl.1).mpr hl.2
  obtain ⟨F, h3⟩ := lab_load ha.mem (i := st) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .g) ?_
    tsimp; exact slot_eq0 ha.rsp
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hc.r12, hc.rax, idx_addrK 4 st (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    rb_sxN _ hl.1 hl2, rb_ofInt8, ha.fix.g, BitVec.ofInt_toInt]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcn : cnt = (P.lab st).toNat % 64 := by
    simp only [cnt, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcn
  have key : ∀ q : MachineData, q.regs.rsp = d.regs.rsp → q.df = d.df → q.rom = d.rom →
      q.dmem = d.dmem → KbRP2 P st (P.lab st).toNat v2 q →
      Eventually (step1 t3tcProg.toExecutable)
        (fun q => q.pc = tA kP ∧ At t P s fr q.data ∧
          MapP P nnt (P.lab st).toNat (P.lab (st + 1)).toNat v2 0 0 q.data) ⟨q, tA 113⟩ :=
    fun q h1 h2 h3 h4 hq => rh_p2 t P s fr q st _ v2 nnt hF (ha.kbCongr h1 h2 h3 h4) hN hq han hst
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    refine key _ rfl rfl rfl rfl ⟨hc.rax, rfl, ?_, rfl, hc.r12, hc.rbx, hc.r15, hc.rdx⟩
    show _ = (1#64 <<< 63) >>> ((P.lab st).toNat % 64)
    rw [hz]; rfl
  simp only [Kraken.Effects.All]; intro af2
  split
  · split
    · exact key _ rfl rfl rfl rfl ⟨hc.rax, rfl, rfl, rfl, hc.r12, hc.rbx, hc.r15, hc.rdx⟩
    · simp only [Kraken.Effects.All]; intro of
      exact key _ rfl rfl rfl rfl ⟨hc.rax, rfl, rfl, rfl, hc.r12, hc.rbx, hc.r15, hc.rdx⟩
  · exfalso; omega

set_option maxHeartbeats 1000000 in
theorem rh_cmp (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (st v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hc : MapWc P st v2 d) (hst : st + 1 < P.n) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => (P.ptn (st + 1) ≤ P.level ∧ q.pc = tA kP ∧ At t P s fr q.data ∧
          MapP P nnt (P.lab st).toNat (P.lab (st + 1)).toNat v2 0 0 q.data) ∨
        (P.level < P.ptn (st + 1) ∧ q.pc = tA kW1 ∧ At t P s fr q.data ∧
          MapW1 P st v2 st ((P.lab st).toNat / 64) ((P.lab st).toNat / 64) q.data))
      ⟨d, tA 107⟩ := by
  have hnl := hF.nlt
  have hp := hF.ptn (st + 1) hst
  have hlv := hF.levlt
  obtain ⟨F, h3⟩ := ptn_load ha.mem hst
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hc.r13, hc.rax, idx_addrK 4 st (by omega)]; exact rb_addr4 _ _
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v sf
  have hI1 : -2147483648 ≤ P.ptn (st + 1) := by omega
  have hI2 : P.ptn (st + 1) < 2147483648 := hp.2
  have hL : P.level < 2 ^ 31 := by omega
  have hg : (!sf.zf && (sf.sf == sf.of)) = decide ((P.level : Int) < P.ptn (st + 1)) := by
    have := cond_g32 (BitVec.ofInt 32 (P.ptn (st + 1))) (BitVec.ofNat 32 P.level)
    rw [Track3.Refine.toInt_ofInt32 hI1 hI2, Track3.Refine.toInt_ofNat32 hL] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [sf, v, ofInt_ofBytes_toBytes 32 4 rfl,
      Track3.Refine.ofNat32_toNat, hc.r11, Track3.Refine.setWidth32_ofNat,
      Track3.Refine.toInt_ofInt32 hI1 hI2, Track3.Refine.toInt_ofNat32 hL]
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  have hcd : MapWc P st v2 { d with status := sf } :=
    ⟨hc.rax, hc.r11, hc.r12, hc.r13, hc.rdx, hc.rbx, hc.r15⟩
  have hd' : At t P s fr { d with status := sf } := ha.kbCongr rfl rfl rfl rfl
  by_cases hlt : (P.level : Int) < P.ptn (st + 1)
  · simp only [hg, decide_eq_true hlt, ↓reduceIte]
    exact eventually_weaken _ _ _ _ (fun q ⟨h1, h2, h3⟩ => Or.inr ⟨hlt, h1, h2, h3⟩)
      (rh_w t P s fr _ st v2 hF hd' hcd (by omega))
  · simp only [hg, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact eventually_weaken _ _ _ _ (fun q ⟨h1, h2, h3⟩ => Or.inl ⟨Int.not_lt.mp hlt, h1, h2, h3⟩)
      (rh_p1 t P s fr _ st v2 nnt hF hd' hN hcd hst)

end Track3.Targetcell
