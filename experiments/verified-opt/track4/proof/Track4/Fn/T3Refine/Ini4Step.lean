import Track4.Fn.T3Refine.IniProg
import Track4.Fn.T3Refine.State

/-!
# D15-IU: `t3_ini` (`t3iniProg`, refine's `.Linit` head and singleton scan, four per pass)

Directive indices of `t3iniProg`: 0 `.Li_4` (label; `lea 4(%rax),%rcx; cmp %rbp,%rcx; jg .Li_1`),
4/6/8/10 the tests of `ptn[c]` .. `ptn[c+3]` (`jg` to 20/18/16/14), 12 `mov %rcx,%rax; jmp .Li_4`,
14/16/18 `.Li_ns3`..`.Li_ns1` (`incq %rax`), 20 `.Li_ns0` (`jmp .Linit_ns`, rel `-8169` from
directive 22), 22 `.Li_1` (`cmp %rbp,%rax; jge .Li_done`; test `ptn[c]`, `jg .Li_ns0`; `incq`;
`jmp .Li_1`), 29 `.Li_done` (`jmp .Linit_done`, rel `-8151` from directive 31).

Every step keeps the registers but `rax`, `rcx` (`IKeep`) and the memory.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Directive `k` of `t3_ini`. -/
noncomputable abbrev iA [WellFormedLayout t3iniProg] (k : Nat) : Int64 :=
  t3iniProg.toExecutable.addrOf k

/-- What `t3_ini` keeps: every register `t3_refine` reads later but `rax`/`rcx`, the memory. -/
structure IKeep (d d' : MachineData) : Prop where
  rsp : d'.regs.rsp = d.regs.rsp
  rdx : d'.regs.rdx = d.regs.rdx
  r8 : d'.regs.r8 = d.regs.r8
  r12 : d'.regs.r12 = d.regs.r12
  r13 : d'.regs.r13 = d.regs.r13
  r14 : d'.regs.r14 = d.regs.r14
  r15 : d'.regs.r15 = d.regs.r15
  rbp : d'.regs.rbp = d.regs.rbp
  dmem : d'.dmem = d.dmem
  rom : d'.rom = d.rom
  df : d'.df = d.df

theorem IKeep.refl (d : MachineData) : IKeep d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IKeep.trans {a b c : MachineData} (h1 : IKeep a b) (h2 : IKeep b c) : IKeep a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5,
    h2.6.trans h1.6, h2.7.trans h1.7, h2.8.trans h1.8, h2.9.trans h1.9, h2.10.trans h1.10,
    h2.11.trans h1.11⟩

theorem IKeep.mapT {P : TP} {d d' : MachineData} (h : IKeep d d') (hm : MapT P d) : MapT P d' :=
  hm.congr h.r12 h.r13 h.r14 h.r15 h.rbp

theorem IKeep.at {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : IKeep d d') (ha : At t P s fr d) : At t P s fr d' :=
  ⟨h.rsp ▸ ha.rsp, h.df ▸ ha.df, h.rom ▸ ha.rom, h.dmem ▸ ha.mem, ha.fix⟩

theorem iu_toInt32 (x : Int) (h : I32 x) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt = x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, toInt_ofInt32 h.1 h.2]

theorem iu_succ (j : Nat) : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem iu_lea4 (j : Nat) :
    BitVec.ofNat 64 j + BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 (j + 4) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]

/-- The address `D(base,x,4)` is cell `x + D/4`. -/
theorem iu_addr (p : BitVec 64) (c e : Nat) (D : Int64) (hD : BitVec.ofInt 64 (Int64.toInt D) = BitVec.ofNat 64 (4 * e))
    (hc : c < 2^61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((4 : Nat) : Int)) +
        BitVec.ofInt 64 (Int64.toInt D) = cellAddr 4 p (c + e) := by
  rw [idx_addrK 4 c (by omega), hD, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 4 * c + 4 * e = 4 * (c + e) by omega]

theorem iu_lea4' (x : UInt64) (c : Nat) (hx : x.toBitVec = BitVec.ofNat 64 c) :
    BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 (c + 4) := by
  rw [show x.toNat = x.toBitVec.toNat from rfl]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  have h1 : BitVec.ofInt 64 0 = 0#64 := by decide
  rw [h1, BitVec.add_zero, hx]; exact iu_lea4 c

variable [WellFormedLayout t3iniProg]

set_option maxHeartbeats 1000000 in
theorem iu_lea (d : MachineData) (c : Nat) {Q : MachineState → Prop}
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hk : THide (∀ d' : MachineData, IKeep d d' → d'.regs.rax = d.regs.rax →
      d'.regs.rcx.toBitVec = BitVec.ofNat 64 (c + 4) → Eventually (step1 t3iniProg.toExecutable) Q ⟨d', iA 2⟩)) :
    Eventually (step1 t3iniProg.toExecutable) Q ⟨d, iA 0⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine hk.out _ (by constructor <;> rfl) rfl ?_
  simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact iu_lea4' _ _ hax

set_option maxHeartbeats 1000000 in
/-- `.Li_4` (0) at `c` (`rax`): `rcx = c + 4`; `c + 4 > n` to `.Li_1` (22), else to the first
test (4). -/
theorem iu_cmp (P : TP) (d : MachineData) (c : Nat) (hP : Fx P) (hm : MapT P d) (hc : c ≤ P.n)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (c + 4)) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧
      st.data.regs.rax = d.regs.rax ∧ st.data.regs.rcx = d.regs.rcx ∧
      ((P.n < c + 4 ∧ st.pc = iA 22) ∨ (c + 4 ≤ P.n ∧ st.pc = iA 4)))
      ⟨d, iA 2⟩ := by
  have hn := hP.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.n : Int) < ((c + 4 : Nat) : Int)) := by
    have := cond_g64 (BitVec.ofNat 64 (c + 4)) (BitVec.ofNat 64 P.n)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, hcx, hm.rbp, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv,
      toInt_ofNat64 (show c + 4 < 2^63 by omega), toInt_ofNat64 (show P.n < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h : (P.n : Int) < ((c + 4 : Nat) : Int)
  · simp only [hgt, decide_eq_true h, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩
  · simp only [hgt, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[c + 0]` at directive 4: `jg` to 20, else on to 6. -/
theorem iu_t4 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hc : c + 0 < P.n) (hpI : I32 (s.ptn (c + 0)))
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < s.ptn (c + 0) ∧ st.pc = iA 20) ∨
        (s.ptn (c + 0) ≤ P.level ∧ st.pc = iA 6)))
      ⟨d, iA 4⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hax]
    rw [Nat.add_zero, idx_addrK 4 c (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn (c + 0)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn (c + 0))))) (BitVec.ofNat 32 P.level)
    rw [iu_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      iu_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn (c + 0)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[c + 1]` at directive 6: `jg` to 18, else on to 8. -/
theorem iu_t6 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hc : c + 1 < P.n) (hpI : I32 (s.ptn (c + 1)))
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < s.ptn (c + 1) ∧ st.pc = iA 18) ∨
        (s.ptn (c + 1) ≤ P.level ∧ st.pc = iA 8)))
      ⟨d, iA 6⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hax]
    refine (iu_addr _ c 1 _ ?_ ?_).symm
    · rfl
    · omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn (c + 1)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn (c + 1))))) (BitVec.ofNat 32 P.level)
    rw [iu_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      iu_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn (c + 1)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[c + 2]` at directive 8: `jg` to 16, else on to 10. -/
theorem iu_t8 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hc : c + 2 < P.n) (hpI : I32 (s.ptn (c + 2)))
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < s.ptn (c + 2) ∧ st.pc = iA 16) ∨
        (s.ptn (c + 2) ≤ P.level ∧ st.pc = iA 10)))
      ⟨d, iA 8⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hax]
    refine (iu_addr _ c 2 _ ?_ ?_).symm
    · rfl
    · omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn (c + 2)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn (c + 2))))) (BitVec.ofNat 32 P.level)
    rw [iu_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      iu_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn (c + 2)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[c + 3]` at directive 10: `jg` to 14, else on to 12. -/
theorem iu_t10 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hc : c + 3 < P.n) (hpI : I32 (s.ptn (c + 3)))
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < s.ptn (c + 3) ∧ st.pc = iA 14) ∨
        (s.ptn (c + 3) ≤ P.level ∧ st.pc = iA 12)))
      ⟨d, iA 10⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hax]
    refine (iu_addr _ c 3 _ ?_ ?_).symm
    · rfl
    · omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn (c + 3)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn (c + 3))))) (BitVec.ofNat 32 P.level)
    rw [iu_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      iu_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn (c + 3)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[c + 0]` at directive 25: `jg` to 20, else on to 27. -/
theorem iu_t25 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hc : c + 0 < P.n) (hpI : I32 (s.ptn (c + 0)))
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < s.ptn (c + 0) ∧ st.pc = iA 20) ∨
        (s.ptn (c + 0) ≤ P.level ∧ st.pc = iA 27)))
      ⟨d, iA 25⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hax]
    rw [Nat.add_zero, idx_addrK 4 c (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn (c + 0)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn (c + 0))))) (BitVec.ofNat 32 P.level)
    rw [iu_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      iu_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn (c + 0)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩


set_option maxHeartbeats 1000000 in
/-- `incq %rax` at directive 15 (from 14), on to 16. -/
theorem iu_inc15 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = iA 16)
      ⟨d, iA 14⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (x + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]
    exact iu_succ x
  clear_value w; subst hw
  exact .done _ ⟨by constructor <;> rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `incq %rax` at directive 17 (from 16), on to 18. -/
theorem iu_inc17 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = iA 18)
      ⟨d, iA 16⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (x + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]
    exact iu_succ x
  clear_value w; subst hw
  exact .done _ ⟨by constructor <;> rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `incq %rax` at directive 19 (from 18), on to 20. -/
theorem iu_inc19 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = iA 20)
      ⟨d, iA 18⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (x + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]
    exact iu_succ x
  clear_value w; subst hw
  exact .done _ ⟨by constructor <;> rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `incq %rax` at directive 27 (from 27), on to 28. -/
theorem iu_inc27 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = iA 28)
      ⟨d, iA 27⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (x + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]
    exact iu_succ x
  clear_value w; subst hw
  exact .done _ ⟨by constructor <;> rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `.Li_ns0` (20): `jmp .Linit_ns`. -/
theorem iu_ns0 (d : MachineData) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => st.data = d ∧ st.pc = iA 22 + -8169)
      ⟨d, iA 20⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `.Li_done` (29): `jmp .Linit_done`. -/
theorem iu_done (d : MachineData) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => st.data = d ∧ st.pc = iA 31 + -8151)
      ⟨d, iA 29⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `jmp .Li_1` (28). -/
theorem iu_back1 (d : MachineData) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => st.data = d ∧ st.pc = iA 22)
      ⟨d, iA 28⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- 12: `mov %rcx,%rax; jmp .Li_4`. -/
theorem iu_next4 (d : MachineData) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧
      st.data.regs = { d.regs with rax := d.regs.rcx } ∧ st.pc = iA 0)
      ⟨d, iA 12⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨by constructor <;> rfl, ?_, rfl⟩
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
/-- `.Li_1` (22) at `c` (`rax`): `c ≥ n` to `.Li_done`'s jump, else to the test (25). -/
theorem iu_ge (P : TP) (d : MachineData) (c : Nat) (hP : Fx P) (hm : MapT P d) (hc : c ≤ P.n)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3iniProg.toExecutable) (fun st => IKeep d st.data ∧
      st.data.regs = d.regs ∧ ((P.n ≤ c ∧ st.pc = iA 29) ∨ (c < P.n ∧ st.pc = iA 25)))
      ⟨d, iA 22⟩ := by
  have hn := hP.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hge : (st.sf == st.of) = decide ((P.n : Int) ≤ c) := by
    have := cond_ge64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 P.n)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, hax, hm.rbp, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv,
      toInt_ofNat64 (show c < 2^63 by omega), toInt_ofNat64 (show P.n < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h : (P.n : Int) ≤ c
  · simp only [hge, decide_eq_true h, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩
  · simp only [hge, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

end Track3.Refine
