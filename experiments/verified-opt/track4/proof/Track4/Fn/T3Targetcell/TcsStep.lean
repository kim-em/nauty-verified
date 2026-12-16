import Track4.Fn.T3Targetcell.TcsProg
import Track4.Fn.T3Targetcell.SegHLib
import Track4.Fn.T3Refine.Ini4Step

/-!
# D15-TS: `t3_tcs` (`t3tcsProg`, targetcell's S loop, four `ptn` entries per pass): the steps

Directive indices of `t3tcsProg`: 0 `.Ls_4` (label; `lea 4(%rax),%rdx; cmp %r9,%rdx; jg .Ls_1`),
4/6/8/10 the tests of `ptn[i]` .. `ptn[i+3]` (`jg` to 20/18/16/14), 12 `mov %rdx,%rax; jmp .Ls_4`,
14/16/18 `.Ls_n3`..`.Ls_n1` (`incq %rax`), 20 `.Ls_n0` (`workperm[nnt++] = i`), 23 `.Ls_scan`
(`incq %rax`; test `ptn[i]`, `jg .Ls_scan`), 27 `incq %rax; jmp .Ls_4`, 29 `.Ls_1` (`cmp %r9,%rax;
jge .Ls_done`; test `ptn[i]`, `jg .Ls_n0`; `incq`; `jmp .Ls_1`), 36 `.Ls_done` (`jmp .Ltc_S_done`,
rel `-6572` from directive 38).

Every step keeps the registers of `MapS` but `rax` (`rbp` at the store) and `rdx` (`TKeep`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes iu_lea4' iu_addr iu_succ
  idx_addrK toInt_ofNat64 toInt_ofNat32 toInt_ofInt32 cond_g32 cond_g64 cond_ge64 ofNat32_toNat
  setWidth32_ofNat)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Directive `k` of `t3_tcs`. -/
noncomputable abbrev sA [WellFormedLayout t3tcsProg] (k : Nat) : Int64 :=
  t3tcsProg.toExecutable.addrOf k

/-- What `t3_tcs` keeps (but at the store): `MapS`'s registers but `rax`, `rsp`, the memory. -/
structure TKeep (d d' : MachineData) : Prop where
  rsp : d'.regs.rsp = d.regs.rsp
  rbp : d'.regs.rbp = d.regs.rbp
  r9 : d'.regs.r9 = d.regs.r9
  r13 : d'.regs.r13 = d.regs.r13
  rcx : d'.regs.rcx = d.regs.rcx
  r14 : d'.regs.r14 = d.regs.r14
  r15 : d'.regs.r15 = d.regs.r15
  r12 : d'.regs.r12 = d.regs.r12
  dmem : d'.dmem = d.dmem
  rom : d'.rom = d.rom
  df : d'.df = d.df

theorem TKeep.refl (d : MachineData) : TKeep d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TKeep.trans {a b c : MachineData} (h1 : TKeep a b) (h2 : TKeep b c) : TKeep a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5,
    h2.6.trans h1.6, h2.7.trans h1.7, h2.8.trans h1.8, h2.9.trans h1.9, h2.10.trans h1.10,
    h2.11.trans h1.11⟩

theorem TKeep.at {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : TKeep d d') (ha : At t P s fr d) : At t P s fr d' :=
  ha.ka_congr h.rsp h.df h.rom h.dmem

theorem TKeep.mapS {P : TP} {i nnt i' : Nat} {d d' : MachineData} (h : TKeep d d')
    (hm : MapS P i nnt d) (hax : d'.regs.rax.toBitVec = BitVec.ofNat 64 i') : MapS P i' nnt d' :=
  hm.ka_rax h.rbp h.r9 h.r13 h.rcx h.r14 h.r15 h.r12 hax

variable [WellFormedLayout t3tcsProg]

set_option maxHeartbeats 1000000 in
/-- 0 (`.Ls_4`): `rdx = i + 4`. -/
theorem ts_lea (d : MachineData) (i : Nat) {Q : MachineState → Prop}
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hk : THide (∀ d' : MachineData, TKeep d d' → d'.regs.rax = d.regs.rax →
      d'.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 4) →
      Eventually (step1 t3tcsProg.toExecutable) Q ⟨d', sA 2⟩)) :
    Eventually (step1 t3tcsProg.toExecutable) Q ⟨d, sA 0⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine hk.out _ (by constructor <;> rfl) rfl ?_
  simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact iu_lea4' _ _ hax

set_option maxHeartbeats 1000000 in
/-- 2: `cmp %r9,%rdx; jg .Ls_1`. -/
theorem ts_cmp (P : TP) (d : MachineData) (i nnt : Nat) (hP : Fx P) (hm : MapS P i nnt d)
    (hc : i ≤ P.n) (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 4)) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = d.regs ∧ ((P.n < i + 4 ∧ st.pc = sA 29) ∨ (i + 4 ≤ P.n ∧ st.pc = sA 4)))
      ⟨d, sA 2⟩ := by
  have hn := hP.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.n : Int) < ((i + 4 : Nat) : Int)) := by
    have := cond_g64 (BitVec.ofNat 64 (i + 4)) (BitVec.ofNat 64 P.n)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, hdx, hm.r9, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv,
      toInt_ofNat64 (show i + 4 < 2^63 by omega), toInt_ofNat64 (show P.n < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h : (P.n : Int) < ((i + 4 : Nat) : Int)
  · simp only [hgt, decide_eq_true h, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩
  · simp only [hgt, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- 29 (`.Ls_1`): `cmp %r9,%rax; jge .Ls_done`. -/
theorem ts_ge (P : TP) (d : MachineData) (i nnt : Nat) (hP : Fx P) (hm : MapS P i nnt d)
    (hc : i ≤ P.n) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = d.regs ∧ ((P.n ≤ i ∧ st.pc = sA 36) ∨ (i < P.n ∧ st.pc = sA 32)))
      ⟨d, sA 29⟩ := by
  have hn := hP.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hge : (st.sf == st.of) = decide ((P.n : Int) ≤ i) := by
    have := cond_ge64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 P.n)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, hm.rax, hm.r9, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv,
      toInt_ofNat64 (show i < 2^63 by omega), toInt_ofNat64 (show P.n < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h : (P.n : Int) ≤ i
  · simp only [hge, decide_eq_true h, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩
  · simp only [hge, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨by omega, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[i + 0]` at directive 4: `jg` to 20, else on to 6. -/
theorem ts_t4 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapS P i nnt d) (hc : i + 0 < P.n) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < P.ptn (i + 0) ∧ st.pc = sA 20) ∨
        (P.ptn (i + 0) ≤ P.level ∧ st.pc = sA 6)))
      ⟨d, sA 4⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  have e3 : (BitVec.ofInt 32 (P.ptn (i + 0))).toInt = P.ptn (i + 0) := by
    have := hP.ptn _ hc
    exact toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hm.rax]
    rw [Nat.add_zero, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < P.ptn (i + 0)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (P.ptn (i + 0))))) (BitVec.ofNat 32 P.level)
    rw [ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.rcx,
      ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < P.ptn (i + 0)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[i + 1]` at directive 6: `jg` to 18, else on to 8. -/
theorem ts_t6 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapS P i nnt d) (hc : i + 1 < P.n) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < P.ptn (i + 1) ∧ st.pc = sA 18) ∨
        (P.ptn (i + 1) ≤ P.level ∧ st.pc = sA 8)))
      ⟨d, sA 6⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  have e3 : (BitVec.ofInt 32 (P.ptn (i + 1))).toInt = P.ptn (i + 1) := by
    have := hP.ptn _ hc
    exact toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hm.rax]
    refine (iu_addr _ i 1 _ ?_ ?_).symm
    · rfl
    · omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < P.ptn (i + 1)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (P.ptn (i + 1))))) (BitVec.ofNat 32 P.level)
    rw [ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.rcx,
      ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < P.ptn (i + 1)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[i + 2]` at directive 8: `jg` to 16, else on to 10. -/
theorem ts_t8 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapS P i nnt d) (hc : i + 2 < P.n) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < P.ptn (i + 2) ∧ st.pc = sA 16) ∨
        (P.ptn (i + 2) ≤ P.level ∧ st.pc = sA 10)))
      ⟨d, sA 8⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  have e3 : (BitVec.ofInt 32 (P.ptn (i + 2))).toInt = P.ptn (i + 2) := by
    have := hP.ptn _ hc
    exact toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hm.rax]
    refine (iu_addr _ i 2 _ ?_ ?_).symm
    · rfl
    · omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < P.ptn (i + 2)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (P.ptn (i + 2))))) (BitVec.ofNat 32 P.level)
    rw [ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.rcx,
      ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < P.ptn (i + 2)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[i + 3]` at directive 10: `jg` to 14, else on to 12. -/
theorem ts_t10 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapS P i nnt d) (hc : i + 3 < P.n) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < P.ptn (i + 3) ∧ st.pc = sA 14) ∨
        (P.ptn (i + 3) ≤ P.level ∧ st.pc = sA 12)))
      ⟨d, sA 10⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  have e3 : (BitVec.ofInt 32 (P.ptn (i + 3))).toInt = P.ptn (i + 3) := by
    have := hP.ptn _ hc
    exact toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hm.rax]
    refine (iu_addr _ i 3 _ ?_ ?_).symm
    · rfl
    · omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < P.ptn (i + 3)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (P.ptn (i + 3))))) (BitVec.ofNat 32 P.level)
    rw [ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.rcx,
      ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < P.ptn (i + 3)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[i + 0]` at directive 25: `jg` to 23, else on to 27. -/
theorem ts_t25 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapS P i nnt d) (hc : i + 0 < P.n) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < P.ptn (i + 0) ∧ st.pc = sA 23) ∨
        (P.ptn (i + 0) ≤ P.level ∧ st.pc = sA 27)))
      ⟨d, sA 25⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  have e3 : (BitVec.ofInt 32 (P.ptn (i + 0))).toInt = P.ptn (i + 0) := by
    have := hP.ptn _ hc
    exact toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hm.rax]
    rw [Nat.add_zero, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < P.ptn (i + 0)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (P.ptn (i + 0))))) (BitVec.ofNat 32 P.level)
    rw [ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.rcx,
      ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < P.ptn (i + 0)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The test of `ptn[i + 0]` at directive 32: `jg` to 20, else on to 34. -/
theorem ts_t32 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapS P i nnt d) (hc : i + 0 < P.n) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧ st.data.regs = d.regs ∧
      (((P.level : Int) < P.ptn (i + 0) ∧ st.pc = sA 20) ∨
        (P.ptn (i + 0) ≤ P.level ∧ st.pc = sA 34)))
      ⟨d, sA 32⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hc
  have e3 : (BitVec.ofInt 32 (P.ptn (i + 0))).toInt = P.ptn (i + 0) := by
    have := hP.ptn _ hc
    exact toInt_ofInt32 (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hm.rax]
    rw [Nat.add_zero, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < P.ptn (i + 0)) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (P.ptn (i + 0))))) (BitVec.ofNat 32 P.level)
    rw [ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.rcx,
      ofInt_ofBytes_toBytes 32 4 rfl, e3, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < P.ptn (i + 0)
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inl ⟨hp, rfl⟩⟩
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by constructor <;> rfl, rfl, Or.inr ⟨Int.not_lt.mp hp, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- `incq %rax` at directive 15 (from 14), on to 16. -/
theorem ts_inc15 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = sA 16)
      ⟨d, sA 14⟩ := by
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
theorem ts_inc17 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = sA 18)
      ⟨d, sA 16⟩ := by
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
theorem ts_inc19 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = sA 20)
      ⟨d, sA 18⟩ := by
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
/-- `incq %rax` at directive 24 (from 23), on to 25. -/
theorem ts_inc24 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = sA 25)
      ⟨d, sA 23⟩ := by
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
theorem ts_inc27 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = sA 28)
      ⟨d, sA 27⟩ := by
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
/-- `incq %rax` at directive 34 (from 34), on to 35. -/
theorem ts_inc34 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = { d.regs with rax := ⟨BitVec.ofNat 64 (x + 1)⟩ } ∧ st.pc = sA 35)
      ⟨d, sA 34⟩ := by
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
/-- `.Ls_done` (36): `jmp .Ltc_S_done`. -/
theorem ts_done (d : MachineData) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => st.data = d ∧ st.pc = sA 38 + -6572)
      ⟨d, sA 36⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `jmp .Ls_4` (28). -/
theorem ts_back0 (d : MachineData) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => st.data = d ∧ st.pc = sA 0)
      ⟨d, sA 28⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- `jmp .Ls_1` (35). -/
theorem ts_back1 (d : MachineData) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => st.data = d ∧ st.pc = sA 29)
      ⟨d, sA 35⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- 12: `mov %rdx,%rax; jmp .Ls_4`. -/
theorem ts_next4 (d : MachineData) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => TKeep d st.data ∧
      st.data.regs = { d.regs with rax := d.regs.rdx } ∧ st.pc = sA 0)
      ⟨d, sA 12⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨by constructor <;> rfl, ?_, rfl⟩
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
/-- `.Ls_n0` (20): `workperm[nnt] = i; ++nnt`, on to `.Ls_scan` (23). -/
theorem ts_store (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapS P i nnt d) (hi : i < P.n) (hnn : nnt ≤ i) :
    Eventually (step1 t3tcsProg.toExecutable) (fun st => st.pc = sA 23 ∧
      At t P { s with workperm := upd s.workperm nnt (i : Int) } fr st.data ∧
      MapS P i (nnt + 1) st.data)
      ⟨d, sA 20⟩ := by
  have hn := hP.nlt
  have hnn' : nnt < P.n := by omega
  have ew : P.pW + BitVec.ofInt 64 ((BitVec.ofNat 64 nnt).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pW nnt := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  obtain ⟨Fw, hFw⟩ := wp_load ha.mem hnn'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hm.r14, hm.rbp, ew]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hm.r14, hm.rbp, ew, hm.rax, setWidth32_ofNat, toInt_ofNat32 (by omega)]
  refine KA.gen_body _ _ (wp_store ha.mem hnn' (i : Int)) fun m1 hm1 => ?_
  sym => kstep 1; tactic =>
  refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩,
    ⟨hm.rax, ?_, hm.r9, hm.r13, hm.rcx, hm.r14, hm.r15, hm.r12⟩⟩
  tsimp
  rw [hm.rbp]; exact Track3.Refine.ofNat64_add_one nnt

end Track3.Targetcell
