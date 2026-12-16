import Track4.Fn.T3Refine.Init
import Track4.Fn.T3Refine.Finish

/-!
# `.Lpicked` to the pass: `SegSplit2E` (CT3)

`sp_del`/`sp_del_b`: `DELELEMENT(active, split1)` (the `shr %cl` count `split1 % 64` may be
0, hence the split into the part before and after it); `sp_end`: the model's `split2E`
(`split1` if `ptn[split1] <= level`; else `count[split1+1]` (`sp_load`) at a cell start, else the
bottom-tested scan `.Lsplit2` (`sp_scan_bot`)); `sp_mash`: `.Lsplit2_done` (`longcode = MASH(longcode, split1 + split2)`, the
T/NT dispatch).
-/

namespace Track3.Refine
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 2000000 in
theorem sp_del_b (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (h1 : split1 < P.n)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hdi : d.regs.rdi.toBitVec = cellAddr 8 P.pact (split1 / 64))
    (hax : d.regs.rax.toBitVec = bit split1) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kSplit2 ∧
      At t P { s with active := delElt s.active split1 } fr st.data ∧ MapT P st.data ∧
      st.data.regs.rdx.toBitVec = BitVec.ofNat 64 split1 ∧
      st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split1)
      ⟨d, (Kraken.Layout.apply t3Prog inferInstance).addrOf 101⟩ := by
  have hw : split1 / 64 < P.M := by have := hP.nM; omega
  obtain ⟨F1, hF1⟩ := active_load ha.mem hw
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hdi]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All]
  tsimp
  intro vaf
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    rw [hdi]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  rw [Kraken.Effects.All_require_write_access]
  change Eventually _ _ _
  tsimp
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hax]
  refine gen_body _ _ (store_eq (active_store ha.mem hw _) hdi.symm) fun m1 hm1 => ?_
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨hm.r12, hm.r13, hm.r14, hm.r15, hm.rbp⟩,
    hdx, hdx⟩

set_option maxHeartbeats 2000000 in
theorem sp_del (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (split1 : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (h1 : split1 < P.n)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kSplit2 ∧
      At t P { s with active := delElt s.active split1 } fr st.data ∧ MapT P st.data ∧
      st.data.regs.rdx.toBitVec = BitVec.ofNat 64 split1 ∧
      st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split1)
      ⟨d, tA kPicked⟩ := by
  have hn := hP.nlt
  have hw : split1 / 64 < P.M := by have := hP.nM; omega
  obtain ⟨F0, h0⟩ := act_arg_load ha.mem
  obtain ⟨F1, h1'⟩ := active_load ha.mem hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h0 ?_
    tsimp; rw [ha.rsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by
    simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, show ((6 : Nat) == 0) = false from rfl,
    show ((6 : Nat) == 1) = false from rfl, show (6 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte, hdx]
  have hsh : (BitVec.ofNat 64 split1).ushiftRight 6 = BitVec.ofNat 64 (split1 / 64) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
  simp only [hsh]
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = split1 % 64 := by
    simp (config := { zetaDelta := true }) only [cnt, hdx]
    rw [show (63 : Nat) = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat]; omega
  clear_value cnt; subst hcnt
  tsimp
  have hdi' : P.pact + BitVec.ofInt 64 ((BitVec.ofNat 64 (split1 / 64)).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 P.pact (split1 / 64) := by
    rw [idx_addrK 8 _ (by omega)]; rfl
  have hb : ∀ c, c = split1 % 64 → (9223372036854775808#64).ushiftRight c = bit split1 := by
    rintro c rfl; rfl
  by_cases hz : split1 % 64 = 0
  · simp only [hz, show ((0 : Nat) == 0) = true from rfl, ↓reduceIte]
    change Eventually _ _ _
    refine sp_del_b t P s fr _ split1 hP (ha.ini_congr rfl rfl rfl rfl) (hm.congr rfl rfl rfl rfl rfl) h1 hdx ?_ ?_
    · exact hdi'
    · show _ = bit split1
      rw [bit, hz]; rfl
  · have hz' : (split1 % 64 == 0) = false := by simp [hz]
    have hlt : split1 % 64 < 64 := Nat.mod_lt _ (by omega)
    simp only [hz', Bool.false_eq_true, ↓reduceIte, hlt, Kraken.Effects.All]
    intro af
    by_cases ho : split1 % 64 = 1
    · simp only [ho, show ((1 : Nat) == 1) = true from rfl, ↓reduceIte]
      change Eventually _ _ _
      exact sp_del_b t P s fr _ split1 hP (ha.ini_congr rfl rfl rfl rfl) (hm.congr rfl rfl rfl rfl rfl) h1 hdx
        hdi' (hb _ ho.symm)
    · have ho' : (split1 % 64 == 1) = false := by simp [ho]
      simp only [ho', Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      intro of
      change Eventually _ _ _
      exact sp_del_b t P s fr _ split1 hP (ha.ini_congr rfl rfl rfl rfl) (hm.congr rfl rfl rfl rfl rfl) h1 hdx
        hdi' (hb _ rfl)

/-- `-4(%p,%c,4)`: cell `c - 1` (NcSplitBase's `addr_m4`). -/
theorem sp_addr_m4 (p : BitVec 64) (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt (-4)) = cellAddr 4 p (c - 1) := by
  rw [idx_addrK 4 c (by omega), show Int64.toInt (-4) = -4 from by decide]
  simp only [cellAddr]
  have e : BitVec.ofNat 64 (4 * c) = BitVec.ofNat 64 (4 * (c - 1)) + 4#64 := by
    rw [show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [e, BitVec.add_assoc, BitVec.add_assoc, show (4#64) + BitVec.ofInt 64 (-4) = 0#64 from by decide,
    BitVec.add_zero]

set_option maxHeartbeats 1000000 in
/-- `.Lsplit2_end` (113): `split2 = count[split1+1]` (`movslq`), to `.Lsplit2_done`. -/
theorem sp_load (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (split1 split2 : Nat) (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d)
    (hs : endAt P.par s.count split1 = some split2)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kSplit2Done ∧
        st.data.regs = { d.regs with rsi := ⟨BitVec.ofNat 64 split2⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA 115⟩ := by
  have hn := hP.nlt
  have hE : (split1 : Int) < s.count (split1 + 1) ∧ s.count (split1 + 1) < P.n ∧
      split2 = (s.count (split1 + 1)).toNat := by
    unfold endAt at hs
    simp only at hs
    split at hs
    · rename_i h; simp only [TP.par_n] at h; exact ⟨h.1, h.2, (Option.some.inj hs).symm⟩
    · cases hs
  have h1' : split1 + 1 < P.n := by
    obtain ⟨he1, he2, -⟩ := hE
    have he1' : (split1 : Int) < s.count (split1 + 1) := he1
    have he2' : s.count (split1 + 1) < (P.n : Int) := he2
    omega
  obtain ⟨F0, hF0⟩ := count_load ha.mem h1'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF0 ?_
    tsimp; rw [hm.r14, hdx, ini_addr1 _ _ (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hv : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.count (split1 + 1))))) =
      BitVec.ofNat 64 split2 := by
    obtain ⟨he1, he2, he3⟩ := hE
    have he1' : (split1 : Int) < s.count (split1 + 1) := he1
    have he2' : s.count (split1 + 1) < (P.n : Int) := he2
    rw [ofInt_ofBytes_toBytes 32 4 rfl]
    apply BitVec.eq_of_toInt_eq
    rw [toInt_sx32 (by omega) (by omega), toInt_ofNat64 (by omega), he3, Int.toNat_of_nonneg (by omega)]
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hv]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The scan's bottom test at `j` (`rsi`, 110): `level < ptn[j]` loops (`.Lsplit2`, `++rsi`,
back to 110); otherwise it falls through to `jmp .Lsplit2_done`. -/
theorem sp_bot_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (j : Nat)
    (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (hj : j < P.n) (hpI : I32 (s.ptn j))
    (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 j) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (s.ptn j ≤ P.level ∧ st.pc = tA kSplit2Done ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (P.level < s.ptn j ∧ st.pc = tA 112 ∧
        st.data.regs = { d.regs with rsi := ⟨BitVec.ofNat 64 (j + 1)⟩ } ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA 112⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hsi, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hgt : (!st.zf && (st.sf == st.of)) = decide ((P.level : Int) < s.ptn j) := by
    have := cond_g32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn j)))) (BitVec.ofNat 32 P.level)
    rw [ini_toInt32 _ hpI, toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      ini_toInt32 _ hpI, toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : (P.level : Int) < s.ptn j
  · simp only [hgt, decide_eq_true hp, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (j + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hsi]
      exact ini_succ j
    clear_value w; subst hw
    exact .done _ (Or.inr ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hgt, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inl ⟨Int.not_lt.mp hp, rfl, rfl, rfl, rfl, rfl⟩)

/-- The bottom-tested `.Lsplit2` loop at 110, from `j` (`rsi`), to `.Lsplit2_done` with
`rsi = cellEnd`. -/
theorem sp_scan_bot (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), P.n - j = k → j < P.n → At t P s fr d → MapT P d →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 j →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kSplit2Done ∧
        st.data.regs = { d.regs with rsi := ⟨BitVec.ofNat 64 (cellEnd s.ptn P.level k j)⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA 112⟩ := by
  intro k
  induction k with
  | zero => intro j d hk hj; omega
  | succ k ih =>
    intro j d hk hj ha hm hsi
    refine eventually_trans _ _ _ _ (sp_bot_step t P s fr d j hP ha hm hj (hpI j hj) hsi) ?_
    rintro ⟨d1, pc1⟩ (⟨hp, hpc, hr, hme, hro, hdf⟩ | ⟨hp, hpc, hr, hme, hro, hdf⟩)
    · obtain rfl : pc1 = tA kSplit2Done := hpc
      refine .done _ ⟨rfl, ?_, hme, hro, hdf⟩
      simp only at hr
      rw [hr, cellEnd, if_neg (by omega)]
      have e : d.regs.rsi = ⟨BitVec.ofNat 64 j⟩ := by rw [← hsi]
      rw [← e]
    · obtain rfl : pc1 = tA 112 := hpc
      simp only at hr hme hro hdf
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) d1 (by omega) hj1
        (ha.ini_congr (by rw [hr]) hdf hro hme) (hm.congr (by rw [hr]) (by rw [hr]) (by rw [hr])
          (by rw [hr]) (by rw [hr])) (by rw [hr]))
      rintro st ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, h3.trans hme, h4.trans hro, h5.trans hdf⟩
      rw [h2, hr, cellEnd, if_pos (by omega)]

set_option maxHeartbeats 2000000 in
/-- `kSplit2` to `.Lsplit2_done` (`split2E`): `split2 = split1` if `ptn[split1] <= level`; else,
if `split1 = 0` or `ptn[split1-1] <= level`, `count[split1+1]` (`sp_load`); else the scan. -/
theorem sp_end (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (split1 split2 : Nat) (hP : Fx P) (ha : At t P s fr d) (hm : MapT P d) (h1 : split1 < P.n)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level)
    (hs : split2E P.par s split1 = some split2)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split1) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kSplit2Done ∧
        st.data.regs = { d.regs with rsi := ⟨BitVec.ofNat 64 split2⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, tA kSplit2⟩ := by
  have hn := hP.nlt
  have hlev := hP.levlt
  obtain ⟨F, hF⟩ := ptn_load ha.mem h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hm.r13, hdx, idx_addrK 4 split1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hle : ((st.sf != st.of) || st.zf) = decide (s.ptn split1 ≤ P.level) := by
    have := cond_le32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn split1)))) (BitVec.ofNat 32 P.level)
    rw [ini_toInt32 _ (hpI split1 h1), toInt_ofNat32 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofNat32_toNat, hm.r15, setWidth32_ofNat,
      ini_toInt32 _ (hpI split1 h1), toInt_ofNat32 (show P.level < 2^31 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hp : s.ptn split1 ≤ P.level
  · simp only [hle, decide_eq_true hp, ↓reduceIte]
    have h2 : split2 = split1 := by
      unfold split2E at hs
      split at hs
      · exact (Option.some.inj hs).symm
      · rename_i h; simp only [TP.par_level] at h; omega
    subst h2
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
    have e : d.regs.rsi = ⟨BitVec.ofNat 64 split2⟩ := by rw [← hsi]
    rw [← e]
  · simp only [hle, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    have hgt : ¬ s.ptn split1 ≤ (P.par.level : Int) := by simpa only [TP.par_level] using hp
    have hE : (split1 = 0 ∨ s.ptn (split1 - 1) ≤ P.level) →
        endAt P.par s.count split1 = some split2 := by
      intro hc
      have hc' : split1 = 0 ∨ s.ptn (split1 - 1) ≤ (P.par.level : Int) := by
        simpa only [TP.par_level] using hc
      unfold split2E at hs
      rw [if_neg hgt, if_pos hc'] at hs
      exact hs
    sym =>
    kstep 1
    tactic =>
    rename_i u _
    have hu : (u == BitVec.zero 32) = decide (split1 = 0) := by
      simp (config := {zetaDelta := true}) only [u, hdx, Nat.shiftRight_zero, BitVec.toNat_ofNat,
        BitVec.and_self]
      rw [Nat.mod_eq_of_lt (show split1 < 2^64 by omega)]
      by_cases h0 : split1 = 0
      · subst h0; rfl
      · simp only [h0, decide_false]
        rw [beq_eq_false_iff_ne]
        intro e; have := congrArg BitVec.toNat e; simp [BitVec.zero_eq] at this; omega
    clear_value u
    sym =>
    kstep 1
    tactic =>
    by_cases h0 : split1 = 0
    · simp only [hu, decide_eq_true h0, ↓reduceIte]
      change Eventually _ _ _
      refine eventually_weaken _ _ _ _ ?_ (sp_load t P s fr _ split1 split2 hP
        (ha.ini_congr rfl rfl rfl rfl) (hm.congr rfl rfl rfl rfl rfl) (hE (Or.inl h0)) hdx)
      rintro st ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
    · simp only [hu, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨F1, hF1⟩ := ptn_load ha.mem (show split1 - 1 < P.n by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq hF1 ?_
        tsimp; rw [hm.r13, hdx, sp_addr_m4 _ _ (by omega) (by omega)]
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      rename_i v3 st3
      have hle3 : ((st3.sf != st3.of) || st3.zf) = decide (s.ptn (split1 - 1) ≤ P.level) := by
        have hq := hpI (split1 - 1) (by omega)
        have := cond_le32 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.ptn (split1 - 1)))))
          (BitVec.ofNat 32 P.level)
        rw [ini_toInt32 _ hq, toInt_ofNat32 (by omega)] at this
        rw [← this]
        simp (config := {zetaDelta := true}) only [st3, v3, ofNat32_toNat, hm.r15, setWidth32_ofNat,
          ini_toInt32 _ hq, toInt_ofNat32 (show P.level < 2^31 by omega)]
      clear_value st3 v3
      sym =>
      kstep 1
      tactic =>
      by_cases hq : s.ptn (split1 - 1) ≤ P.level
      · simp only [hle3, decide_eq_true hq, ↓reduceIte]
        change Eventually _ _ _
        refine eventually_weaken _ _ _ _ ?_ (sp_load t P s fr _ split1 split2 hP
          (ha.ini_congr rfl rfl rfl rfl) (hm.congr rfl rfl rfl rfl rfl) (hE (Or.inr hq)) hdx)
        rintro st ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4, h5⟩
      · simp only [hle3, decide_eq_false hq, Bool.false_eq_true, ↓reduceIte]
        have hs2 : split2 = cellEnd s.ptn P.level (P.n - split1) split1 := by
          have hc' : ¬ (split1 = 0 ∨ s.ptn (split1 - 1) ≤ (P.par.level : Int)) := by
            simpa only [TP.par_level] using (show ¬ (split1 = 0 ∨ s.ptn (split1 - 1) ≤ P.level) by
              omega)
          unfold split2E at hs
          rw [if_neg hgt, if_neg hc'] at hs
          simp only [TP.par_level, TP.par_n] at hs
          exact (Option.some.inj hs).symm
        have hj1 : split1 + 1 < P.n := by
          rcases Nat.lt_or_ge (split1 + 1) P.n with h | h
          · exact h
          · exfalso; rw [show split1 = P.n - 1 by omega] at hp; omega
        sym =>
        kstep 1
        tactic =>
        rename_i w _
        have hw : w = BitVec.ofNat 64 (split1 + 1) := by
          simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hsi]
          exact ini_succ split1
        clear_value w; subst hw
        refine eventually_weaken _ _ _ _ ?_ (sp_scan_bot t P s fr hP hpI hlast (P.n - (split1 + 1))
          (split1 + 1) _ rfl hj1 (ha.ini_congr rfl rfl rfl rfl) (hm.congr rfl rfl rfl rfl rfl) rfl)
        rintro st ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, ?_, h3, h4, h5⟩
        rw [h2, hs2, show P.n - split1 = (P.n - (split1 + 1)) + 1 by omega, cellEnd,
          if_pos (by omega)]

set_option maxHeartbeats 2000000 in
theorem sp_mash (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (split1 split2 : Nat) (hP : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hm : MapT P d)
    (h1 : split1 < P.n) (h2 : split2 < P.n) (hlc : s.longcode < 2147483648)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split2) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      ∃ fr', At t P { s with longcode := mash s.longcode (split1 + split2) } fr' st.data ∧
        Loc { s with longcode := mash s.longcode (split1 + split2) } fr' ∧
        MapT P st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofNat 64 split1 ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split2 ∧
        ((st.pc = tA kT ∧ split1 = split2) ∨ (st.pc = tA kNt ∧ split1 ≠ split2)))
      ⟨d, tA kSplit2Done⟩ := by
  have hn := hP.nlt
  have h3 := fr_load ha.mem .lc
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hl.lc]
  sym =>
  kstep 3
  tactic =>
  tsimp
  have hmlt : mash s.longcode (split1 + split2) < 2^15 := Nat.and_lt_two_pow _ (by omega)
  have hv : BitVec.setWidth 64 (BitVec.setWidth 32 (d.regs.rdx.toBitVec +
      BitVec.ofInt 64 (d.regs.rsi.toBitVec.toInt * ((1 : Nat) : Int)) +
      (BitVec.ofInt 64 (s.longcode : Int) ^^^ 27421#64)) &&& 32767#32) =
      BitVec.ofNat 64 (mash s.longcode (split1 + split2)) := by
    have hE := mash_bv s.longcode (split1 + split2) (by omega) (by omega)
    rw [BitVec.ofNat_toNat] at hE
    rw [hdx, hsi, toInt_ofNat64 (by omega), show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one,
      BitVec.ofInt_natCast, BitVec.ofInt_natCast, ← BitVec.ofNat_add, hE]
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .lc) ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [toInt_ofNat64 (by omega)]
  refine gen_body _ _ (fr_store_eq ha.mem .lc (slot_eq ha.rsp .lc (k := 8) rfl) _) fun m1 hm1 => ?_
  have hofn : ∀ a b : Nat, a < 2^63 → b < 2^63 → (BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b) := by
    intro a b ha hb; constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · rintro rfl; rfl
  have hL : Loc { s with longcode := mash s.longcode (split1 + split2) }
      (setF fr .lc (mash s.longcode (split1 + split2) : Nat)) :=
    ⟨by simp, by simp [setF, hl.hint], by simp [setF, hl.maxpos]⟩
  have hA := fun (d' : MachineData) (h1 : d'.regs.rsp = d.regs.rsp) (h2 : d'.df = d.df)
      (h3 : d'.rom = d.rom) (h4 : d'.dmem = m1) =>
    (show At t P { s with longcode := mash s.longcode (split1 + split2) }
      (setF fr .lc (mash s.longcode (split1 + split2) : Nat)) d' from
      ⟨h1 ▸ ha.rsp, h2 ▸ ha.df, h3 ▸ ha.rom, h4 ▸ hm1, ha.fix.set .lc rfl _⟩)
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hz : st.zf = decide (split2 = split1) := by
    simp (config := {zetaDelta := true}) only [st, v, hsi, hdx, cond_z64, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
    exact decide_eq_decide.mpr (hofn _ _ (by omega) (by omega))
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases he : split2 = split1
  · simp only [hz, decide_eq_true he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, hA _ rfl rfl rfl rfl, hL, ⟨hm.r12, hm.r13, hm.r14, hm.r15, hm.rbp⟩, hdx, hsi,
      Or.inl ⟨rfl, he.symm⟩⟩
  · simp only [hz, decide_eq_false he, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨_, hA _ rfl rfl rfl rfl, hL, ⟨hm.r12, hm.r13, hm.r14, hm.r15, hm.rbp⟩, hdx, hsi,
      Or.inr ⟨rfl, Ne.symm he⟩⟩

/-- `split2E`'s result is the end of a cell starting at `split1 < n`. -/
theorem split2E_bnd {P : TP} {s : St} {split1 split2 : Nat} (h1 : split1 < P.n)
    (hlast : s.ptn (P.n - 1) ≤ P.level)
    (hs : split2E P.par s split1 = some split2) : split1 ≤ split2 ∧ split2 < P.n := by
  unfold split2E endAt at hs
  split at hs
  · obtain rfl := (Option.some.inj hs); omega
  · split at hs
    · simp only at hs
      split at hs
      · rename_i h
        have h1' : (split1 : Int) < s.count (split1 + 1) := h.1
        have h2' : s.count (split1 + 1) < (P.n : Int) := h.2
        obtain rfl := (Option.some.inj hs)
        omega
      · cases hs
    · obtain rfl := (Option.some.inj hs)
      obtain ⟨h3, h4, -, -⟩ := cellEnd_spec s.ptn P.level P.n hlast (P.n - split1) split1 h1
        (Nat.le_refl _)
      exact ⟨h3, h4⟩

/-- **`.Lpicked` to the pass** (CT3): `SegSplit2E`. -/
theorem seg_split2E : SegSplit2E := by
  intro t P s fr d split1 split2 hP ha hl hm hg hs h1 hsp hdx
  obtain ⟨-, h2⟩ := split2E_bnd h1 hg.ptnLast hsp
  refine eventually_trans _ _ _ _ (sp_del t P s fr d split1 hP ha hm h1 hdx) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, ha1, hm1, hdx1, hsi1⟩
  obtain rfl : pc1 = tA kSplit2 := hpc
  refine eventually_trans _ _ _ _ (sp_end t P { s with active := delElt s.active split1 } fr d1
    split1 split2 hP ha1 hm1 h1 hg.ptn32 hg.ptnLast hsp hdx1 hsi1) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, hr2, hme2, hro2, hdf2⟩
  obtain rfl : pc2 = tA kSplit2Done := hpc
  simp only at hr2 hme2 hro2 hdf2
  exact sp_mash t P _ fr d2 split1 split2 hP
    (ha1.ini_congr (by rw [hr2]) hdf2 hro2 hme2) ⟨hl.lc, hl.hint, hl.maxpos⟩
    (hm1.congr (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])) h1 h2 hs.lc
    (by rw [hr2]; exact hdx1) (by rw [hr2])

end Track3.Refine
