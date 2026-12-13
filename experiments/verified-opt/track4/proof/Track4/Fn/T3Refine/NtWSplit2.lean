import Track4.Fn.T3Refine.NtW

/-!
# `SegSplit2` (`.Lpicked` to region T or `.Lnt`): `DELELEMENT(active, split1)`, the `split2` scan,
`MASH(longcode, split1 + split2)`, the branch
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The splitter's invariant: body, locals, Map T, `rdx = split1`. -/
structure Sp2I (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 : Nat)
    (d : MachineData) : Prop where
  ha : At t P s fr d
  loc : Loc s fr
  mapT : MapT P d
  rdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1

theorem Sp2I.congr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {split1 : Nat}
    {d d' : MachineData} (h : Sp2I t P s fr split1 d)
    (hsp : d'.regs.rsp = d.regs.rsp) (hdx : d'.regs.rdx = d.regs.rdx)
    (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h14 : d'.regs.r14 = d.regs.r14) (h15 : d'.regs.r15 = d.regs.r15)
    (hbp : d'.regs.rbp = d.regs.rbp) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) : Sp2I t P s fr split1 d' :=
  ⟨⟨hsp ▸ h.ha.rsp, hdf ▸ h.ha.df, hrom ▸ h.ha.rom, hm ▸ h.ha.mem, h.ha.fix⟩, h.loc,
    h.mapT.congr h12 h13 h14 h15 hbp, hdx ▸ h.rdx⟩

theorem sp2_arg_addr (r : BitVec 64) :
    r - 184#64 + BitVec.ofInt 64 (Int64.toInt 192) = r + 8#64 := by
  rw [show Int64.toInt 192 = 192 from by decide, show BitVec.ofInt 64 192 = 192#64 from rfl,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem sp2_ptn_val {x : Int} (h : I32 x) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) = BitVec.ofInt 32 x :=
  ofInt_ofBytes_toBytes 32 4 rfl x

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- Index 98: `active[split1 / 64] &= ~bit(split1)`, `split2 = split1`. -/
theorem sp2_and (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 : Nat)
    (hc : split1 / 64 < P.M) (d : MachineData) (h : Sp2I t P s fr split1 d)
    (hdi : d.regs.rdi.toBitVec = cellAddr 8 P.pact (split1 / 64))
    (hrax : d.regs.rax.toBitVec = ~~~bit split1) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 102 ∧
        Sp2I t P { s with active := delElt s.active split1 } fr split1 st.data ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split1)
      ⟨d, tA 100⟩ := by
  obtain ⟨F, hF⟩ := active_load h.ha.mem (i := split1 / 64) hc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hdi]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hdi]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  tsimp
  rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrax, hdi]
  have hm := active_store h.ha.mem hc (s.active (split1 / 64) &&& ~~~bit split1)
  generalize Mem.storeInt d.dmem (cellAddr 8 P.pact (split1 / 64)) 8
    (s.active (split1 / 64) &&& ~~~bit split1).toInt = dm at hm ⊢
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨⟨h.ha.rsp, h.ha.df, h.ha.rom, hm, h.ha.fix⟩,
    ⟨h.loc.lc, h.loc.hint, h.loc.maxpos⟩, h.mapT.congr rfl rfl rfl rfl rfl, h.rdx⟩, h.rdx⟩

set_option maxHeartbeats 1000000 in
/-- Index 97: `notq %rax`. -/
theorem sp2_not (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 : Nat)
    (hc : split1 / 64 < P.M) (d : MachineData) (h : Sp2I t P s fr split1 d)
    (hdi : d.regs.rdi.toBitVec = cellAddr 8 P.pact (split1 / 64))
    (hrax : d.regs.rax.toBitVec = bit split1) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 102 ∧
        Sp2I t P { s with active := delElt s.active split1 } fr split1 st.data ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split1)
      ⟨d, tA 99⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine sp2_and t P s fr split1 hc _ (h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hdi ?_
  simp (config := {zetaDelta := true}) only [hrax, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]

set_option maxHeartbeats 1000000 in
/-- Index 89 (`.Lpicked`): the word and the bit of `split1` in `active`. -/
theorem sp2_pick (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 : Nat)
    (hs1 : split1 < 2 ^ 31) (hc : split1 / 64 < P.M) (hM : P.M < 33554432) (d : MachineData)
    (h : Sp2I t P s fr split1 d) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 102 ∧
        Sp2I t P { s with active := delElt s.active split1 } fr split1 st.data ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split1)
      ⟨d, tA 91⟩ := by
  obtain ⟨F, hF⟩ := act_arg_load h.ha.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [h.ha.rsp, sp2_arg_addr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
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
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = split1 % 64 := by
    simp (config := {zetaDelta := true}) only [cnt, h.rdx, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcnt
  have hlt : split1 % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases h0 : split1 % 64 = 0
  · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
    refine sp2_not t P s fr split1 hc _ (h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ ?_
    · tsimp
      rw [h.rdx, nw_r9 _ _ (by omega), cellAddr]
    · show 9223372036854775808#64 = bit split1
      rw [← nw_bit_eq, h0]; rfl
  · have h0' : (split1 % 64 == 0) = false := by simp [h0]
    simp only [h0', hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af2
    split
    all_goals
      try intro _
      refine sp2_not t P s fr split1 hc _ (h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ ?_
      · tsimp
        rw [h.rdx, nw_r9 _ _ (by omega), cellAddr]
      · exact nw_bit_eq _

set_option maxHeartbeats 1000000 in
/-- `.Lsplit2` (index 100, `rsi = j`): `cellEnd` (the ptn scan). -/
theorem sp2_scan (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 : Nat)
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hptn : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j : Nat) (d : MachineData), j + k = P.n → j < P.n → Sp2I t P s fr split1 d →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 j →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 105 ∧ Sp2I t P s fr split1 st.data ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (cellEnd s.ptn (P.level : Int) k j))
      ⟨d, tA 102⟩
  | 0, j, d, hjk, hj, _, _ => by omega
  | k + 1, j, d, hjk, hj, h, hrsi => by
    obtain ⟨F, hF⟩ := ptn_load h.ha.mem (i := j) hj
    have hp := hptn j hj
    unfold I32 at hp
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF ?_
      tsimp
      rw [h.mapT.r13, hrsi, idx_addrK 4 j (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    rw [sp2_ptn_val (hptn j hj), ofNat32_toNat, h.mapT.r15, setWidth32_ofNat]
    refine gen_status _ _ (fun st hst => ?_)
    have hle : ((st.sf != st.of) || st.zf) = decide (s.ptn j ≤ (P.level : Int)) := by
      rw [← hst]
      show (((BitVec.ofInt 32 (s.ptn j) - BitVec.ofNat 32 P.level).msb !=
          ((BitVec.ofInt 32 (s.ptn j) - BitVec.ofNat 32 P.level).toInt !=
            (BitVec.ofInt 32 (s.ptn j)).toInt - (BitVec.ofNat 32 P.level).toInt)) ||
          (BitVec.ofInt 32 (s.ptn j) - BitVec.ofNat 32 P.level) == BitVec.zero 32) = _
      rw [cond_le32, toInt_ofInt32 (by omega) (by omega), toInt_ofNat32 (by omega)]
    clear hst
    by_cases hgt : (P.level : Int) < s.ptn j
    · rw [decide_eq_false (by omega)] at hle
      sym =>
      kstep 1
      tactic =>
      simp only [hle, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h' | h'
        · exact h'
        · exfalso; rw [show j = P.n - 1 by omega] at hgt; omega
      rw [show cellEnd s.ptn (P.level : Int) (k + 1) j = cellEnd s.ptn (P.level : Int) k (j + 1) by
        rw [cellEnd, if_pos hgt]]
      refine sp2_scan t P s fr split1 hn hlev hptn hlast k (j + 1) _ (by omega) hj1
        (h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
      simp (config := {zetaDelta := true}) only [hrsi, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      exact ofNat64_add_one j
    · rw [decide_eq_true (by omega)] at hle
      sym =>
      kstep 1
      tactic =>
      simp only [hle, ↓reduceIte]
      rw [show cellEnd s.ptn (P.level : Int) (k + 1) j = j by rw [cellEnd, if_neg hgt]]
      exact .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hrsi⟩

set_option maxHeartbeats 1000000 in
/-- `.Lsplit2_done` (index 105): `MASH(longcode, split1 + split2)`, then T or `.Lnt`. -/
theorem sp2_done (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 : Nat)
    (h12 : split1 ≤ split2) (hs2 : split2 < 1073741824) (hlc : s.longcode < 2147483648)
    (d : MachineData) (h : Sp2I t P s fr split1 d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split2) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => Sp2I t P { s with longcode := mash s.longcode (split1 + split2) }
          (setF fr .lc (mash s.longcode (split1 + split2) : Nat)) split1 st.data ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 split2 ∧
        ((st.pc = tA kT ∧ split1 = split2) ∨ (st.pc = tA kNt ∧ split1 ≠ split2)))
      ⟨d, tA 105⟩ := by
  have hlcf := fr_load h.ha.mem .lc
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hlcf ?_
    tsimp; exact slot_eq h.ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, h.loc.lc]
  sym =>
  kstep 3
  tactic =>
  rename_i v1 _ v2 _ v3 _
  have hv : BitVec.setWidth 64 v3 = BitVec.ofNat 64 (mash s.longcode (split1 + split2)) := by
    simp only [v3, v2, v1, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofInt_natCast]
    tsimp
    rw [h.rdx, hrsi, idx_addrK 1 split2 (by omega), Nat.one_mul, ← BitVec.ofNat_add,
      show ∀ y : BitVec 64, BitVec.setWidth 32 y = BitVec.ofNat 32 y.toNat from
        fun y => by apply BitVec.eq_of_toNat_eq; simp]
    exact nw_mash_val _ _ hlc (by omega)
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
  have hmv : (mash s.longcode (split1 + split2)) < 32768 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [toInt_ofNat64 (by omega)]
  have hm := fr_store' h.ha.mem h.ha.rsp .lc (k := 8) rfl ((mash s.longcode (split1 + split2) : Nat) : Int)
  have hI : Sp2I t P { s with longcode := mash s.longcode (split1 + split2) }
      (setF fr .lc (mash s.longcode (split1 + split2) : Nat)) split1
      { d with dmem := (Mem.storeInt d.dmem (d.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 8)) 8
          ((mash s.longcode (split1 + split2) : Nat) : Int)) } :=
    ⟨⟨h.ha.rsp, h.ha.df, h.ha.rom, hm, h.ha.fix.set .lc rfl _⟩,
      ⟨by simp [setF], by simp [setF, h.loc.hint], by simp [setF, h.loc.maxpos]⟩,
      h.mapT.congr rfl rfl rfl rfl rfl, h.rdx⟩
  generalize Mem.storeInt d.dmem (d.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 8)) 8
    ((mash s.longcode (split1 + split2) : Nat) : Int) = dm at hI ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : st.zf = decide (split2 = split1) := by
    simp (config := {zetaDelta := true}) only [h.rdx, hrsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_z64]
    by_cases he : split2 = split1
    · simp [he]
    · have : BitVec.ofNat 64 split2 ≠ BitVec.ofNat 64 split1 := by
        intro h'; have := congrArg BitVec.toNat h'; simp at this; omega
      simp [he, this]
  clear_value st v
  by_cases he : split2 = split1
  · rw [decide_eq_true he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hI.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hrsi, Or.inl ⟨rfl, he.symm⟩⟩
  · rw [decide_eq_false he] at hc
    sym =>
    kstep 1
    tactic =>
    simp only [hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨hI.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hrsi,
      Or.inr ⟨rfl, fun e => he e.symm⟩⟩

/-- **`SegSplit2`**: `.Lpicked` to region T or `.Lnt`. -/
theorem ntw_seg_split2 : SegSplit2 := by
  intro t P s fr d split1 hx ha hl hT hg hsc hs1 hrdx
  have hn := hx.nlt
  have hM := hx.Mlt
  have hnM := hx.nM
  have hce := cellEnd_spec s.ptn (P.level : Int) P.n hg.ptnLast (P.n - split1) split1 hs1
    (Nat.le_refl _)
  refine eventually_trans _ _ _ _
    (sp2_pick t P s fr split1 (by omega) (by omega) hM d ⟨ha, hl, hT, hrdx⟩) ?_
  rintro st1 ⟨hpc1, hI1, hrsi1⟩
  refine nw_at hpc1 (eventually_trans _ _ _ _
    (sp2_scan t P { s with active := delElt s.active split1 } fr split1 hn hx.levlt hg.ptn32
      hg.ptnLast (P.n - split1) split1 _ (by omega) hs1 hI1 hrsi1) ?_)
  rintro st2 ⟨hpc2, hI2, hrsi2⟩
  refine nw_at hpc2 (eventually_weaken _ _ _ _ ?_
    (sp2_done t P { s with active := delElt s.active split1 } fr split1 (split2Of P s split1)
      hce.1 (by have := hce.2.1; unfold split2Of; omega) hsc.lc _ hI2 hrsi2))
  rintro st ⟨hI, hrsi, hpc⟩
  exact ⟨_, hI.ha, hI.loc, hI.mapT, hI.rdx, hrsi, hpc⟩

end Track3.Refine
