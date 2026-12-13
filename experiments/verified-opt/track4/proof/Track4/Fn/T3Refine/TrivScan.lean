import Track4.Fn.T3Refine.TrivPart
import Track4.Fn.T3Refine.TrivEAddr

/-!
# The trivial pass: a cell's head `.Lt_cell` (CT3: the `ptn` test and the loaded cell end),
`.Lt_scanned`/`.Lt_single`, `.Lt_split`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- `next = count[cell1]` (`r10`), on to the `ptn[cell1]` test (123). -/
theorem tc_load (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (cell1 : Nat) (hlt : cell1 < P.n)
    (hcnt : I32 (s.count cell1)) (hb : TvB t P v s fr d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hK : THide (∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r11 = d.regs.r11 →
      d'.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 123⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 122⟩ := by
  obtain ⟨Fc, hm⟩ := count_load hb.at_.mem hlt
  have ea : P.pcnt + BitVec.ofInt 64 ((BitVec.ofNat 64 cell1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pcnt cell1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hb.mapT.r14, hr8, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine hK.out _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_
  tsimp; exact tv_sx_int hcnt.1 hcnt.2

set_option maxHeartbeats 1000000 in
/-- `.Lt_cell`: `cell1 ≥ n` leaves to `.Lmain`. -/
theorem tc_head (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (cell1 : Nat) (hc1 : cell1 < 2 ^ 31)
    (hb : TvB t P v s fr d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hX : THide (¬ cell1 < P.n → ∀ d' : MachineData, TvB t P v s fr d' →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 66⟩))
    (hK : THide (cell1 < P.n → ∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 122⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA kTCell⟩ := by
  have e1 : (BitVec.ofNat 64 cell1).toInt = cell1 := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 P.n).toInt = P.n := toInt_ofNat64 (by omega)
  have f1 : (P.n : Int) ≤ cell1 → ¬ cell1 < P.n := fun h => by omega
  have f2 : ¬ (P.n : Int) ≤ cell1 → cell1 < P.n := fun h => by omega
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : (st.sf == st.of) = decide ((P.n : Int) ≤ cell1) := by
    simp only [st, a]
    rw [cond_ge64]
    tsimp
    rw [hr8, hb.mapT.rbp, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : (P.n : Int) ≤ cell1
  · simp only [hge, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out (f1 hge) _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK.out (f2 hge) _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl

set_option maxHeartbeats 1000000 in
/-- `.Lt_cell`'s `ptn[cell1]` test (123): `ptn[cell1] ≤ level` to `.Lt_scanned` (127);
otherwise `cell2 = count[cell1+1]` (`r9`, sign-extended) and on to `.Lt_split` (134). -/
theorem tc_ptn (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (cell1 : Nat) (hc1 : cell1 < P.n) (hpj : I32 (s.ptn cell1))
    (hlast : s.ptn (P.n - 1) ≤ P.level) (hcnt : ∀ i < P.n, I32 (s.count i))
    (hb : TvB t P v s fr d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hX : THide (s.ptn cell1 ≤ P.level → ∀ d' : MachineData, TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 → d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 127⟩))
    (hK : THide ((P.level : Int) < s.ptn cell1 → cell1 + 1 < P.n → ∀ d' : MachineData,
      TvB t P v s fr d' →
      d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 → d'.regs.r11 = d.regs.r11 →
      d'.regs.r9.toBitVec = BitVec.ofInt 64 (s.count (cell1 + 1)) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 134⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 123⟩ := by
  obtain ⟨Fp, hm⟩ := ptn_load hb.at_.mem hc1
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofNat 64 cell1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp cell1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have e1 : (BitVec.ofInt 32 (s.ptn cell1)).toInt = s.ptn cell1 := toInt_ofInt32 hpj.1 hpj.2
  have e2 : (BitVec.ofNat 32 P.level).toInt = P.level := toInt_ofNat32 hlev
  have f1 : ¬ s.ptn cell1 ≤ P.level → (P.level : Int) < s.ptn cell1 := fun h => by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hb.mapT.r13, hr8, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  have hcnd : (st.sf != st.of || st.zf) = decide (s.ptn cell1 ≤ P.level) := by
    rw [← hst]
    simp only
    rw [cond_le32]
    simp only [ofNat32_toNat, hb.mapT.r15, setWidth32_ofNat, ofInt_ofBytes_toBytes 32 4 rfl, e1, e2]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : s.ptn cell1 ≤ P.level
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out hle _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hc1' : cell1 + 1 < P.n := by
      rcases Nat.lt_or_ge (cell1 + 1) P.n with h | h
      · exact h
      · exfalso; rw [show cell1 = P.n - 1 by omega] at hle; exact hle hlast
    obtain ⟨Fc, hmc⟩ := count_load hb.at_.mem hc1'
    have hcc := hcnt _ hc1'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hmc ?_
      tsimp
      rw [hb.mapT.r14, hr8, tv_addr4 _ _ (by omega)]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym => kstep 1; tactic =>
    refine hK.out (f1 hle) hc1' _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl ?_
    tsimp; exact tv_sx_int hcc.1 hcc.2

set_option maxHeartbeats 1000000 in
/-- `.Lt_scanned`/`.Lt_single` (127): a singleton is unlinked (`count[prev] = next` unless
`cell1 = 0`) and `cell1 = next`. -/
theorem ts_single (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (d : MachineData) {Q : MachineState → Prop} (hn : P.n < 1073741824)
    (cell1 prev : Nat) (next : Int) (hc1 : cell1 < P.n)
    (hprev : prev < P.n) (hnext : I32 next) (hb : TvB t P v s fr d)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 prev)
    (hSingle : THide (∀ d' : MachineData,
      TvB t P v (if cell1 = 0 then s else { s with count := upd s.count prev next }) fr d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next → d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 127⟩ := by
  have f2 : (BitVec.ofNat 64 cell1 = 0#64) ↔ cell1 = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  obtain ⟨Fc, hm⟩ := count_load hb.at_.mem hprev
  have hs := count_store hb.at_.mem hprev next
  have ea : P.pcnt + BitVec.ofInt 64 ((BitVec.ofNat 64 prev).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pcnt prev := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  sym =>
  kstep 1
  tactic =>
  rename_i a _
  refine gen_status _ _ fun st hst => ?_
  have hcnd : st.zf = decide (cell1 = 0) := by
    rw [← hst]
    simp only [a]
    tsimp
    rw [hr8, BitVec.and_self]
    exact (decide_eq_decide.2 f2)
  clear_value a
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases h0 : cell1 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine hSingle.out _ ?_ ?_ rfl
    · rw [if_pos h0]; exact hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · tsimp; exact hr10
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hm ?_
      tsimp
      rw [hb.mapT.r14, hr11, ea]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hb.mapT.r14, hr11, ea, hr10, tv_lo32_val' hnext]
    sym => kstep 2; tactic =>
    refine hSingle.out _ ?_ ?_ rfl
    · rw [if_neg h0]
      exact hb.mem hs hb.at_.fix ⟨hb.loc.lc, hb.loc.hint, hb.loc.maxpos⟩ rfl rfl rfl rfl rfl rfl
        rfl rfl rfl
    · tsimp; exact hr10

set_option maxHeartbeats 1000000 in
/-- `.Lt_split` (134): `c1 = cell1`, `c2 = cell2`, on to `.Lt_part` (137). -/
theorem ts_split (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (d : MachineData) {Q : MachineState → Prop} (cell1 cell2 : Nat) (next : Int)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hSplit : THide (∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 cell1 →
      d'.regs.rdx.toBitVec = BitVec.ofInt 64 (cell2 : Int) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 137⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 134⟩ := by
  sym => kstep 2; tactic =>
  refine hSplit.out _ ⟨hc.b.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hc.r8, hc.r9, hc.r10⟩
    ?_ ?_
  · tsimp; exact hc.r8
  · tsimp; rw [hc.r9, BitVec.ofInt_natCast]

end Track3.Refine
