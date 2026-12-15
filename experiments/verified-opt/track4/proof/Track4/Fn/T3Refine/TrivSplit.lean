import Track4.Fn.T3Refine.TrivDefs

/-!
# The trivial pass: the split's bookkeeping `.Lt_parted` .. `.Lt_next` (model `trivSplit`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The split's first update (`trivSplit`'s first `let`). -/
def tvBumpS (P : TP) (s : St) (c2 : Nat) : St :=
  { s with ptn := upd s.ptn c2 (P.level : Int), longcode := mash s.longcode c2,
           numcells := s.numcells + 1 }

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- `.Lt_parted`: `prev = cell1`; `c2 < cell1` or `c1 > cell2` to `.Lt_next`. -/
theorem tq_cond (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n) (c1 c2 : Int)
    (hb1 : -1 ≤ c1 ∧ c1 ≤ P.n) (hb2 : -1 ≤ c2 ∧ c2 ≤ P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofInt 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2)
    (hNo : THide (¬ (c2 ≥ cell1 ∧ c1 ≤ cell2) → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' → d'.regs.r11.toBitVec = BitVec.ofNat 64 cell1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 227⟩))
    (hYes : THide ((c2 ≥ cell1 ∧ c1 ≤ cell2) → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' → d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 168⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 162⟩ := by
  have e1 : (BitVec.ofNat 64 cell1).toInt = cell1 := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 cell2).toInt = cell2 := toInt_ofNat64 (by omega)
  have e3 : (BitVec.ofInt 64 c1).toInt = c1 := tv_toInt_ofInt64 (by omega) (by omega)
  have e4 : (BitVec.ofInt 64 c2).toInt = c2 := tv_toInt_ofInt64 (by omega) (by omega)
  have f1 : ¬ c2 < cell1 → ¬ (cell2 : Int) < c1 → (c2 ≥ cell1 ∧ c1 ≤ cell2) :=
    fun h h' => ⟨by omega, by omega⟩
  have f2 : c2 < cell1 → ¬ (c2 ≥ cell1 ∧ c1 ≤ cell2) := fun h h' => by omega
  have f3 : (cell2 : Int) < c1 → ¬ (c2 ≥ cell1 ∧ c1 ≤ cell2) := fun h h' => by omega
  sym =>
  kstep 2
  tactic =>
  rename_i a st
  have hcnd : (st.sf != st.of) = decide (c2 < (cell1 : Int)) := by
    simp only [st, a]
    rw [cond_l64]
    tsimp
    rw [hrdx, hc.r8, e1, e4]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hl : c2 < (cell1 : Int)
  · simp only [hl, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hNo.out (f2 hl) _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    tsimp; exact hc.r8
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i a st
    have hcnd : (!st.zf && (st.sf == st.of)) = decide ((cell2 : Int) < c1) := by
      simp only [st, a]
      rw [cond_g64]
      tsimp
      rw [hrsi, hc.r9, e2, e3]
    clear_value a st
    sym => kstep 1; tactic =>
    simp only [hcnd]
    by_cases hg : (cell2 : Int) < c1
    · simp only [hg, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hNo.out (f3 hg) _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
      tsimp; exact hc.r8
    · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact hYes.out (f1 hl hg) _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        rfl rfl

set_option maxHeartbeats 1000000 in
/-- `ptn[c2] = level; longcode = MASH(longcode, c2); ++*numcells`. -/
theorem tq_bump (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (hlev : P.level < 2147483648) (c2 : Nat) (hc2 : c2 < P.n)
    (hlc : s.longcode < 2147483648) (hnc : 0 ≤ s.numcells ∧ s.numcells + 1 < 2147483648)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hK : THide (∀ d' : MachineData,
      TvC t P v (tvBumpS P s c2) (setF fr .lc (mash s.longcode c2 : Int)) cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 176⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 168⟩ := by
  obtain ⟨Fp, hm⟩ := ptn_load hc.b.at_.mem hc2
  have hs1 := ptn_store hc.b.at_.mem hc2 (P.level : Int)
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofNat 64 c2).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp c2 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hc.b.mapT.r13, hrdx, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hc.b.mapT.r13, hrdx, ea, hc.b.mapT.r15, setWidth32_ofNat, toInt_ofNat32 hlev]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hs1 .lc) ?_
    tsimp; exact slot_eq hc.b.at_.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 3
  tactic =>
  rename_i x1 _
  have hx : BitVec.setWidth 64 x1 = BitVec.ofNat 64 (mash s.longcode c2) := by
    simp only [x1]
    tsimp
    rw [hrdx, ofInt_ofBytes_toBytes 64 8 rfl, hc.b.loc.lc, BitVec.ofInt_natCast]
    exact tv_mash_bv _ _
  clear_value x1
  simp only [hx]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hs1 .lc) ?_
    tsimp; exact slot_eq hc.b.at_.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [toInt_ofNat64 (by have := tv_mash_lt s.longcode c2; omega)]
  have hs2 := fr_store' hs1 hc.b.at_.rsp .lc (k := 8) rfl (mash s.longcode c2 : Int)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hs2 .pnc) ?_
    tsimp; exact slot_eq0 hc.b.at_.rsp
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpnc : setF fr .lc (mash s.longcode c2 : Int) .pnc = P.pnc.toInt := by
    simp [setF]; exact hc.b.at_.fix.pnc
  simp only [hpnc, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (nc_load hs2) ?_
    tsimp
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq (nc_load hs2) ?_
    tsimp
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [tv_inc_val hnc.1 hnc.2]
  have hs3 := nc_store hs2 (s.numcells + 1)
  refine hK.out _ ⟨hc.b.mem hs3 (hc.b.at_.fix.set .lc rfl _) ⟨by simp [setF, tvBumpS],
      by simp [setF, tvBumpS]; exact hc.b.loc.hint, by simp [setF, tvBumpS]; exact hc.b.loc.maxpos⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hc.r8, hc.r9, hc.r10⟩ rfl rfl

set_option maxHeartbeats 1000000 in
/-- `&active[cell1 >> 6]` (`rbx`) and `bit(cell1)` (`rax`), from `r8`. -/
theorem tq_act1 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (x : Nat) (hx : x < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hsrc : d.regs.r8.toBitVec = BitVec.ofNat 64 x)
    (hK : THide (∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      d'.regs.rbx.toBitVec = cellAddr 8 P.pact (x / 64) → d'.regs.rax.toBitVec = bit x →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 183⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 176⟩ := by
  obtain ⟨Fa, hm⟩ := act_arg_load hc.b.at_.mem
  have eax : BitVec.ofNat 64 x >>> 6 = BitVec.ofNat 64 (x / 64) := tv_shr6 (by omega)
  have ea : P.pact + BitVec.ofInt 64 ((BitVec.ofNat 64 (x / 64)).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 P.pact (x / 64) := by
    rw [idx_addrK 8 _ (by omega), cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hc.b.at_.rsp, tv_act_addr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = x % 64 := by
    simp only [cnt]
    rw [tv_cnt_eq, hsrc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
  clear_value cnt; subst hcnt
  by_cases h0 : x % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_ ?_
    · tsimp; rw [tv_ptr_val, hsrc, show (BitVec.ofNat 64 x).ushiftRight 6 = BitVec.ofNat 64 (x / 64) from eax, ea]
    · tsimp; rw [← tv_bit_eq, h0]; rfl
  · have hc0 : (x % 64 == 0) = false := by simpa using h0
    simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.mod_lt _ (show 64 > 0 by omega)]
    sym => kstep 0; tactic =>
    split <;> (sym => kstep 0; tactic =>
      refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_ ?_
      · tsimp; rw [tv_ptr_val, hsrc, show (BitVec.ofNat 64 x).ushiftRight 6 = BitVec.ofNat 64 (x / 64) from eax, ea]
      · tsimp; rw [← tv_bit_eq]; rfl)

set_option maxHeartbeats 1000000 in
/-- `&active[cell1 >> 6]` (`rbx`) and `bit(cell1)` (`rax`), from `r8`. -/
theorem tq_act2 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (x : Nat) (hx : x < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hsrc : d.regs.r8.toBitVec = BitVec.ofNat 64 x)
    (hK : THide (∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      d'.regs.rbx.toBitVec = cellAddr 8 P.pact (x / 64) → d'.regs.rax.toBitVec = bit x →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 198⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 191⟩ := by
  obtain ⟨Fa, hm⟩ := act_arg_load hc.b.at_.mem
  have eax : BitVec.ofNat 64 x >>> 6 = BitVec.ofNat 64 (x / 64) := tv_shr6 (by omega)
  have ea : P.pact + BitVec.ofInt 64 ((BitVec.ofNat 64 (x / 64)).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 P.pact (x / 64) := by
    rw [idx_addrK 8 _ (by omega), cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hc.b.at_.rsp, tv_act_addr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = x % 64 := by
    simp only [cnt]
    rw [tv_cnt_eq, hsrc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
  clear_value cnt; subst hcnt
  by_cases h0 : x % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_ ?_
    · tsimp; rw [tv_ptr_val, hsrc, show (BitVec.ofNat 64 x).ushiftRight 6 = BitVec.ofNat 64 (x / 64) from eax, ea]
    · tsimp; rw [← tv_bit_eq, h0]; rfl
  · have hc0 : (x % 64 == 0) = false := by simpa using h0
    simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.mod_lt _ (show 64 > 0 by omega)]
    sym => kstep 0; tactic =>
    split <;> (sym => kstep 0; tactic =>
      refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_ ?_
      · tsimp; rw [tv_ptr_val, hsrc, show (BitVec.ofNat 64 x).ushiftRight 6 = BitVec.ofNat 64 (x / 64) from eax, ea]
      · tsimp; rw [← tv_bit_eq]; rfl)

set_option maxHeartbeats 1000000 in
/-- `&active[c1 >> 6]` (`rbx`) and `bit(c1)` (`rax`), from `rsi`. -/
theorem tq_act3 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (x : Nat) (hx : x < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hsrc : d.regs.rsi.toBitVec = BitVec.ofNat 64 x)
    (hK : THide (∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      d'.regs.rbx.toBitVec = cellAddr 8 P.pact (x / 64) → d'.regs.rax.toBitVec = bit x →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 211⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 203⟩ := by
  obtain ⟨Fa, hm⟩ := act_arg_load hc.b.at_.mem
  have eax : BitVec.ofNat 64 x >>> 6 = BitVec.ofNat 64 (x / 64) := tv_shr6 (by omega)
  have ea : P.pact + BitVec.ofInt 64 ((BitVec.ofNat 64 (x / 64)).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 P.pact (x / 64) := by
    rw [idx_addrK 8 _ (by omega), cellAddr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hc.b.at_.rsp, tv_act_addr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = x % 64 := by
    simp only [cnt]
    rw [tv_cnt_eq, hsrc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
  clear_value cnt; subst hcnt
  by_cases h0 : x % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_ ?_
    · tsimp; rw [tv_ptr_val, hsrc, show (BitVec.ofNat 64 x).ushiftRight 6 = BitVec.ofNat 64 (x / 64) from eax, ea]
    · tsimp; rw [← tv_bit_eq, h0]; rfl
  · have hc0 : (x % 64 == 0) = false := by simpa using h0
    simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.mod_lt _ (show 64 > 0 by omega)]
    sym => kstep 0; tactic =>
    split <;> (sym => kstep 0; tactic =>
      refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_ ?_
      · tsimp; rw [tv_ptr_val, hsrc, show (BitVec.ofNat 64 x).ushiftRight 6 = BitVec.ofNat 64 (x / 64) from eax, ea]
      · tsimp; rw [← tv_bit_eq]; rfl)

set_option maxHeartbeats 1000000 in
/-- `ISELEMENT(active, cell1)`: to `.Lt_addc1` if set. -/
theorem tq_test (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hc1 : cell1 < P.n) (hc : TvC t P v s fr cell1 cell2 next d)
    (hrbx : d.regs.rbx.toBitVec = cellAddr 8 P.pact (cell1 / 64))
    (hrax : d.regs.rax.toBitVec = bit cell1)
    (hYes : THide (isElt s.active cell1 = true → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' → d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 203⟩))
    (hNo : THide (isElt s.active cell1 = false → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' → d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 185⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 183⟩ := by
  have hw : cell1 / 64 < P.M := by have := hF.nM; omega
  obtain ⟨Fa, hm⟩ := active_load hc.b.at_.mem hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hrbx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  refine gen_status _ _ fun st hst => ?_
  have hzf : st.zf = !isElt s.active cell1 := by
    rw [← hst]
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrax, isElt, bne,
      Bool.not_not]
    rfl
  sym => kstep 1; tactic =>
  simp only [hzf]
  cases hact : isElt s.active cell1
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hNo.out hact _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
  · simp only [Bool.not_true, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hYes.out hact _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl

set_option maxHeartbeats 1000000 in
/-- `c2 - cell1 >= cell2 - c1`: to `.Lt_addc1`. -/
theorem tq_size (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n) (c1 c2 : Nat)
    (hb1 : c1 ≤ P.n) (hb2 : c2 ≤ P.n) (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hYes : THide ((c2 : Int) - cell1 ≥ (cell2 : Int) - c1 → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' → d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 203⟩))
    (hNo : THide (¬ (c2 : Int) - cell1 ≥ (cell2 : Int) - c1 → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' → d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 191⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 185⟩ := by
  have e1 : (BitVec.ofNat 64 c2 - BitVec.ofNat 64 cell1).toInt = (c2 : Int) - cell1 := by
    rw [BitVec.toInt_sub, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega), Int.bmod_def]
    split <;> omega
  have e2 : (BitVec.ofNat 64 cell2 - BitVec.ofNat 64 c1).toInt = (cell2 : Int) - c1 := by
    rw [BitVec.toInt_sub, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega), Int.bmod_def]
    split <;> omega
  sym =>
  kstep 5
  tactic =>
  rename_i a st
  have hcnd : (st.sf == st.of) = decide ((cell2 : Int) - c1 ≤ (c2 : Int) - cell1) := by
    simp only [st, a]
    rw [cond_ge64]
    tsimp
    rw [hc.r9, hrsi, hrdx, hc.r8, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : (cell2 : Int) - c1 ≤ (c2 : Int) - cell1
  · simp only [hge, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hYes.out hge _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hNo.out hge _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl

end Track3.Refine
