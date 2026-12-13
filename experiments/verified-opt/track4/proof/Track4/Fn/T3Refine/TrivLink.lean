import Track4.Fn.T3Refine.TrivDefs
import Track4.Fn.T3Refine.TrivEAddr

/-!
# The trivial pass: `ADDELEMENT` and `hint`, `.Lt_link` (CT3: the two cell-end stores), `.Lt_next`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- `ADDELEMENT(active, a)` and `if (x == y) hint = a` (`trivSplit`'s second `let`). -/
def tvAddS (s : St) (a : Nat) (x y : Int) : St :=
  { s with active := addElt s.active a, hint := if x = y then (a : Int) else s.hint }

/-- A cell-end store of `.Lt_link`: `if (b != a) count[a+1] = b`. -/
def tvE1 (count : Nat → Int) (a b : Nat) : Nat → Int :=
  if (b : Int) ≠ (a : Int) then upd count (a + 1) (b : Int) else count

/-- The second cell-end store of `.Lt_link`: `if (c1 != cell2) count[c1+1] = cell2`. -/
def tvE2 (count : Nat → Int) (c1 cell2 : Nat) : Nat → Int :=
  if (c1 : Int) ≠ (cell2 : Int) then upd count (c1 + 1) (cell2 : Int) else count

/-- The list update of `.Lt_link` (CT3): the two cell-end stores, then `count[c1] = next`,
`count[cell1] = c1`. -/
def tvLinkSE (s : St) (cell1 cell2 c1 c2 : Nat) (next : Int) : St :=
  { s with count := upd (upd (tvE2 (tvE1 s.count cell1 c2) c1 cell2) c1 next) cell1 (c1 : Int) }

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- `ADDELEMENT(active, cell1)`; `if (c2 == cell1) hint = cell1`. -/
theorem tq_or1 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hc1 : cell1 < P.n) (c2 : Nat) (hc2 : c2 < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hrbx : d.regs.rbx.toBitVec = cellAddr 8 P.pact (cell1 / 64))
    (hrax : d.regs.rax.toBitVec = bit cell1)
    (hK : THide (∀ (fr' : SF → Int) (d' : MachineData),
      TvC t P v (tvAddS s cell1 (c2 : Int) (cell1 : Int)) fr' cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 221⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 204⟩ := by
  have hn := hF.nlt
  have hw : cell1 / 64 < P.M := by have := hF.nM; omega
  obtain ⟨Fa, hm⟩ := active_load hc.b.at_.mem hw
  have hs := active_store hc.b.at_.mem hw (s.active (cell1 / 64) ||| bit cell1)
  have e1 : (BitVec.ofNat 64 cell1).toInt = cell1 := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 c2).toInt = c2 := toInt_ofNat64 (by omega)
  have f1 : (BitVec.ofNat 64 c2 = BitVec.ofNat 64 cell1) ↔ (c2 : Int) = (cell1 : Int) := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [show c2 = cell1 by omega]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hrbx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hrbx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hrbx, hrax]
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : st.zf = decide ((c2 : Int) = (cell1 : Int)) := by
    simp only [st, a]
    rw [cond_z64]
    tsimp
    rw [hrdx, hc.r8]
    exact decide_eq_decide.2 f1
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases heq : (c2 : Int) = (cell1 : Int)
  · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hs .hint) ?_
      tsimp; exact slot_eq hc.b.at_.rsp .hint rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hc.r8, e1]
    have hs2 := fr_store' hs hc.b.at_.rsp .hint (k := 16) rfl (cell1 : Int)
    sym => kstep 1; tactic =>
    refine hK.out _ _ ⟨hc.b.mem hs2 (hc.b.at_.fix.set .hint rfl _)
      ⟨by simp [setF, tvAddS]; exact hc.b.loc.lc, by simp [setF, tvAddS, heq],
       by simp [setF, tvAddS]; exact hc.b.loc.maxpos⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hc.r8, hc.r9, hc.r10⟩ rfl rfl
  · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ _ ⟨hc.b.mem hs hc.b.at_.fix
      ⟨hc.b.loc.lc, by simp [tvAddS, heq]; exact hc.b.loc.hint, hc.b.loc.maxpos⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hc.r8, hc.r9, hc.r10⟩ rfl rfl

set_option maxHeartbeats 1000000 in
/-- `ADDELEMENT(active, c1)`; `if (c1 == cell2) hint = c1`. -/
theorem tq_or2 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hc2 : cell2 < P.n) (c1 : Nat) (hc1 : c1 < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrbx : d.regs.rbx.toBitVec = cellAddr 8 P.pact (c1 / 64))
    (hrax : d.regs.rax.toBitVec = bit c1)
    (hK : THide (∀ (fr' : SF → Int) (d' : MachineData),
      TvC t P v (tvAddS s c1 (c1 : Int) (cell2 : Int)) fr' cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 221⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 217⟩ := by
  have hn := hF.nlt
  have hw : c1 / 64 < P.M := by have := hF.nM; omega
  obtain ⟨Fa, hm⟩ := active_load hc.b.at_.mem hw
  have hs := active_store hc.b.at_.mem hw (s.active (c1 / 64) ||| bit c1)
  have e1 : (BitVec.ofNat 64 c1).toInt = c1 := toInt_ofNat64 (by omega)
  have f1 : (BitVec.ofNat 64 c1 = BitVec.ofNat 64 cell2) ↔ (c1 : Int) = (cell2 : Int) := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [show c1 = cell2 by omega]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hrbx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp; rw [hrbx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hrbx, hrax]
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : st.zf = decide ((c1 : Int) = (cell2 : Int)) := by
    simp only [st, a]
    rw [cond_z64]
    tsimp
    rw [hrsi, hc.r9]
    exact decide_eq_decide.2 f1
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases heq : (c1 : Int) = (cell2 : Int)
  · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hs .hint) ?_
      tsimp; exact slot_eq hc.b.at_.rsp .hint rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hrsi, e1]
    have hs2 := fr_store' hs hc.b.at_.rsp .hint (k := 16) rfl (c1 : Int)
    sym => kstep 0; tactic =>
    refine hK.out _ _ ⟨hc.b.mem hs2 (hc.b.at_.fix.set .hint rfl _)
      ⟨by simp [setF, tvAddS]; exact hc.b.loc.lc, by simp [setF, tvAddS, heq],
       by simp [setF, tvAddS]; exact hc.b.loc.maxpos⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hc.r8, hc.r9, hc.r10⟩ rfl rfl
  · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ _ ⟨hc.b.mem hs hc.b.at_.fix
      ⟨hc.b.loc.lc, by simp [tvAddS, heq]; exact hc.b.loc.hint, hc.b.loc.maxpos⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hc.r8, hc.r9, hc.r10⟩ rfl rfl

set_option maxHeartbeats 1000000 in
/-- `.Lt_e2` (219): `count[c1] = next; count[cell1] = c1; prev = c1`. -/
theorem tq_link (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (hc1 : cell1 < P.n) (c1 : Nat) (hc1' : c1 < P.n) (hnext : I32 next)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hK : THide (∀ d' : MachineData,
      TvC t P v { s with count := upd (upd s.count c1 next) cell1 (c1 : Int) } fr cell1 cell2 next d' →
      d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 233⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 229⟩ := by
  obtain ⟨F1, hm1⟩ := count_load hc.b.at_.mem hc1'
  have hs1 := count_store hc.b.at_.mem hc1' next
  obtain ⟨F2, hm2⟩ := count_load hs1 hc1
  have hs2 := count_store hs1 hc1 (c1 : Int)
  have ea1 : P.pcnt + BitVec.ofInt 64 ((BitVec.ofNat 64 c1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pcnt c1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have ea2 : P.pcnt + BitVec.ofInt 64 ((BitVec.ofNat 64 cell1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pcnt cell1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have hc32 : I32 (c1 : Int) := ⟨by omega, by omega⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm1 ?_
    tsimp; rw [hc.b.mapT.r14, hrsi, ea1]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hc.b.mapT.r14, hrsi, ea1, hc.r10, tv_lo32_val' hnext]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm2 ?_
    tsimp; rw [hc.b.mapT.r14, hc.r8, ea2]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hc.b.mapT.r14, hc.r8, ea2, hrsi, ← BitVec.ofInt_natCast, tv_lo32_val' hc32]
  sym => kstep 1; tactic =>
  refine hK.out _ ⟨hc.b.mem hs2 hc.b.at_.fix ⟨hc.b.loc.lc, hc.b.loc.hint, hc.b.loc.maxpos⟩
    rfl rfl rfl rfl rfl rfl rfl rfl rfl, hc.r8, hc.r9, hc.r10⟩ ?_
  tsimp; exact hrsi

set_option maxHeartbeats 1000000 in
/-- `.Lt_link` (211): `if (c2 != cell1) count[cell1+1] = c2`. -/
theorem tq_e1 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (c2 : Nat) (hle : cell1 ≤ c2) (hc2 : c2 < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hK : THide (∀ d' : MachineData,
      TvC t P v { s with count := tvE1 s.count cell1 c2 } fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 225⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 221⟩ := by
  have f1 : (BitVec.ofNat 64 c2 = BitVec.ofNat 64 cell1) ↔ (c2 : Int) = (cell1 : Int) := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [show c2 = cell1 by omega]
  have hc32 : I32 (c2 : Int) := ⟨by omega, by omega⟩
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : st.zf = decide ((c2 : Int) = (cell1 : Int)) := by
    simp only [st, a]
    rw [cond_z64]
    tsimp
    rw [hrdx, hc.r8]
    exact decide_eq_decide.2 f1
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases heq : (c2 : Int) = (cell1 : Int)
  · simp only [heq, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ ?_ rfl
    rw [tvE1, if_neg (fun h => h heq)]
    exact hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hi : cell1 + 1 < P.n := by omega
    obtain ⟨F1, hm1⟩ := count_load hc.b.at_.mem hi
    have hs1 := count_store hc.b.at_.mem hi (c2 : Int)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hm1 ?_
      tsimp; rw [hc.b.mapT.r14, hc.r8, tv_addr4 _ _ (by omega)]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hc.b.mapT.r14, hc.r8, tv_addr4 _ _ (by omega), hrdx, ← BitVec.ofInt_natCast,
      tv_lo32_val' hc32]
    sym => kstep 0; tactic =>
    refine hK.out _ ?_ rfl
    rw [tvE1, if_pos heq]
    exact ⟨hc.b.mem hs1 hc.b.at_.fix ⟨hc.b.loc.lc, hc.b.loc.hint, hc.b.loc.maxpos⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hc.r8, hc.r9, hc.r10⟩

set_option maxHeartbeats 1000000 in
/-- `.Lt_e1` (215): `if (c1 != cell2) count[c1+1] = cell2`. -/
theorem tq_e2 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (c1 : Nat) (hle : c1 ≤ cell2) (hc2 : cell2 < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hK : THide (∀ d' : MachineData,
      TvC t P v { s with count := tvE2 s.count c1 cell2 } fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 229⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 225⟩ := by
  have f1 : (BitVec.ofNat 64 c1 = BitVec.ofNat 64 cell2) ↔ (c1 : Int) = (cell2 : Int) := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [show c1 = cell2 by omega]
  have hc32 : I32 (cell2 : Int) := ⟨by omega, by omega⟩
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : st.zf = decide ((c1 : Int) = (cell2 : Int)) := by
    simp only [st, a]
    rw [cond_z64]
    tsimp
    rw [hrsi, hc.r9]
    exact decide_eq_decide.2 f1
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases heq : (c1 : Int) = (cell2 : Int)
  · simp only [heq, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ ?_ rfl
    rw [tvE2, if_neg (fun h => h heq)]
    exact hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hi : c1 + 1 < P.n := by omega
    obtain ⟨F1, hm1⟩ := count_load hc.b.at_.mem hi
    have hs1 := count_store hc.b.at_.mem hi (cell2 : Int)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hm1 ?_
      tsimp; rw [hc.b.mapT.r14, hrsi, tv_addr4 _ _ (by omega)]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hc.b.mapT.r14, hrsi, tv_addr4 _ _ (by omega), hc.r9, ← BitVec.ofInt_natCast,
      tv_lo32_val' hc32]
    sym => kstep 0; tactic =>
    refine hK.out _ ?_ rfl
    rw [tvE2, if_pos heq]
    exact ⟨hc.b.mem hs1 hc.b.at_.fix ⟨hc.b.loc.lc, hc.b.loc.hint, hc.b.loc.maxpos⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hc.r8, hc.r9, hc.r10⟩


/-- **`.Lt_link` to `.Lt_next`** (CT3): the two cell-end stores, then the old link. -/
theorem tq_linkE (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n) (c1 c2 : Nat)
    (hc1' : c1 < P.n) (hc2' : c2 < P.n) (hle1 : cell1 ≤ c2) (hle2 : c1 ≤ cell2) (hnext : I32 next)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hK : THide (∀ d' : MachineData,
      TvC t P v (tvLinkSE s cell1 cell2 c1 c2 next) fr cell1 cell2 next d' →
      d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 233⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 221⟩ := by
  refine tq_e1 t P v s fr cell1 cell2 next d hn c2 hle1 hc2' hc hrdx
    (THide.mk fun d1 hc1x e1 => ?_)
  refine tq_e2 t P v _ fr cell1 cell2 next d1 hn c1 hle2 hc2 hc1x (by rw [e1]; exact hrsi)
    (THide.mk fun d2 hc2x e2 => ?_)
  exact tq_link t P v _ fr cell1 cell2 next d2 hn hc1 c1 hc1' hnext hc2x
    (by rw [e2, e1]; exact hrsi) (THide.mk fun d3 hc3 e3 => hK.out d3 hc3 e3)

set_option maxHeartbeats 1000000 in
/-- `.Lt_next`: `cell1 = next`, back to `.Lt_cell`. -/
theorem tq_next (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (d : MachineData) {Q : MachineState → Prop} (hb : TvB t P v s fr d)
    (hK : THide (∀ d' : MachineData, TvB t P v s fr d' → d'.regs.r8 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 233⟩ := by
  sym => kstep 2; tactic =>
  exact hK.out _ (hb.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl

end Track3.Refine
