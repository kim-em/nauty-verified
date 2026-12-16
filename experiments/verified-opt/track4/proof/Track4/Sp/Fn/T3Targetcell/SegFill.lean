import Track4.Sp.Fn.T3Targetcell.Segs
import Track4.Shared.Lib.Nauty

/-!
# `t3s_targetcell`: the scan's cell entry, fill loop and size store (agent ST2)

`segCell0_ok : SegCell0`, `segFill_ok : SegFill`, `segFillx_ok : SegFillx`, and helpers
(`ST2.*`) shared with `SegScan.lean` and `SegZ.lean`.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)

set_option maxRecDepth 100000
set_option linter.deprecated false

/-! ## Helpers -/

/-- A storeable naming of the memory after a store. -/
theorem ST2.gen_body {q : Program} [Kraken.WellFormedLayout q] {Q : MachineState → Prop}
    {P : TP} {s : St} {fr : Nat → Int} (d : MachineData) (pc : Int64)
    (hP : d.dmem =⋆ Body P s fr)
    (h : ∀ m : Mem 64, (m =⋆ Body P s fr) →
      Eventually (step1 q.toExecutable) Q ⟨{ d with dmem := m }, pc⟩) :
    Eventually (step1 q.toExecutable) Q ⟨d, pc⟩ := h _ hP

/-- `At` from `At`, with new memory. -/
theorem ST2.at_mk {t : MachineData} {P : TP} {s s' : St} {fr : Nat → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df)
    (hrom : d'.rom = d.rom) (hm : d'.dmem =⋆ Body P s' fr) : At t P s' fr d' :=
  ⟨hr ▸ h.rsp, hdf ▸ h.df, hrom ▸ h.rom, hm, h.fix⟩

/-- `MapS` with new `rax` and `r12`. -/
theorem ST2.mapS_mk {P : TP} {i nnt i' nnt' : Nat} {d d' : MachineData} (h : MapS P i nnt d)
    (h1 : d'.regs.rdi = d.regs.rdi) (h2 : d'.regs.rbp = d.regs.rbp)
    (h3 : d'.regs.r9 = d.regs.r9) (h4 : d'.regs.rsi = d.regs.rsi)
    (h5 : d'.regs.rcx = d.regs.rcx) (h6 : d'.regs.r10 = d.regs.r10)
    (h7 : d'.regs.r8 = d.regs.r8) (h8 : d'.regs.r13 = d.regs.r13)
    (h9 : d'.regs.r11 = d.regs.r11)
    (hax : d'.regs.rax.toBitVec = BitVec.ofNat 64 i')
    (h12 : d'.regs.r12.toBitVec = BitVec.ofNat 64 nnt') : MapS P i' nnt' d' :=
  ⟨h1 ▸ h.rdi, h2 ▸ h.rbp, h3 ▸ h.r9, h4 ▸ h.rsi, h5 ▸ h.rcx, h6 ▸ h.r10, h7 ▸ h.r8,
    h8 ▸ h.r13, h9 ▸ h.r11, hax, h12⟩

/-- `movslq` of a value in `[0, 2^31)` read from memory. -/
theorem ST2.sx_val {v : Int} (h0 : 0 ≤ v) (h1 : v < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v))) =
      BitVec.ofNat 64 v.toNat := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, show v = ((v.toNat : Nat) : Int) by omega,
    BitVec.ofInt_natCast, Int.toNat_natCast, Track3.Refine.signExtend_ofNat32 (by omega)]

/-- `base + j * 4`, cell `j` of an `int` array. -/
theorem ST2.addr4 (p : BitVec 64) (j : Nat) (hj : j < 2 ^ 40) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) = cellAddr 4 p j := by
  rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr]

/-- The 32-bit store of a small `Nat` held in a 64-bit register. -/
theorem ST2.st32 {j : Nat} (hj : j < 2147483648) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 j)).toInt = (j : Int) := by
  rw [Track3.Refine.setWidth32_ofNat, Track3.Refine.toInt_ofNat32 hj]

/-- `setWidth 32` of a zero-extended 32-bit value. -/
theorem ST2.sw_sw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A 32-bit `movl` load, stored back with `movl`. -/
theorem ST2.zx_val {v : Int} (h0 : -2147483648 ≤ v) (h1 : v < 2147483648) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v))))).toInt =
      v := by
  rw [ST2.sw_sw, ofInt_ofBytes_toBytes 32 4 rfl, Track3.Refine.toInt_ofInt32 (by omega) (by omega)]

/-- `base + (j + 1) * 4 - 4`, cell `j` of an `int` array. -/
theorem ST2.addr4m (p : BitVec 64) (j : Nat) (hj : j < 2 ^ 40) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 (j + 1)).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (-4 : Int64).toInt = cellAddr 4 p j := by
  rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr,
    show BitVec.ofNat 64 (4 * (j + 1)) = BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 by
      rw [← BitVec.ofNat_add]; congr 1,
    BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 4 + BitVec.ofInt 64 (-4 : Int64).toInt = 0#64 by decide, BitVec.add_zero]

/-- `base + 4 h + c * 4`, cell `h + c` of an `int` array. -/
theorem ST2.addr4h (p : BitVec 64) (h c : Nat) (hc : c < 2 ^ 40) :
    p + BitVec.ofNat 64 (4 * h) + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 p (h + c) := by
  rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.mul_add]

/-- A pointer read back from its 8-byte cell. -/
theorem ST2.ptr_val (p : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (p.toNat : Int))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The static `work3` (`0x4343d8`). -/
theorem ST2.w3p_load {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.w3)).At 0x4343d8#64) ⋆ F := by
  have := sn_get h
  simp only [SnPtrs, sep_assoc] at this
  rw [sep_comm_l (cell 8 0x4343d0#64 _), sep_comm_l (cell 8 0x4343c8#64 _),
    sep_comm_l (cell 8 0x4343c0#64 _)] at this
  exact ⟨_, this⟩

/-- The static `work4` (`0x4343c8`). -/
theorem ST2.w4p_load {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64} (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.w4)).At 0x4343c8#64) ⋆ F := by
  have := sn_get h
  simp only [SnPtrs, sep_assoc] at this
  rw [sep_comm_l (cell 8 0x4343c0#64 _)] at this
  exact ⟨_, this⟩

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 1000000 in
/-- **`.Lsc_cell`**: `SegCell0`. -/
theorem segCell0_ok : SegCell0 := by
  intro t P s fr d i nnt hP hA hM hi hnnt hgt
  have hn := hP.nlt
  have hl := hP.lab i hi
  have h1 : nnt < P.c1 := by have := hP.c1; omega
  have h4 : nnt < P.c4 := by have := hP.c4; omega
  have e1 := ST2.addr4 P.w1 nnt (by omega)
  have e4 := ST2.addr4 P.w4 nnt (by omega)
  have eb := ST2.addr4 P.pl i (by omega)
  have ei : (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toInt = (i : Int) := ST2.st32 (by omega)
  have ez := ST2.zx_val (v := P.lab i) (by omega) (by omega)
  obtain ⟨Fw, hFw⟩ := w1_load hA.mem h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hM.r10, hM.r12, e1]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r10, hM.r12, e1, hM.rax, ei]
  refine ST2.gen_body _ _ (w1_store hA.mem h1 (i : Int)) fun m1 hm1 => ?_
  obtain ⟨Fl, hFl⟩ := lab_load hm1 hi
  obtain ⟨F4, hF4⟩ := w4_load hm1 h4
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hM.rbp, hM.rax, eb]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    tsimp
    rw [hM.r13, hM.r12, e4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r13, hM.r12, e4, ez]
  refine ST2.gen_body _ _ (w4_store hm1 h4 (P.lab i)) fun m2 hm2 => ?_
  exact .done _ ⟨rfl, ST2.at_mk hA rfl rfl rfl hm2,
    ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.rax hM.r12, hM.rax⟩

set_option maxHeartbeats 1000000 in
/-- One round of `.Lsc_fill` at `j < n`. -/
private theorem ST2.fill_step (t : MachineData) (P : TP) (s : St) (fr : Nat → Int)
    (d : MachineData) {Q : MachineState → Prop} (hP : Fx P) (hA : At t P s fr d) (i j nnt : Nat)
    (hj : j < P.n) (hnnt : 2 * nnt ≤ P.n) (hM : MapS P j nnt d)
    (hbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 i)
    (hX : THide (P.ptn j ≤ P.level → ∀ d' : MachineData,
      At t P { s with w2 := upd s.w2 (P.lab j).toNat (nnt : Int) } fr d' →
      MapS P (j + 1) nnt d' → d'.regs.rbx.toBitVec = BitVec.ofNat 64 i →
      Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA kFillx⟩))
    (hK : THide ((P.level : Int) < P.ptn j → ∀ d' : MachineData,
      At t P { s with w2 := upd s.w2 (P.lab j).toNat (nnt : Int) } fr d' →
      MapS P (j + 1) nnt d' → d'.regs.rbx.toBitVec = BitVec.ofNat 64 i →
      Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA kFill⟩)) :
    Eventually (step1 t3sProg.toExecutable) Q ⟨d, tA kFill⟩ := by
  have hn := hP.nlt
  have hl := hP.lab j hj
  have hlc : (P.lab j).toNat < P.c2 := by have := hP.c2; omega
  have ex := ST2.sx_val hl.1 (by omega)
  have ew := ST2.addr4 P.w2 (P.lab j).toNat (by omega)
  have eb := ST2.addr4 P.pl j (by omega)
  have e3 : (BitVec.ofInt 32 (P.ptn j)).toInt = P.ptn j := by
    have := hP.ptn _ hj
    exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  have en : (BitVec.setWidth 32 (BitVec.ofNat 64 nnt)).toInt = (nnt : Int) := ST2.st32 (by omega)
  have g3 : ¬ (P.level : Int) < P.ptn j → P.ptn j ≤ (P.level : Int) := fun h => by omega
  obtain ⟨Fl, hFl⟩ := lab_load hA.mem hj
  obtain ⟨Fw, hFw⟩ := w2_load hA.mem hlc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hM.rbp, hM.rax, eb]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hM.r8, ex, ew]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r8, ex, ew, hM.r12, en]
  refine ST2.gen_body _ _ (w2_store hA.mem hlc (nnt : Int)) fun m1 hm1 => ?_
  obtain ⟨F, hF⟩ := ptn_load hm1 hj
  sym => kstep 1; tactic =>
  rename_i a sa
  have hrax : a = BitVec.ofNat 64 (j + 1) := by
    simp only [a]; tsimp; rw [hM.rax]; exact Track3.Refine.ofNat64_add_one j
  clear_value a sa
  subst hrax
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hM.r9, ST2.addr4m P.pp j (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  have hcnd : (!st2.zf && st2.sf == st2.of) = decide ((P.level : Int) < P.ptn j) := by
    rw [← hst2]
    simp only
    rw [Track3.Refine.cond_g32]
    simp only [Track3.Refine.ofNat32_toNat, hM.rsi, ofInt_ofBytes_toBytes 32 4 rfl, e3,
      Track3.Refine.toInt_ofNat32 hP.levlt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : (P.level : Int) < P.ptn j
  · simp only [decide_eq_true hg, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK.out hg _ (ST2.at_mk hA rfl rfl rfl hm1)
      (ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.r12) hbx
  · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out (g3 hg) _ (ST2.at_mk hA rfl rfl rfl hm1)
      (ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.r12) hbx

/-- `.Lsc_fill` by induction on `fill`'s fuel. -/
private theorem ST2.fill_loop (t : MachineData) (P : TP) (fr : Nat → Int) (hP : Fx P)
    (i nnt : Nat) (hnnt : 2 * nnt ≤ P.n) (j' : Nat) (w2' : Nat → Int) :
    ∀ (k j : Nat) (s : St) (d : MachineData), At t P s fr d → MapS P j nnt d →
      d.regs.rbx.toBitVec = BitVec.ofNat 64 i → j < P.n →
      fill P.par nnt k j s.w2 = some (j', w2') →
      Eventually (step1 t3sProg.toExecutable)
        (fun st => st.pc = tA kFillx ∧ At t P { s with w2 := w2' } fr st.data ∧
          MapS P j' nnt st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 i)
        ⟨d, tA kFill⟩ := by
  have hlast := hP.ptnLast
  intro k
  induction k with
  | zero => intro j s d _ _ _ _ hf; rw [fill] at hf; cases hf
  | succ k ih =>
    intro j s d hA hM hbx hj hf
    rw [fill] at hf
    refine ST2.fill_step t P s fr d hP hA i j nnt hj hnnt hM hbx
      (THide.mk fun hle d' hA' hM' hbx' => ?_) (THide.mk fun hlt d' hA' hM' hbx' => ?_)
    · rw [if_neg (show ¬ P.par.ptn j > P.par.level from fun h => by
        simp only [TP.par_ptn, TP.par_level] at h; omega)] at hf
      cases hf
      exact .done _ ⟨rfl, hA', hM', hbx'⟩
    · rw [if_pos (show P.par.ptn j > P.par.level from hlt)] at hf
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with h | h
        · exact h
        · exfalso; rw [show j = P.n - 1 by omega] at hlt; omega
      exact ih (j + 1) { s with w2 := upd s.w2 (P.lab j).toNat (nnt : Int) } d' hA' hM' hbx' hj1 hf

/-- **The fill loop**: `SegFill`. -/
theorem segFill_ok : SegFill := by
  intro t P s fr d k i j j' nnt w2' hP hA hM hbx hij hj hnnt hf
  exact ST2.fill_loop t P fr hP i nnt (by omega) j' w2' k j s d hA hM hbx hj hf

set_option maxHeartbeats 1000000 in
/-- **After the fill**: `SegFillx`. -/
theorem segFillx_ok : SegFillx := by
  intro t P s fr d i j nnt hP hA hM hbx hij hj hnnt
  have hn := hP.nlt
  have h1 : P.n / 2 + nnt < P.c1 := by have := hP.c1; omega
  have e1 := ST2.addr4h P.w1 (P.n / 2) nnt (by omega)
  have ev : (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (j - i)))).toInt =
      ((j - i : Nat) : Int) := by
    rw [ST2.sw_sw, Track3.Refine.toInt_ofNat32 (by omega)]
  have e2 : (BitVec.ofNat 64 P.n).toInt = (P.n : Int) := Track3.Refine.toInt_ofNat64 (by omega)
  have e3 : (BitVec.ofNat 64 j).toInt = (j : Int) := Track3.Refine.toInt_ofNat64 (by omega)
  have g1 : (j : Int) < P.n → j < P.n := fun h => by omega
  have g2 : ¬ (j : Int) < P.n → P.n ≤ j := fun h => by omega
  sym => kstep 2; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 (j - i) := by
    simp only [v]; tsimp
    rw [hM.rax, hbx, ST2.sw_sw, Track3.Refine.setWidth32_ofNat, Track3.Refine.setWidth32_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  clear_value v sv
  subst hv
  obtain ⟨Fw, hFw⟩ := w1_load hA.mem h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hM.r11, hM.r12, e1]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r11, hM.r12, e1, ev]
  refine ST2.gen_body _ _ (w1_store hA.mem h1 ((j - i : Nat) : Int)) fun m1 hm1 => ?_
  sym => kstep 2; tactic =>
  rename_i a sa b st
  have hr12 : a = BitVec.ofNat 64 (nnt + 1) := by
    simp only [a]; tsimp; rw [hM.r12]; exact Track3.Refine.ofNat64_add_one nnt
  have hcnd : (st.sf != st.of) = decide ((j : Int) < P.n) := by
    simp only [st, b]
    rw [Track3.Refine.cond_l64]
    tsimp
    rw [hM.rcx, hM.rax, e2, e3]
  clear_value a sa b st
  subst hr12
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : (j : Int) < P.n
  · simp only [decide_eq_true hlt, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨ST2.at_mk hA rfl rfl rfl hm1,
      ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.rax rfl, Or.inl ⟨g1 hlt, rfl⟩⟩
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨ST2.at_mk hA rfl rfl rfl hm1,
      ST2.mapS_mk hM rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.rax rfl, Or.inr ⟨g2 hlt, rfl⟩⟩

end

end Track3.SpTargetcell
