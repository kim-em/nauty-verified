import Track4.Fn.T3Refine.NtWEnd

/-!
# `SegNtW` (`.Lnt` to `.Ln_cell`): the workset, its window, `MASH`, the counting mode (Map N)

Composition of `NtWBase` (`.Lnt_clear`), `NtWLoop` (`.Lnt_add`, `.Lnt_wlo`, `.Lnt_wn`) and
`NtWEnd` (MASH, mode setup, `.Lnt_go`). The window loops terminate inside `workset` because the
word of `lab[split1]` is nonzero after `wsFill` (`nw_ntWs_ne`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-! ## Pure facts -/

theorem nw_bit_ne (c : Nat) : bit c ≠ 0 := by
  have h : ∀ r < 64, (1#64 <<< 63) >>> r ≠ 0#64 := by decide
  exact h (c % 64) (Nat.mod_lt _ (by decide))

theorem nw_or_ne {x y : BitVec 64} (h : y ≠ 0) : x ||| y ≠ 0 := by
  intro h0; apply h
  ext i hi
  have := congrArg (·.getLsbD i) h0
  simp at this
  rw [← BitVec.getLsbD_eq_getElem]; simp [this.2]

theorem nw_addElt_self (ws : Nat → BitVec 64) (c : Nat) : addElt ws c (c / 64) ≠ 0 := by
  simp only [addElt, upd, if_pos]
  exact nw_or_ne (nw_bit_ne c)

theorem nw_addElt_ne (ws : Nat → BitVec 64) (c j : Nat) (h : ws j ≠ 0) : addElt ws c j ≠ 0 := by
  simp only [addElt, upd]
  split
  · rename_i hj; subst hj; exact nw_or_ne (nw_bit_ne c)
  · exact h

theorem nw_wsFill_ne (lab : Nat → Int) :
    ∀ (k i : Nat) (ws : Nat → BitVec 64) (j : Nat), ws j ≠ 0 → wsFill lab k i ws j ≠ 0
  | 0, _, _, _, h => h
  | k + 1, i, ws, j, h => nw_wsFill_ne lab k (i + 1) _ j (nw_addElt_ne ws _ j h)

theorem nw_ntWs_ne (P : TP) (s : St) {split1 split2 : Nat} (h : split1 ≤ split2) :
    ntWs P s split1 split2 ((s.lab split1).toNat / 64) ≠ 0 := by
  unfold ntWs
  rw [show split2 + 1 - split1 = (split2 - split1) + 1 by omega, wsFill]
  exact nw_wsFill_ne _ _ _ _ _ (nw_addElt_self _ _)

theorem nw_wsLo_le (ws : Nat → BitVec 64) (j0 : Nat) (hw : ws j0 ≠ 0) :
    ∀ k j, j ≤ j0 → j0 < j + k → wsLo ws k j ≤ j0
  | 0, j, h1, h2 => by omega
  | k + 1, j, h1, h2 => by
    rw [wsLo]
    split
    · rename_i hz
      have : j ≠ j0 := fun e => hw (e ▸ hz)
      exact nw_wsLo_le ws j0 hw k (j + 1) (by omega) (by omega)
    · exact h1

theorem nw_wsHi_gt (ws : Nat → BitVec 64) (j0 : Nat) (hw : ws j0 ≠ 0) :
    ∀ j, j0 < j → j0 < wsHi ws j j ∧ wsHi ws j j ≤ j
  | 0, h => by omega
  | j + 1, h => by
    rw [wsHi, Nat.add_sub_cancel]
    split
    · rename_i hz
      have : j ≠ j0 := fun e => hw (e ▸ hz)
      have := nw_wsHi_gt ws j0 hw j (by omega)
      omega
    · omega

/-! ## Straight-line glue -/

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- Index 219 (`.Lnt`): `rdi = workset`, `rax = m`. -/
theorem ntw_start (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 : Nat)
    (d : MachineData) (ha : At t P s fr d) (hl : Loc s fr) (hT : MapT P d)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split2) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 233 ∧ NtWI t P s fr split1 split2 st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 P.M)
      ⟨d, tA 230⟩ := by
  have h1 := fr_load ha.mem .ws
  have h2 := fr_load ha.mem .m
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .ws rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact slot_eq ha.rsp .m rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, ⟨⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, hl, hT.congr rfl rfl rfl rfl rfl,
    hrdx, hrsi, ?_⟩, ?_⟩
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr .ws))) = P.pS
    rw [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.ws, BitVec.ofInt_toInt]
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr .m))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.m, BitVec.ofInt_natCast]

set_option maxHeartbeats 1000000 in
/-- Index 228 (`.Lnt_cleared`): `i = split1`. -/
theorem ntw_cleared (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 : Nat)
    (d : MachineData) (h : NtWI t P s fr split1 split2 d) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 241 ∧ NtWI t P s fr split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 split1)
      ⟨d, tA 239⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h.rdx⟩

set_option maxHeartbeats 1000000 in
/-- Index 242 (`.Lnt_added`): `wlo = 0`. -/
theorem ntw_added (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 : Nat)
    (d : MachineData) (h : NtWI t P s fr split1 split2 d) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 255 ∧ NtWI t P s fr split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 0)
      ⟨d, tA 253⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  simp (config := {zetaDelta := true}) only [BitVec.xor_self]; rfl

set_option maxHeartbeats 1000000 in
/-- Index 249 (`.Lnt_wlo_done`): `wn = m`. -/
theorem ntw_wlo_done (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 : Nat)
    (d : MachineData) (h : NtWI t P s fr split1 split2 d) (r8 : BitVec 64)
    (hr8 : d.regs.r8.toBitVec = r8) :
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 262 ∧ NtWI t P s fr split1 split2 st.data ∧
        st.data.regs.r8.toBitVec = r8 ∧ st.data.regs.r9.toBitVec = BitVec.ofNat 64 P.M)
      ⟨d, tA 260⟩ := by
  have h2 := fr_load h.ha.mem .m
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact slot_eq h.ha.rsp .m rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr8, ?_⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr .m))) = _
  rw [ofInt_ofBytes_toBytes 64 8 rfl, h.ha.fix.m, BitVec.ofInt_natCast]

theorem nw_at {Q : MachineState → Prop} {st : MachineState} {pc : Int64} (hpc : st.pc = pc)
    (h : Eventually (step1 t3Prog.toExecutable) Q ⟨st.data, pc⟩) :
    Eventually (step1 t3Prog.toExecutable) Q st := by
  cases st; subst hpc; exact h

/-! ## The segment -/

/-- After the mode setup (`ntw_mode`, iteration 12): the pair setup's `jmp .Lrs_p`, the window
mode at `.Ln_cell`, or the one-word window's `jmp .Lrs_w` (`seg_ntWD` goes on in `t3_rsel`). -/
def NtWMid [WellFormedLayout t3Prog] (t : MachineData) (P : TP) (s : St) (split1 split2 : Nat)
    (st : MachineState) : Prop :=
  SpOk P (ntSp P s split1 split2) ∧ ∃ fr,
    (split2 = split1 + 1 ∧ st.pc = tA 297 + 3777 ∧
      PairJ t P (ntS P s split1 split2) fr (ntSp P s split1 split2).v1 (ntSp P s split1 split2).v2 st.data) ∨
    (split2 ≠ split1 + 1 ∧ (ntSp P s split1 split2).wn ≠ 1 ∧ st.pc = tA 312 ∧
      NtWB t P (ntS P s split1 split2) fr st.data ∧
      ModeRegs P (ntSp P s split1 split2) (ntS P s split1 split2).ws fr st.data ∧
      st.data.regs.r8.toBitVec = 0#64 ∧ st.data.regs.r11.toBitVec = 0#64) ∨
    (split2 ≠ split1 + 1 ∧ (ntSp P s split1 split2).wn = 1 ∧ st.pc = tA 309 + 3761 ∧
      WinJ t P (ntS P s split1 split2) fr (ntSp P s split1 split2).wlo st.data)

/-- **`.Lnt` to the mode setup's end** (`SegNtW`'s hypotheses; `NtWMid`). -/
theorem seg_ntW_pre (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (split1 split2 : Nat) (hx : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hT : MapT P d)
    (hg : Glob P s) (hsc : Scr P s) (h12 : split1 < split2) (h2n : split2 < P.n)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split2) :
    Eventually (step1 t3Prog.toExecutable) (NtWMid t P s split1 split2) ⟨d, tA kNt⟩ := by
  have hM := hx.Mlt
  have hn := hx.nlt
  have hnM := hx.nM
  have hl1 := hg.lab split1 (by omega)
  have hl2 := hg.lab split2 h2n
  have hl1' : 0 ≤ s.lab split1 ∧ s.lab split1 < 2 ^ 31 := ⟨hl1.1, by omega⟩
  have hl2' : 0 ≤ s.lab split2 ∧ s.lab split2 < 2 ^ 31 := ⟨hl2.1, by omega⟩
  have hv1 : (s.lab split1).toNat < P.n := by omega
  have hv2 : (s.lab split2).toNat < P.n := by omega
  have hj0 : (s.lab split1).toNat / 64 < P.M := by omega
  have hw := nw_ntWs_ne P s (Nat.le_of_lt h12)
  have hlo := nw_wsLo_le _ _ hw P.M 0 (Nat.zero_le _) (by omega)
  have hhi := nw_wsHi_gt _ _ hw P.M (by omega)
  refine eventually_trans _ _ _ _ (ntw_start t P s fr split1 split2 d ha hl hT hrdx hrsi) ?_
  rintro st1 ⟨hpc1, hN1, hrax1⟩
  refine nw_at hpc1 (eventually_trans _ _ _ _
    (ntw_clear t P fr split1 split2 hM P.M s _ (Nat.le_refl _) hN1 hrax1) ?_)
  rintro st2 ⟨hpc2, hN2⟩
  refine nw_at hpc2 (eventually_trans _ _ _ _ (ntw_cleared t P _ fr split1 split2 _ hN2) ?_)
  rintro st3 ⟨hpc3, hN3, hr83⟩
  refine nw_at hpc3 (eventually_trans _ _ _ _
    (ntw_add t P fr split1 split2 hn h2n hM hnM (split2 + 1 - split1) split1
      { s with ws := wsClear P.M s.ws } _ (by omega) hg.lab hN3 hr83) ?_)
  rintro st4 ⟨hpc4, hN4⟩
  change NtWI t P { s with ws := ntWs P s split1 split2 } fr split1 split2 st4.data at hN4
  refine nw_at hpc4 (eventually_trans _ _ _ _ (ntw_added t P _ fr split1 split2 _ hN4) ?_)
  rintro st5 ⟨hpc5, hN5, hr85⟩
  refine nw_at hpc5 (eventually_trans _ _ _ _
    (ntw_wlo t P _ fr split1 split2 _ hM hj0 hw P.M 0 _ (by omega) (Nat.zero_le _) hN5 hr85) ?_)
  rintro st6 ⟨hpc6, hN6, hr86⟩
  refine nw_at hpc6 (eventually_trans _ _ _ _ (ntw_wlo_done t P _ fr split1 split2 _ hN6 _ hr86) ?_)
  rintro st7 ⟨hpc7, hN7, hr87, hr97⟩
  refine nw_at hpc7 (eventually_trans _ _ _ _
    (ntw_wn t P _ fr split1 split2 _ hM hw _ P.M _ hj0 (Nat.le_refl _) hN7 hr97 hr87) ?_)
  rintro st8 ⟨hpc8, hN8, hr88, hr98⟩
  refine nw_at hpc8 (eventually_trans _ _ _ _
    (ntw_mash t P { s with ws := ntWs P s split1 split2 } fr split1 split2
      (wsLo (ntWs P s split1 split2) P.M 0) (wsHi (ntWs P s split1 split2) P.M P.M) hn h12 h2n (by omega) (by omega) hsc.lc
      hl1' hl2' _ hN8 hr88 hr98) ?_)
  rintro st9 ⟨hpc9, hN9, hr89, hr99, hr109, hr119⟩
  refine nw_at hpc9 (eventually_weaken _ _ _ _ ?_
    (ntw_mode t P (ntS P s split1 split2) _ split1 split2 (wsLo (ntWs P s split1 split2) P.M 0)
      (wsHi (ntWs P s split1 split2) P.M P.M - wsLo (ntWs P s split1 split2) P.M 0)
      (s.lab split1).toNat (s.lab split2).toNat h12 (by omega) (by omega) hM (by omega) (by omega)
      _ hN9 hr89 hr99 hr109 hr119))
  intro st h
  refine ⟨⟨hv1, hv2, ?_, fun _ => ?_⟩, ?_⟩
  rotate_left 2
  · rcases h with h | h | h
    · exact ⟨_, Or.inl h⟩
    · exact ⟨_, Or.inr (Or.inl h)⟩
    · exact ⟨_, Or.inr (Or.inr h)⟩
  · show wsLo _ P.M 0 + (wsHi _ P.M P.M - wsLo _ P.M 0) ≤ P.M
    omega
  · show 0 < wsHi _ P.M P.M - wsLo _ P.M 0
    omega

end Track3.Refine
