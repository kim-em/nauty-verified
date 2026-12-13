import Track4.Fn.T3Refine.NcSplitBase
import Track4.Fn.T3Refine.NcCountLib

/-!
# `.Ln_copied` (K8): the active fix of a split cell, 456 to `.Ln_tail` (476)

`if (!ISELEMENT(active, cell1)) { ADDELEMENT(active, cell1); DELELEMENT(active, maxpos); }`
(P1's `if isElt r.active cell1 then r.active else delElt (addElt r.active cell1) maxpos`).
Blocks: 456 (`r8 = S_CELL1`, `&active[cell1 >> 6]`, `bit cell1`), 465 (`test`/`jnz`),
467 (`orq`, `&active[maxpos >> 6]`, `bit maxpos`), 474 (`notq`, `andq`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
/-- 474: `notq %rax; andq %rax, (%rdx)` (`DELELEMENT(active, mp)`). -/
theorem nc_cp_and (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (mp : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hnM : P.n ≤ 64 * P.M) (hmp : mp < P.n)
    (hrdx : d.regs.rdx.toBitVec = cellAddr 8 P.pact (mp / 64))
    (hrax : d.regs.rax.toBitVec = bit mp)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax] d d' →
      (d'.dmem =⋆ Body P { S with active := delElt S.active mp } fr) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 476⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 474⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hw : mp / 64 < P.M := by omega
  obtain ⟨F1, hF1⟩ := active_load hm hw
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hrdx]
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
    rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  rw [Kraken.Effects.All_require_write_access]
  change Eventually _ _ _
  tsimp
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrax]
  refine gen_body _ _ (store_eq (active_store hm hw _) hrdx.symm) fun m1 hm1 => ?_
  refine hk'.out _ rfl rfl ?_ ?_
  · regk
  · simpa [delElt, upd_wd] using hm1

set_option maxHeartbeats 4000000 in
/-- 467: `orq %rax, (%rdx)` (`ADDELEMENT(active, cell1)`), `&active[maxpos >> 6]`, `bit maxpos`. -/
theorem nc_cp_or (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 mp : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hc1 : cell1 < P.n) (hmp : mp < P.n)
    (hmpf : fr .maxpos = (mp : Int))
    (hrdx : d.regs.rdx.toBitVec = cellAddr 8 P.pact (cell1 / 64))
    (hrax : d.regs.rax.toBitVec = bit cell1) (hrsi : d.regs.rsi.toBitVec = P.pact)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .rcx, .rdx] d d' →
      (d'.dmem =⋆ Body P { S with active := delElt (addElt S.active cell1) mp } fr) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 476⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 467⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hw : cell1 / 64 < P.M := by omega
  obtain ⟨Fa, hFa⟩ := active_load hm hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp; rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp; rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  tsimp
  rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrax, hrdx]
  have hm1 := active_store hm hw (S.active (cell1 / 64) ||| bit cell1)
  generalize Mem.storeInt d.dmem (cellAddr 8 P.pact (cell1 / 64)) 8
    (S.active (cell1 / 64) ||| bit cell1).toInt = dm1 at hm1 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .maxpos) ?_
    tsimp; exact slot_eq hrsp .maxpos rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hmpf, BitVec.ofInt_natCast]
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hc : cnt = mp % 64 := by
    simp only [cnt, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hc
  have hax : (BitVec.ofNat 64 mp).ushiftRight 6 = BitVec.ofNat 64 (mp / 64) := ushr6 _ (by omega)
  simp only [Track4.Fn.ofNat_toNat_bv, BitVec.ofInt_natCast, hax, hrsi]
  have key : ∀ q : MachineData, q.dmem = dm1 → q.rom = d.rom → q.df = d.df →
      RegK [.rax, .rcx, .rdx] d q →
      q.regs.rdx.toBitVec = cellAddr 8 P.pact (mp / 64) → q.regs.rax.toBitVec = bit mp →
      Eventually (step1 t3Prog.toExecutable) Q ⟨q, tA 474⟩ := by
    intro q hqm hqr hqd hqk hqs hqx
    refine nc_cp_and P _ fr q mp Q (hqm ▸ hm1) hnM hmp hqs hqx ?_
    intro d' h1 h2 h3 h4
    refine hk'.out d' (h1.trans hqr) (h2.trans hqd) (hqk.trans (h3.mono (by simp))) ?_
    simpa [addElt] using h4
  have hrdx' : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.rsi.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 (mp / 64)).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = cellAddr 8 P.pact (mp / 64) := by
    tsimp
    rw [hrsi]
    exact addr_8 _ _ (by omega)
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    refine key _ rfl rfl rfl (by regk) hrdx' ?_
    show _ = (1#64 <<< 63) >>> (mp % 64)
    rw [hz]; rfl
  simp only [Kraken.Effects.All]; intro af2
  split
  · split
    · exact key _ rfl rfl rfl (by regk) hrdx' rfl
    · simp only [Kraken.Effects.All]; intro of
      exact key _ rfl rfl rfl (by regk) hrdx' rfl
  · exfalso; omega

/-- The active fix of a split cell (P1's `ntCell`). -/
def actFix (a : Nat → BitVec 64) (cell1 mp : Nat) : Nat → BitVec 64 :=
  if isElt a cell1 then a else delElt (addElt a cell1) mp

set_option maxHeartbeats 4000000 in
/-- 465: `testq %rax, (%rdx); jnz .Ln_tail` (`ISELEMENT(active, cell1)`). -/
theorem nc_cp_test (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 mp : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hc1 : cell1 < P.n) (hmp : mp < P.n)
    (hmpf : fr .maxpos = (mp : Int))
    (hrdx : d.regs.rdx.toBitVec = cellAddr 8 P.pact (cell1 / 64))
    (hrax : d.regs.rax.toBitVec = bit cell1) (hrsi : d.regs.rsi.toBitVec = P.pact)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .rcx, .rdx] d d' →
      (d'.dmem =⋆ Body P { S with active := actFix S.active cell1 mp } fr) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 476⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 465⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hw : cell1 / 64 < P.M := by omega
  obtain ⟨Fa, hFa⟩ := active_load hm hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp; rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  refine gen_status _ _ fun st hst => ?_
  have hzf : st.zf = !isElt S.active cell1 := by
    rw [← hst]
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrax, isElt, bne,
      Bool.not_not]
    rfl
  sym => kstep 1; tactic =>
  simp only [hzf]
  cases hact : isElt S.active cell1
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine nc_cp_or P S fr _ cell1 mp Q hm hrsp hnlt hnM hc1 hmp hmpf hrdx hrax hrsi ?_
    intro d' h1 h2 h3 h4
    refine hk'.out d' h1 h2 (RegK.trans (by regk) h3) ?_
    simpa [actFix, hact] using h4
  · simp only [Bool.not_true, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk'.out _ rfl rfl (by regk) ?_
    simpa [actFix, hact] using hm

set_option maxHeartbeats 4000000 in
/-- **`.Ln_copied`** (456) to `.Ln_tail` (476): the active fix; `r8 = S_CELL1`. -/
theorem nc_copied (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 mp : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hc1 : cell1 < P.n) (hmp : mp < P.n)
    (hcl : fr .cell1 = (cell1 : Int)) (hmpf : fr .maxpos = (mp : Int))
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rax, .rcx, .rdx, .rsi, .r8] d d' → d'.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
      (d'.dmem =⋆ Body P { S with active := actFix S.active cell1 mp } fr) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 476⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 456⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .cell1) ?_
    tsimp; exact slot_eq hrsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hcl, BitVec.ofInt_natCast]
  obtain ⟨Fa, hFa⟩ := act_arg_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp; rw [hrsp, act_slot]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hc : cnt = cell1 % 64 := by
    simp only [cnt, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hc
  have hax : (BitVec.ofNat 64 cell1).ushiftRight 6 = BitVec.ofNat 64 (cell1 / 64) :=
    ushr6 _ (by omega)
  simp only [Track4.Fn.ofNat_toNat_bv, BitVec.ofInt_natCast, hax]
  have key : ∀ q : MachineData, q.dmem = d.dmem → q.rom = d.rom → q.df = d.df →
      RegK [.rax, .rcx, .rdx, .rsi, .r8] d q → q.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
      q.regs.rsi.toBitVec = P.pact →
      q.regs.rdx.toBitVec = cellAddr 8 P.pact (cell1 / 64) → q.regs.rax.toBitVec = bit cell1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨q, tA 465⟩ := by
    intro q hqm hqr hqd hqk hq8 hqsi hqs hqx
    have hsp : q.regs.rsp.toBitVec = P.r - 184#64 := by
      have := hqk .rsp (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrsp
    refine nc_cp_test P S fr q cell1 mp Q (hqm ▸ hm) hsp hnlt hnM hc1 hmp hmpf hqs hqx hqsi ?_
    intro d' h1 h2 h3 h4
    refine hk'.out d' (h1.trans hqr) (h2.trans hqd) (hqk.trans (h3.mono (by simp))) ?_ h4
    have := h3 .r8 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hq8
  have hrdx' : BitVec.setWidth 64 (BitVec.ofInt 64 P.pact.toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 (cell1 / 64)).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = cellAddr 8 P.pact (cell1 / 64) := by
    rw [BitVec.ofInt_toInt]; tsimp
    exact addr_8 _ _ (by omega)
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    refine key _ rfl rfl rfl (by regk) rfl rfl hrdx' ?_
    show _ = (1#64 <<< 63) >>> (cell1 % 64)
    rw [hz]; rfl
  simp only [Kraken.Effects.All]; intro af2
  split
  · split
    · exact key _ rfl rfl rfl (by regk) rfl rfl hrdx' rfl
    · simp only [Kraken.Effects.All]; intro of
      exact key _ rfl rfl rfl (by regk) rfl rfl hrdx' rfl
  · exfalso; omega

end Track3.Refine.Nc
