import Track4.Fn.T3Targetcell.TcRState

/-!
# The rows loop's head in `t3_targetcell` (KB; iteration 11)

* `rh_head` (`.Ltc_R` to `.Ltc_A0`, or to directive 107 with the row's start loaded, `MapWc`);
* `rh_jmp` (directive 107, `jmp t3_tcR`, to `tR` with `MapWc`).

The P/W choice, P and W1 are in `t3_tcR` (`TcRHead.lean`, ...).
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g32 toInt_ofNat64 ofInt_ofBytes_toBytes)

variable [WellFormedLayout t3tcProg]
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000 in
theorem rh_head (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hR : MapR P v2 d) (hI : RInv P nnt v2 s) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (nnt ≤ v2 ∧ st.pc = tA kA0 ∧ At t P s fr st.data ∧ MapR P v2 st.data) ∨
        (v2 < nnt ∧ st.pc = tA 105 ∧ At t P s fr st.data ∧
          MapWc P (s.workperm v2).toNat v2 st.data))
      ⟨d, tA kR⟩ := by
  have hnl := hF.nlt
  have hv2 : v2 < 2^62 := by have := hI.v2n; have := hI.nnt2; omega
  have hnn : nnt < 2^62 := by have := hI.nnt2; omega
  have h1 := fr_load ha.mem .nnt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .nnt rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hge : (st.sf == st.of) = decide ((nnt : Int) ≤ v2) := by
    have := cond_ge64 (BitVec.ofNat 64 v2) (BitVec.ofNat 64 nnt)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, v, ofInt_ofBytes_toBytes 64 8 rfl, hN.cnt, hR.rbx,
      BitVec.ofInt_natCast, toInt_ofNat64 (show v2 < 2^63 by omega),
      toInt_ofNat64 (show nnt < 2^63 by omega)]
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (nnt : Int) ≤ v2
  · simp only [hge, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, ha.kbCongr rfl rfl rfl rfl, hR.kbCongr rfl rfl⟩)
  simp only [hge, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hvn : v2 < nnt := by omega
  have hw := hI.wpS v2 hvn
  have hn2 := hI.nnt2
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hw2 : s.workperm v2 < 2147483648 := by omega
  have h2 := fr_load ha.mem .wp
  obtain ⟨F, h3⟩ := wp_load ha.mem (i := v2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact slot_eq ha.rsp .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, ha.fix.wp,
    BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_bv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hR.rbx, idx_addrK 4 v2 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    rb_sxN _ hw.1 hw2]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .lab) ?_
    tsimp; exact slot_eq ha.rsp .lab rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .ptn) ?_
    tsimp; exact slot_eq ha.rsp .ptn rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .lev) ?_
    tsimp; exact slot_eq ha.rsp .lev rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, ha.fix.lab,
    ha.fix.ptn, ha.fix.lev, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rename_i x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  exact .done _ (Or.inr ⟨hvn, rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, hR.rbx, hR.r15⟩⟩)

set_option maxHeartbeats 1000000 in
/-- Directive 107: `jmp t3_tcR` (rel32, out of the chunk), with `MapWc`. -/
theorem rh_jmp (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (st v2 : Nat)
    (ha : At t P s fr d) (hc : MapWc P st v2 d) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tR ∧ At t P s fr q.data ∧ MapWc P st v2 q.data)
      ⟨d, tA 105⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ha, hc⟩

end Track3.Targetcell
