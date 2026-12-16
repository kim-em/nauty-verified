import Track4.Sp.Fn.T3Targetcell.SegNLib
import Track4.Shared.Lib.Nauty

/-!
# `SegN`, the head of `.Lsc_N` (agent ST4): load `c = NNTCELL[e[ep]]`, then the singleton test,
the `c = cur` test (with `++run`), to `.Lsc_Nnext` or `.Lsc_new`.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq store_eq ofInt_ofBytes_toBytes toInt_sx32 toInt_ofInt32 toInt_ofNat64
  idx_addrK cond_z64)

variable [WellFormedLayout t3sProg]
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000 in
theorem ST4_head (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep k hc : Nat) (cur : Int) (run : Nat) (w3 : Nat → Int)
    (hF : Fx P) (ha : At t P { s with w3 := w3 } fr d) (hm : MapN P nnt i mx best ep (k + 1) hc cur run d)
    (hI : CInv P nnt s) (hep : ep < P.nde) (hc0 : 0 ≤ cur) (hcn : cur < nnt)
    (hrun : run + 1 < 2147483648) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P { s with w3 := w3 } fr st.data ∧
        ((s.w2 (P.ev ep).toNat = P.n ∧ st.pc = tA kNnext ∧
            MapN P nnt i mx best (ep + 1) (k + 1) hc cur run st.data) ∨
         (s.w2 (P.ev ep).toNat ≠ P.n ∧ s.w2 (P.ev ep).toNat = cur ∧ st.pc = tA kNnext ∧
            MapN P nnt i mx best (ep + 1) (k + 1) hc cur (run + 1) st.data) ∨
         (s.w2 (P.ev ep).toNat ≠ P.n ∧ s.w2 (P.ev ep).toNat ≠ cur ∧ st.pc = tA kNew ∧
            MapN P nnt i mx best (ep + 1) (k + 1) hc cur run st.data ∧
            st.data.regs.rax.toBitVec = BitVec.ofInt 64 (s.w2 (P.ev ep).toNat))))
      ⟨d, tA kN⟩ := by
  have hnl := hF.nlt
  have hev := hF.ev ep hep
  have hev2 : P.ev ep < 2 ^ 31 := by have := hev.2; omega
  have hxn : (P.ev ep).toNat < P.n := by omega
  have hcv : s.w2 (P.ev ep).toNat = P.n ∨ (0 ≤ s.w2 (P.ev ep).toNat ∧ s.w2 (P.ev ep).toNat < nnt) :=
    hI.cell _ hxn
  have hnn := hI.nnt2
  have hcv0 : 0 ≤ s.w2 (P.ev ep).toNat := by omega
  have hcv1 : s.w2 (P.ev ep).toNat < 2 ^ 31 := by omega
  have hc2 : (P.ev ep).toNat < P.c2 := by have := hF.c2; omega
  have hcur : cur = (cur.toNat : Int) := (Int.toNat_of_nonneg hc0).symm
  have hcurl : cur.toNat < 2 ^ 31 := by omega
  obtain ⟨F, h1⟩ := ev_load ha.mem hep
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rw [hm.rsi]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ST4_sx_nat hev.1 hev2]
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv : v1 = P.pe + BitVec.ofNat 64 (4 * (ep + 1)) := by
    simp (config := {zetaDelta := true}) only [v1, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.rsi]
    rw [show 4 * (ep + 1) = 4 * ep + 4 by omega, ← ST4_add, BitVec.add_comm (4#64), BitVec.add_assoc]
  clear_value v1; subst hv
  obtain ⟨F2, h2⟩ := w2_load ha.mem (i := (P.ev ep).toNat) hc2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp
    rw [hm.c.r8, idx_addrK 4 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ST4_sx_nat hcv0 hcv1]
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hz : st.zf = decide (s.w2 (P.ev ep).toNat = (P.n : Int)) := by
    simp (config := {zetaDelta := true}) only [st, v, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.c.rcx, cond_z64]
    rw [decide_eq_decide, ST4_ofNat_eq (by omega) (by omega)]; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hs : s.w2 (P.ev ep).toNat = (P.n : Int)
  · simp only [hz, decide_eq_true hs, ↓reduceIte]
    exact .done _ ⟨ST4_At_congr ha rfl rfl rfl rfl, Or.inl ⟨hs, rfl, ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, hm.rdx, hm.rbx,
      hm.rbp, hm.r11⟩⟩⟩
  simp only [hz, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hz : st.zf = decide (s.w2 (P.ev ep).toNat = cur) := by
    simp (config := {zetaDelta := true}) only [st, v, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.rbp, cond_z64, ST4_ofInt_nat hc0]
    rw [decide_eq_decide, ST4_ofNat_eq (by omega) (by omega)]; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases hq : s.w2 (P.ev ep).toNat = cur
  · simp only [hz, decide_eq_true hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w32 _
    have hw : w32 = BitVec.ofNat 32 (run + 1) := by
      simp (config := {zetaDelta := true}) only [w32, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        hm.r11]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.ofNat_add]
      rfl
    clear_value w32; subst hw
    exact .done _ ⟨ST4_At_congr ha rfl rfl rfl rfl, Or.inr (Or.inl ⟨hs, hq, rfl,
      ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, hm.rdx, hm.rbx, hm.rbp,
        ST4_setWidth_ofNat32 (by omega)⟩⟩)⟩
  · simp only [hz, decide_eq_false hq, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨ST4_At_congr ha rfl rfl rfl rfl, Or.inr (Or.inr ⟨hs, hq, rfl,
      ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, hm.rdx, hm.rbx, hm.rbp, hm.r11⟩, ST4_ofInt_nat hcv0 ▸ rfl⟩)⟩

end Track3.SpTargetcell
