import Track4.Sp.Fn.T3Targetcell.SegNHead
import Track4.Sp.Fn.T3Targetcell.SegNNew

/-!
# `SegN` (agent ST4): the run-count loop `.Lsc_N` to `.Lsc_flush` (model: `nLoop`)

* `ST4_nnext`: `.Lsc_Nnext` (`--t; if (t > 0) goto .Lsc_N; goto .Lsc_flush;`);
* `ST4_body`: one round, from `.Lsc_N` (`SegNHead.ST4_head`, `SegNNew.ST4_new1/2`), as
  `ST4step`;
* `ST4_loop`: the induction on the trip count; `segN_ok : SegN`.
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
theorem ST4_nnext (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep k hc : Nat) (cur : Int) (run : Nat)
    (ha : At t P s fr d) (hm : MapN P nnt i mx best ep (k + 1) hc cur run d) (hk : k < 2 ^ 40) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧ MapN P nnt i mx best ep k hc cur run st.data ∧
        ((0 < k ∧ st.pc = tA kN) ∨ (k = 0 ∧ st.pc = tA kFlush)))
      ⟨d, tA kNnext⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 64 k := by
    simp (config := {zetaDelta := true}) only [v, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hm.rdx]
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    omega
  have hmsb : (BitVec.ofNat 64 k).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
  have hz : (BitVec.ofNat 64 k == BitVec.zero 64) = decide (k = 0) := by
    rw [Track3.Refine.zero_iff64, toInt_ofNat64 (by omega)]; simp only [decide_eq_decide]; omega
  have hg : (!st.zf && (st.sf == st.of)) = decide (0 < k) := by
    simp (config := {zetaDelta := true}) only [st, hv, hz, hmsb, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.rdx, toInt_ofNat64 (show k < 2 ^ 63 by omega),
      toInt_ofNat64 (show k + 1 < 2 ^ 63 by omega)]
    by_cases h : k = 0
    · simp [h]
    · simp [h]; omega
  clear_value st v
  subst hv
  sym =>
  kstep 1
  tactic =>
  by_cases hk0 : 0 < k
  · simp only [hg, decide_eq_true hk0, ↓reduceIte]
    exact .done _ ⟨ST4_At_congr ha rfl rfl rfl rfl,
      ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, hm.rsi, rfl, hm.rbx, hm.rbp, hm.r11⟩,
      Or.inl ⟨hk0, rfl⟩⟩
  · simp only [hg, decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨ST4_At_congr ha rfl rfl rfl rfl,
      ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, hm.rsi, rfl, hm.rbx, hm.rbp, hm.r11⟩,
      Or.inr ⟨by omega, rfl⟩⟩

/-- One round of `.Lsc_N`, as the model's `ST4step`. -/
theorem ST4_body (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep k hc : Nat) (cur : Int) (run : Nat) (w3 : Nat → Int)
    (hF : Fx P) (ha : At t P { s with w3 := w3 } fr d)
    (hm : MapN P nnt i mx best ep (k + 1) hc cur run d) (hI : CInv P nnt s) (hH : HitsI nnt w3)
    (hc0 : 0 ≤ cur) (hcn : cur < nnt) (hrun : run + (k + 1) < 2147483648) (hep : ep < P.nde)
    (hnn : 2 * nnt ≤ P.n) (hk : k < 2 ^ 40)
    (hq : (ST4step P.par s.w2 ep w3 hc cur run).2.1 ≤ nnt) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P { s with w3 := (ST4step P.par s.w2 ep w3 hc cur run).1 } fr st.data ∧
        MapN P nnt i mx best (ep + 1) k (ST4step P.par s.w2 ep w3 hc cur run).2.1
          (ST4step P.par s.w2 ep w3 hc cur run).2.2.1 (ST4step P.par s.w2 ep w3 hc cur run).2.2.2
          st.data ∧
        ((0 < k ∧ st.pc = tA kN) ∨ (k = 0 ∧ st.pc = tA kFlush)))
      ⟨d, tA kN⟩ := by
  have hnl := hF.nlt
  have hev := hF.ev ep hep
  have hxn : (P.ev ep).toNat < P.n := by omega
  have hcell := hI.cell _ hxn
  refine eventually_trans _ _ _ _
    (ST4_head t P s fr d nnt i mx best ep k hc cur run w3 hF ha hm hI hep hc0 hcn (by omega)) ?_
  rintro st ⟨ha1, (⟨hs, hpc, hm1⟩ | ⟨hs, hq1, hpc, hm1⟩ | ⟨hs, hq1, hpc, hm1, hax⟩)⟩
  · have e : ST4step P.par s.w2 ep w3 hc cur run = (w3, hc, cur, run) := by
      exact ST4step_sing (P := P.par) hs
    rw [e]
    have := ST4_nnext t P _ fr st.data nnt i mx best (ep + 1) k hc cur run ha1 hm1 hk
    rw [← hpc] at this; exact this
  · have e : ST4step P.par s.w2 ep w3 hc cur run = (w3, hc, cur, run + 1) := by
      exact ST4step_same (P := P.par) hs hq1
    rw [e]
    have := ST4_nnext t P _ fr st.data nnt i mx best (ep + 1) k hc cur (run + 1) ha1 hm1 hk
    rw [← hpc] at this; exact this
  · have hc' : 0 ≤ s.w2 (P.ev ep).toNat ∧ s.w2 (P.ev ep).toNat < nnt := by omega
    have h1 := ST4_new1 t P s fr st.data nnt i mx best (ep + 1) (k + 1) hc cur run w3
      (s.w2 (P.ev ep).toNat) hF ha1 hm1 hax hc0 hcn hnn
    rw [← hpc] at h1
    refine eventually_trans _ _ _ _ h1 ?_
    rintro st2 ⟨hpc2, ha2, hm2, hax2⟩
    have hH1 := ST4_hits_upd hH cur.toNat (w3 cur.toNat + (run : Int))
    have h2 := ST4_new2 t P s fr st2.data nnt i mx best (ep + 1) (k + 1) hc
      (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int)))) (s.w2 (P.ev ep).toNat) hF ha2 hm2
      hax2 hH1 hc'.1 hc'.2 hnn (by
        intro h0
        have e : (ST4step P.par s.w2 ep w3 hc cur run).2.1 = hc + 1 := by
          rw [ST4step_push (P := P.par) hs hq1 h0]
        omega)
    rw [← hpc2] at h2
    refine eventually_trans _ _ _ _ h2 ?_
    rintro st3 ⟨hpc3, (⟨h0, ha3, hm3⟩ | ⟨h0, ha3, hm3⟩)⟩
    · have e : ST4step P.par s.w2 ep w3 hc cur run =
          (upd (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int)))) (P.n / 2 + hc)
            (s.w2 (P.ev ep).toNat), hc + 1, s.w2 (P.ev ep).toNat, 1) := by
        exact ST4step_push (P := P.par) hs hq1 h0
      rw [e]
      have := ST4_nnext t P _ fr st3.data nnt i mx best (ep + 1) k (hc + 1) _ 1 ha3 hm3 hk
      rw [← hpc3] at this; exact this
    · have e : ST4step P.par s.w2 ep w3 hc cur run =
          (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))), hc, s.w2 (P.ev ep).toNat, 1) := by
        exact ST4step_nopush (P := P.par) hs hq1 h0
      rw [e]
      have := ST4_nnext t P _ fr st3.data nnt i mx best (ep + 1) k hc _ 1 ha3 hm3 hk
      rw [← hpc3] at this; exact this

/-- The loop: induction on the trip count `tl`. -/
theorem ST4_loop (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (nnt i : Nat) (mx : Int)
    (best : Nat) (hF : Fx P) (hI : CInv P nnt s) (hnn : 2 * nnt ≤ P.n) :
    ∀ (tl ep hc : Nat) (cur : Int) (run : Nat) (w3 : Nat → Int) (d : MachineData),
    At t P { s with w3 := w3 } fr d → MapN P nnt i mx best ep tl hc cur run d →
    HitsI nnt w3 → 0 ≤ cur → cur < nnt → 1 ≤ run → run + tl < 2147483648 →
    0 < tl → ep + tl ≤ P.nde →
    (nLoop P.par s.w2 tl ep w3 hc cur run).2.1 ≤ nnt →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kFlush ∧
        At t P { s with w3 := (nLoop P.par s.w2 tl ep w3 hc cur run).1 } fr st.data ∧
        HitsI nnt (nLoop P.par s.w2 tl ep w3 hc cur run).1 ∧
        MapN P nnt i mx best (ep + tl) 0 (nLoop P.par s.w2 tl ep w3 hc cur run).2.1
          (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.1
          (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.2 st.data ∧
        0 ≤ (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.1 ∧
        (nLoop P.par s.w2 tl ep w3 hc cur run).2.2.1 < nnt)
      ⟨d, tA kN⟩ := by
  intro tl
  induction tl with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h0; exact absurd h0 (Nat.lt_irrefl 0)
  | succ k ih =>
    intro ep hc cur run w3 d ha hm hH hc0 hcn hr hrk _ hep hfin
    have hnde := hF.nde
    have hep1 : ep < P.nde := by omega
    have hev := hF.ev ep hep1
    have hxn : (P.ev ep).toNat < P.n := by have := hF.nlt; omega
    have hcell := hI.cell _ hxn
    rw [ST4_nLoop_succ] at hfin ⊢
    have hq : (ST4step P.par s.w2 ep w3 hc cur run).2.1 ≤ nnt :=
      Nat.le_trans (ST4_nLoop_hc _ _ _ _ _ _ _ _) hfin
    have hinv := ST4step_inv P.par s.w2 ep w3 hc cur run k nnt hcell hH hc0 hcn hr hrk hnn
    refine eventually_trans _ _ _ _
      (ST4_body t P s fr d nnt i mx best ep k hc cur run w3 hF ha hm hI hH hc0 hcn hrk hep1 hnn
        (by omega) hq) ?_
    rintro st ⟨ha1, hm1, (⟨hk, hpc⟩ | ⟨hk, hpc⟩)⟩
    · have := ih (ep + 1) _ _ _ _ st.data ha1 hm1 hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1
        hinv.2.2.2.2 hk (by omega) hfin
      rw [← hpc, show ep + 1 + k = ep + (k + 1) by omega] at this
      exact this
    · subst hk
      simp only [ST4_nLoop_zero]
      exact .done _ ⟨hpc, ha1, hinv.1, hm1, hinv.2.1, hinv.2.2.1⟩

/-- **`SegN`** proved. -/
theorem segN_ok : SegN := by
  intro t P s fr d nnt i mx best ep tl hc cur run w3 hF ha hm hI hH hc0 hcn hr hrt ht hep hnn hfin
  exact ST4_loop t P s fr nnt i mx best hF hI hnn tl ep hc cur run w3 d ha hm hH hc0 hcn hr hrt ht
    hep hfin

end Track3.SpTargetcell
