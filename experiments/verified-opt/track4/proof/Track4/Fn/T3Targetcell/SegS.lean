import Track4.Fn.T3Targetcell.SegSscan

/-!
# `t3_targetcell`: S (the starts of the nonsingleton cells, `SegS`) (agent KA)

`segS_ok : SegS` and the stronger `segS'_ok : SegS'` (the post also has `nnt' ≤ n`, which
`SegSdone'` needs).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq gen_status THide ofInt_ofBytes_toBytes)
open Track3.Targetcell.KA

set_option maxRecDepth 100000
set_option linter.deprecated false

/-- `cellEnd` stops at or after its start, and before `n` (`ptn[n-1] ≤ level`). -/
theorem KA.cellEnd_bound (P : TP) (hlast : P.ptn (P.n - 1) ≤ P.level) :
    ∀ (k j j' : Nat), j < P.n → cellEnd P.par k j = some j' → j ≤ j' ∧ j' < P.n := by
  intro k
  induction k with
  | zero =>
    intro j j' hj hc
    rw [cellEnd] at hc
    by_cases h : P.par.ptn j > P.par.level
    · rw [if_pos h] at hc; cases hc
    · rw [if_neg h] at hc; cases hc; omega
  | succ k ih =>
    intro j j' hj hc
    rw [cellEnd] at hc
    by_cases h : P.par.ptn j > P.par.level
    · rw [if_pos h] at hc
      have hj1 : j + 1 < P.n := by
        simp only [TP.par_ptn, TP.par_level] at h
        rcases Nat.lt_or_ge (j + 1) P.n with h' | h'
        · exact h'
        · exfalso; rw [show j = P.n - 1 by omega] at h; omega
      have := ih (j + 1) j' hj1 hc
      omega
    · rw [if_neg h] at hc; cases hc; omega

/-- `SegS` with the bound `nnt' ≤ n` in the post. -/
def SegS' [WellFormedLayout t3tcProg] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k i nnt nnt' : Nat)
    (wp' : Nat → Int),
    Fx P → At t P s fr d → MapS P i nnt d → i ≤ P.n → nnt ≤ i →
    starts P.par k i nnt s.workperm = some (nnt', wp') →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kSdone ∧ At t P { s with workperm := wp' } fr st.data ∧
        ∃ i', MapS P i' nnt' st.data ∧ nnt' ≤ P.n)
      ⟨d, tA kS⟩

section
variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- `.Ltc_S_next`: `incq %rax; jmp .Ltc_S`. -/
private theorem s_next (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hA : At t P s fr d) (j nnt : Nat) (hM : MapS P j nnt d)
    (hK : THide (∀ d' : MachineData, At t P s fr d' → MapS P (j + 1) nnt d' →
      Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kS⟩)) :
    Eventually (step1 t3tcProg.toExecutable) Q ⟨d, tA kSnext⟩ := by
  sym => kstep 2; tactic =>
  refine hK.out _ (hA.ka_congr rfl rfl rfl rfl) (hM.ka_rax rfl rfl rfl rfl rfl rfl rfl ?_)
  tsimp
  rw [hM.rax]; exact Track3.Refine.ofNat64_add_one j

set_option maxHeartbeats 1000000 in
/-- `.Ltc_S` at `i ≤ n`, `nnt ≤ i`: `i ≥ n` to `.Ltc_S_done`; a singleton to `.Ltc_S_next`;
else `workperm[nnt++] = i` and on to `.Ltc_Sscan`. -/
private theorem s_head (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hP : Fx P) (hA : At t P s fr d) (i nnt : Nat) (hi : i ≤ P.n)
    (hnnt : nnt ≤ i) (hM : MapS P i nnt d)
    (hX : THide (i = P.n → ∀ d' : MachineData, At t P s fr d' → MapS P i nnt d' →
      Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kSdone⟩))
    (hN : THide (i < P.n → P.ptn i ≤ P.level → ∀ d' : MachineData, At t P s fr d' →
      MapS P i nnt d' → Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kSnext⟩))
    (hC : THide (i < P.n → (P.level : Int) < P.ptn i → ∀ d' : MachineData,
      At t P { s with workperm := upd s.workperm nnt (i : Int) } fr d' →
      MapS P i (nnt + 1) d' → Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kSscan⟩)) :
    Eventually (step1 t3tcProg.toExecutable) Q ⟨d, tA kS⟩ := by
  have hn := hP.nlt
  have e1 : (BitVec.ofNat 64 i).toInt = i := Track3.Refine.toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 P.n).toInt = P.n := Track3.Refine.toInt_ofNat64 (by omega)
  have g1 : (P.n : Int) ≤ i → i = P.n := fun h => by omega
  have g2 : ¬ (P.n : Int) ≤ i → i < P.n := fun h => by omega
  sym => kstep 1; tactic =>
  rename_i a st
  have hcnd : (st.sf == st.of) = decide ((P.n : Int) ≤ i) := by
    simp only [st, a]
    rw [Track3.Refine.cond_ge64]
    tsimp
    rw [hM.rax, hM.r9, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : (P.n : Int) ≤ i
  · simp only [decide_eq_true hge, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out (g1 hge) _ (hA.ka_congr rfl rfl rfl rfl)
      (hM.ka_rax rfl rfl rfl rfl rfl rfl rfl hM.rax)
  simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
  have hlt := g2 hge
  obtain ⟨F, hF⟩ := ptn_load hA.mem hlt
  have ea : P.pp + BitVec.ofInt 64 ((BitVec.ofNat 64 i).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pp i := by
    rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr]
  have e3 : (BitVec.ofInt 32 (P.ptn i)).toInt = P.ptn i := by
    have := hP.ptn _ hlt
    exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  have ew : P.pW + BitVec.ofInt 64 ((BitVec.ofNat 64 nnt).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pW nnt := by
    rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr]
  have hnn : nnt < P.n := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hM.r13, hM.rax, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  have hcnd : (st2.sf != st2.of || st2.zf) = decide (P.ptn i ≤ (P.level : Int)) := by
    rw [← hst2]
    simp only
    rw [Track3.Refine.cond_le32]
    simp only [Track3.Refine.ofNat32_toNat, hM.rcx, ofInt_ofBytes_toBytes 32 4 rfl, e3,
      Track3.Refine.toInt_ofNat32 hP.levlt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : P.ptn i ≤ (P.level : Int)
  · simp only [decide_eq_true hg, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hN.out hlt hg _ (hA.ka_congr rfl rfl rfl rfl)
      (hM.ka_rax rfl rfl rfl rfl rfl rfl rfl hM.rax)
  simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Fw, hFw⟩ := wp_load hA.mem hnn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hM.r14, hM.rbp, ew]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r14, hM.rbp, ew, hM.rax, Track3.Refine.setWidth32_ofNat,
    Track3.Refine.toInt_ofNat32 (by omega)]
  refine gen_body _ _ (wp_store hA.mem hnn (i : Int)) fun m1 hm1 => ?_
  sym => kstep 1; tactic =>
  refine hC.out hlt (by omega) _ ⟨hA.rsp, hA.df, hA.rom, hm1, hA.fix⟩
    ⟨hM.rax, ?_, hM.r9, hM.r13, hM.rcx, hM.r14, hM.r15, hM.r12⟩
  tsimp
  rw [hM.rbp]; exact Track3.Refine.ofNat64_add_one nnt

/-- **S**'s loop by induction on `starts`'s fuel. -/
private theorem s_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P)
    (nnt' : Nat) (wp' : Nat → Int) :
    ∀ (k i nnt : Nat) (wp : Nat → Int) (d : MachineData), At t P { s with workperm := wp } fr d →
      MapS P i nnt d → i ≤ P.n → nnt ≤ i → starts P.par k i nnt wp = some (nnt', wp') →
      Eventually (step1 t3tcProg.toExecutable)
        (fun st => st.pc = tA kSdone ∧ At t P { s with workperm := wp' } fr st.data ∧
          ∃ i', MapS P i' nnt' st.data ∧ nnt' ≤ P.n)
        ⟨d, tA kS⟩ := by
  have hlast := hP.ptnLast
  intro k
  induction k with
  | zero =>
    intro i nnt wp d hA hM hi hnnt hs
    rw [starts] at hs
    refine s_head t P _ fr d hP hA i nnt hi hnnt hM (THide.mk fun hin d' hA' hM' => ?_)
      (THide.mk fun hlt _ _ _ _ => ?_) (THide.mk fun hlt _ _ _ _ => ?_)
    · rw [if_neg (show ¬ i < P.par.n by simp; omega)] at hs
      cases hs
      exact .done _ ⟨rfl, hA', i, hM', by omega⟩
    · rw [if_pos (show i < P.par.n by simp; omega)] at hs; cases hs
    · rw [if_pos (show i < P.par.n by simp; omega)] at hs; cases hs
  | succ k ih =>
    intro i nnt wp d hA hM hi hnnt hs
    rw [starts] at hs
    refine s_head t P _ fr d hP hA i nnt hi hnnt hM (THide.mk fun hin d' hA' hM' => ?_)
      (THide.mk fun hlt hle d' hA' hM' => ?_) (THide.mk fun hlt hgt d' hA' hM' => ?_)
    · rw [if_neg (show ¬ i < P.par.n by simp; omega)] at hs
      cases hs
      exact .done _ ⟨rfl, hA', i, hM', by omega⟩
    · rw [if_pos (show i < P.par.n by simp; omega),
        if_neg (show ¬ P.par.ptn i > P.par.level by simp; omega)] at hs
      exact s_next t P _ fr d' hA' i nnt hM' (THide.mk fun d'' hA'' hM'' =>
        ih (i + 1) nnt wp d'' hA'' hM'' (by omega) (by omega) hs)
    · rw [if_pos (show i < P.par.n by simp; omega),
        if_pos (show P.par.ptn i > P.par.level from hgt)] at hs
      cases hce : cellEnd P.par (P.n - i) i with
      | none => rw [show P.par.n = P.n from rfl, hce] at hs; cases hs
      | some j =>
        rw [show P.par.n = P.n from rfl, hce] at hs
        have hb := KA.cellEnd_bound P hlast _ i j hlt hce
        refine eventually_trans _ _ _ _
          (segSscan_ok t P _ fr d' (P.n - i) i j (nnt + 1) hP hA' hM' hlt hce) ?_
        rintro ⟨d2, pc2⟩ ⟨hpc, hA2, hM2⟩
        obtain rfl : pc2 = tA kSnext := hpc
        exact s_next t P _ fr d2 hA2 j (nnt + 1) hM2 (THide.mk fun d'' hA'' hM'' =>
          ih (j + 1) (nnt + 1) (upd wp nnt (i : Int)) d'' hA'' hM'' (by omega) (by omega) hs)

/-- **S** with `nnt' ≤ n`: `SegS'`. -/
theorem segS'_ok : SegS' := by
  intro t P s fr d k i nnt nnt' wp' hP hA hM hi hnnt hs
  exact s_loop t P s fr hP nnt' wp' k i nnt s.workperm d hA hM hi hnnt hs

/-- **S**: `SegS`. -/
theorem segS_ok : SegS := by
  intro t P s fr d k i nnt nnt' wp' hP hA hM hi hnnt hs
  refine eventually_weaken _ _ _ _ (fun st ⟨h1, h2, i', h3, _⟩ => ⟨h1, h2, i', h3⟩)
    (segS'_ok t P s fr d k i nnt nnt' wp' hP hA hM hi hnnt hs)

end

end Track3.Targetcell
