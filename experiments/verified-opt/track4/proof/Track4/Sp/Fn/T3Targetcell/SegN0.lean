import Track4.Sp.Fn.T3Targetcell.SegST3Lib

/-!
# `SegN0`: the first-neighbour loop `.Lsc_N0` (agent ST3)
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g64 cond_l64 cond_le64 cond_z64
  cond_g32 cond_ge32 cond_l32 toInt_ofNat64 toInt_ofNat32 ofInt_ofBytes_toBytes setWidth32_ofNat
  ofNat64_add_one gen_status THide)

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 1000000 in
/-- One N0 round (`.Lsc_N0` with `tl + 1` neighbours left). -/
private theorem st3_n0Body (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep tl : Nat)
    (hP : Fx P) (hA : At t P s fr d) (hM : MapN0 P nnt i mx best ep (tl + 1) d) (hC : CInv P nnt s)
    (hep : ep + (tl + 1) ≤ P.nde) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        ((s.w2 (P.ev ep).toNat ≠ P.n ∧ st.pc = tA kFirst ∧ MapN0 P nnt i mx best (ep + 1) (tl + 1) st.data ∧
            st.data.regs.rax.toBitVec = BitVec.ofInt 64 (s.w2 (P.ev ep).toNat)) ∨
         (s.w2 (P.ev ep).toNat = P.n ∧ 0 < tl ∧ st.pc = tA kN0 ∧
            MapN0 P nnt i mx best (ep + 1) tl st.data) ∨
         (s.w2 (P.ev ep).toNat = P.n ∧ tl = 0 ∧ st.pc = tA kK0 ∧ MapC P nnt i mx best st.data ∧
            st.data.regs.rbx.toBitVec = 0#64)))
      ⟨d, tA kN0⟩ := by
  have hn := hP.nlt
  have hnde := hP.nde
  have i1 : ep < P.nde := by omega
  have he := hP.ev ep i1
  have he31 : P.ev ep < 2 ^ 31 := by omega
  obtain ⟨v, hvv⟩ : ∃ v, (P.ev ep).toNat = v := ⟨_, rfl⟩
  have hvn : v < P.n := by omega
  have i2 : v < P.c2 := by have := hP.c2; omega
  have hcl := hC.cell v hvn
  have hc0 : 0 ≤ s.w2 v := by have := hP.n0; omega
  have hc31 : s.w2 v < 2 ^ 31 := by have := hC.nnt2; omega
  have i3 : v < 2 ^ 61 := by omega
  obtain ⟨F, h1⟩ := ev_load hA.mem i1
  obtain ⟨F2, h2⟩ := w2_load hA.mem i2
  rw [hvv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rw [hM.rsi]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_sx_nat he.1 he31, hvv]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp
    rw [hM.c.r8, st3_addr4 _ _ i3]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_sx_nat hc0 hc31]
  rename_i vs _
  have hvs : vs = P.pe + BitVec.ofNat 64 (4 * (ep + 1)) := by
    simp only [vs, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hM.rsi]
    rw [Nat.mul_add, BitVec.ofNat_add]; bv_omega
  clear_value vs; subst hvs
  sym => kstep 1; tactic =>
  rename_i vc st
  have hz : (st.zf) = decide (s.w2 v = P.n) := by
    simp (config := {zetaDelta := true}) only [st, vc, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hM.c.rcx, cond_z64]
    simp only [decide_eq_decide]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro h; rw [h]; simp
  clear_value vc st
  sym => kstep 1; tactic =>
  by_cases hcn : s.w2 v = P.n
  · simp only [hz, decide_eq_true hcn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i vd st2
    have hcnd : (!st2.zf && (st2.sf == st2.of)) = decide (0 < tl) := by
      simp (config := {zetaDelta := true}) only [st2, vd, hM.rdx, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv, st3_dec]
      exact st3_dec_g tl (by omega)
    have hvd : vd = BitVec.ofNat 64 tl := by
      simp (config := {zetaDelta := true}) only [vd, hM.rdx, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv, st3_dec]
    clear_value vd st2
    subst hvd
    sym => kstep 1; tactic =>
    simp only [hcnd]
    by_cases h0 : 0 < tl
    · simp only [decide_eq_true h0, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact .done _ ⟨hA.st3 rfl rfl rfl rfl, Or.inr (Or.inl ⟨hcn, h0, rfl,
        ⟨hM.c.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, hM.rbx⟩⟩)⟩
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      exact .done _ ⟨hA.st3 rfl rfl rfl rfl, Or.inr (Or.inr ⟨hcn, by omega, rfl,
        hM.c.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, hM.rbx⟩)⟩
  · simp only [hz, decide_eq_false hcn, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st3 rfl rfl rfl rfl, Or.inl ⟨hcn, rfl,
      ⟨hM.c.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, hM.rdx, hM.rbx⟩, st3_ofInt_nat hc0 ▸ rfl⟩⟩
private theorem st3_n0Loop_succ (P : TP) (w2 : Nat → Int) (k ep : Nat) :
    n0Loop P.par w2 (k + 1) ep =
      if w2 (P.ev ep).toNat ≠ (P.n : Int) then some (w2 (P.ev ep).toNat, k, ep + 1)
      else n0Loop P.par w2 k (ep + 1) := rfl

/-- **N0**: `SegN0`, by induction on the neighbours left. -/
theorem segN0_ok : SegN0 := by
  intro t P s fr d nnt i mx best ep tl hP hA hM hC htl hep
  induction tl generalizing ep d with
  | zero => omega
  | succ k ih =>
    refine eventually_trans _ _ _ _ (st3_n0Body t P s fr d nnt i mx best ep k hP hA hM hC hep) ?_
    rw [st3_n0Loop_succ]
    rintro st' ⟨hA', (⟨hcn, hpc, hM', hax⟩ | ⟨hcn, hk, hpc, hM'⟩ | ⟨hcn, hk, hpc, hM', hbx⟩)⟩
    · rw [if_pos hcn]
      exact .done _ ⟨hA', Or.inr ⟨_, _, _, rfl, hpc, hM', hax⟩⟩
    · rw [if_neg (fun h => h hcn)]
      have := ih st'.data (ep + 1) hA' hM' hk (by omega)
      rw [← hpc] at this
      exact this
    · rw [if_neg (fun h => h hcn), hk]
      exact .done _ ⟨hA', Or.inl ⟨rfl, hpc, hM', hbx⟩⟩

end

end Track3.SpTargetcell
