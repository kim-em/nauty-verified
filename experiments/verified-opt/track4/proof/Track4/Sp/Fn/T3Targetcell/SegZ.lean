import Track4.Sp.Fn.T3Targetcell.SegFill

/-!
# `t3s_targetcell`: the zero loop `.Lsc_Z` and the cell loop's set-up (`SegZ`) (agent ST2)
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

theorem ST2.ushr1 (h : Nat) (hh : h < 2 ^ 64) :
    (BitVec.ofNat 64 h).ushiftRight 1 = BitVec.ofNat 64 (h / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 64 h).ushiftRight 1 = (BitVec.ofNat 64 h) >>> 1 from rfl,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ST2.sw0 : BitVec.setWidth 64 (0#32) = BitVec.ofNat 64 0 := by decide

theorem ST2.xor0 (v : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 v ^^^ BitVec.setWidth 32 v) = BitVec.ofNat 64 0 := by
  rw [BitVec.xor_self]; exact ST2.sw0

theorem ST2.m1 : (18446744073709551615#64) = BitVec.ofInt 64 (-1) := by decide

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 1000000 in
/-- One round of `.Lsc_Z` at `x < nnt`. -/
private theorem ST2.z_step (t : MachineData) (P : TP) (s : St) (fr : Nat → Int)
    (d : MachineData) {Q : MachineState → Prop} (hP : Fx P) (hA : At t P s fr d) (x nnt : Nat)
    (hx : x < nnt) (hnnt : 2 * nnt ≤ P.n) (hM : MapZ P x nnt d)
    (hX : THide (nnt ≤ x + 1 → ∀ d' : MachineData,
      At t P { s with w3 := upd s.w3 x 0 } fr d' → MapC P nnt 0 (-1) 0 d' →
      Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA kC⟩))
    (hK : THide (x + 1 < nnt → ∀ d' : MachineData,
      At t P { s with w3 := upd s.w3 x 0 } fr d' → MapZ P (x + 1) nnt d' →
      Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA kZ⟩)) :
    Eventually (step1 t3sProg.toExecutable) Q ⟨d, tA kZ⟩ := by
  have hn := hP.nlt
  have h3 : x < P.c3 := by have := hP.c3; omega
  have e3 := ST2.addr4 P.w3 x (by omega)
  have e1 : (BitVec.ofNat 64 (x + 1)).toInt = ((x + 1 : Nat) : Int) :=
    Track3.Refine.toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 nnt).toInt = (nnt : Int) := Track3.Refine.toInt_ofNat64 (by omega)
  have g1 : ((x + 1 : Nat) : Int) < nnt → x + 1 < nnt := fun h => by omega
  have g2 : ¬ ((x + 1 : Nat) : Int) < nnt → nnt ≤ x + 1 := fun h => by omega
  obtain ⟨Fw, hFw⟩ := w3_load hA.mem h3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hM.r9, hM.rax, e3]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r9, hM.rax, e3, show (0#32).toInt = (0 : Int) from rfl]
  refine ST2.gen_body _ _ (w3_store hA.mem h3 0) fun m1 hm1 => ?_
  sym => kstep 2; tactic =>
  rename_i a sa b st
  have hrax : a = BitVec.ofNat 64 (x + 1) := by
    simp only [a]; tsimp; rw [hM.rax]; exact Track3.Refine.ofNat64_add_one x
  have hcnd : (st.sf != st.of) = decide (((x + 1 : Nat) : Int) < nnt) := by
    simp only [st, b]
    rw [hrax, Track3.Refine.cond_l64]
    tsimp
    rw [hM.r12, e1, e2]
  clear_value a sa b st
  subst hrax
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : ((x + 1 : Nat) : Int) < nnt
  · simp only [decide_eq_true hlt, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK.out (g1 hlt) _ (ST2.at_mk hA rfl rfl rfl hm1)
      ⟨hM.rdi, hM.rcx, hM.r8, hM.r9, rfl, hM.r12⟩
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i cnt
    have hcnt : cnt = 1 := rfl
    clear_value cnt
    subst hcnt
    simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, Kraken.Effects.All]
    intro af
    rw [hM.rcx, ST2.ushr1 _ (by omega)]
    sym => kstep 4; tactic =>
    tsimp
    rw [hM.r9]
    exact hX.out (g2 hlt) _ (ST2.at_mk hA rfl rfl rfl hm1)
      ⟨hM.rdi, hM.rcx, hM.r8, hM.r9, (ST2.addr4 P.w3 (P.n / 2) (by omega)).trans rfl, hM.r12,
        ST2.xor0 _, ST2.m1, ST2.xor0 _⟩

/-- `.Lsc_Z` by induction on the rounds left. -/
private theorem ST2.z_loop (t : MachineData) (P : TP) (fr : Nat → Int) (hP : Fx P)
    (nnt : Nat) (hnnt : 2 * nnt ≤ P.n) :
    ∀ (k x : Nat) (s : St) (d : MachineData), nnt - x = k → x < nnt → At t P s fr d →
      MapZ P x nnt d →
      Eventually (step1 t3sProg.toExecutable)
        (fun st => st.pc = tA kC ∧ At t P { s with w3 := zero k x s.w3 } fr st.data ∧
          MapC P nnt 0 (-1) 0 st.data)
        ⟨d, tA kZ⟩ := by
  intro k
  induction k with
  | zero => intro x s d hk hx; omega
  | succ k ih =>
    intro x s d hk hx hA hM
    refine ST2.z_step t P s fr d hP hA x nnt hx hnnt hM
      (THide.mk fun hle d' hA' hM' => ?_) (THide.mk fun hlt d' hA' hM' => ?_)
    · obtain rfl : k = 0 := by omega
      exact .done _ ⟨rfl, hA', hM'⟩
    · exact ih (x + 1) { s with w3 := upd s.w3 x 0 } d' (by omega) hlt hA' hM'

/-- **Z**: `SegZ`. -/
theorem segZ_ok : SegZ := by
  intro t P s fr d x nnt hP hA hM hx hnnt
  exact ST2.z_loop t P fr hP nnt hnnt (nnt - x) x s d rfl hx hA hM

end

end Track3.SpTargetcell
