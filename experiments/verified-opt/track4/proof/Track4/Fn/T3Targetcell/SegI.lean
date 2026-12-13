import Track4.Fn.T3Targetcell.SegHLib

/-!
# `t3_targetcell`: I (`bucket[i] = 0; workperm[nnt+i] = lab[workperm[i]]`, `SegI`) (agent KA)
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

/-- `MapI` with a new `rax`. -/
theorem MapI.ka_rax {P : TP} {i nnt i' : Nat} {d d' : MachineData}
    (h : MapI P i nnt d) (h1 : d'.regs.rbp = d.regs.rbp) (h2 : d'.regs.r11 = d.regs.r11)
    (h3 : d'.regs.r12 = d.regs.r12) (h4 : d'.regs.r14 = d.regs.r14)
    (h5 : d'.regs.r15 = d.regs.r15) (hax : d'.regs.rax.toBitVec = BitVec.ofNat 64 i') :
    MapI P i' nnt d' :=
  ⟨hax, h1 ▸ h.rbp, h2 ▸ h.r11, h3 ▸ h.r12, h4 ▸ h.r14, h5 ▸ h.r15⟩

/-- One step of `init`. -/
private def iStep (P : TP) (nnt i : Nat) (s : St) : St :=
  { s with bucket := upd s.bucket i 0,
           workperm := upd s.workperm (nnt + i) (P.lab (s.workperm i).toNat) }

section
variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 2000000 in
/-- `.Ltc_I` at `i ≤ nnt`. -/
private theorem i_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (hP : Fx P) (hA : At t P s fr d) (i nnt : Nat) (hi : i ≤ nnt)
    (h2 : 2 * nnt ≤ P.n) (hwp : ∀ v < nnt, 0 ≤ s.workperm v ∧ s.workperm v < P.n)
    (hM : MapI P i nnt d)
    (hX : THide (i = nnt → ∀ d' : MachineData, At t P s fr d' → MapR P 1 d' →
      Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kR⟩))
    (hK : THide (i < nnt → ∀ d' : MachineData, At t P (iStep P nnt i s) fr d' →
      MapI P (i + 1) nnt d' → Eventually (step1 t3tcProg.toExecutable) Q ⟨d', tA kI⟩)) :
    Eventually (step1 t3tcProg.toExecutable) Q ⟨d, tA kI⟩ := by
  have hn := hP.nlt
  have e1 : (BitVec.ofNat 64 i).toInt = i := Track3.Refine.toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 nnt).toInt = nnt := Track3.Refine.toInt_ofNat64 (by omega)
  have g1 : (nnt : Int) ≤ i → i = nnt := fun h => by omega
  have g2 : ¬ (nnt : Int) ≤ i → i < nnt := fun h => by omega
  have hW : i < nnt → (s.workperm i).toNat < P.n ∧
      BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (s.workperm i)))) =
        BitVec.ofNat 64 (s.workperm i).toNat ∧
      (BitVec.ofInt 32 (P.lab (s.workperm i).toNat)).toInt = P.lab (s.workperm i).toNat := by
    intro h
    have hwi := hwp i h
    have hwn : (s.workperm i).toNat < P.n := by omega
    refine ⟨hwn, ?_, ?_⟩
    · rw [ofInt_ofBytes_toBytes 32 4 rfl]
      apply BitVec.eq_of_toInt_eq
      rw [Track3.Refine.toInt_sx32 (by omega) (by omega), Track3.Refine.toInt_ofNat64 (by omega)]
      omega
    · have := hP.lab _ hwn
      exact Track3.Refine.toInt_ofInt32 (by omega) (by omega)
  have hni : nnt + i < P.n → P.pW + BitVec.ofNat 64 (4 * nnt) +
      BitVec.ofInt 64 ((BitVec.ofNat 64 i).toInt * ((4 : Nat) : Int)) = cellAddr 4 P.pW (nnt + i) := by
    intro h
    rw [Track3.Refine.idx_addrK 4 _ (by omega), cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.mul_add]
  sym => kstep 1; tactic =>
  rename_i a st
  have hcnd : (st.sf == st.of) = decide ((nnt : Int) ≤ i) := by
    simp only [st, a]
    rw [Track3.Refine.cond_ge64]
    tsimp
    rw [hM.rax, hM.rbp, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : (nnt : Int) ≤ i
  · simp only [decide_eq_true hge, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine hX.out (g1 hge) _ (hA.ka_congr rfl rfl rfl rfl) ⟨?_, hM.r15⟩
    tsimp
  simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
  have hlt := g2 hge
  have hm := hA.mem
  have hi63 : i < 2 ^ 63 := by omega
  have hin2 : i < P.n + 2 := by omega
  have hin : i < P.n := by omega
  obtain ⟨Fb, hFb⟩ := bucket_load hm hin2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hM.r15, hM.rax, Track3.Refine.idx_addrK 4 _ hi63, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r15, hM.rax, Track3.Refine.idx_addrK 4 _ hi63, show (0#32).toInt = 0 from rfl]
  refine gen_body _ _ (bucket_store hm hin2 0) fun m1 hm1 => ?_
  have hwn : (s.workperm i).toNat < P.n := (hW hlt).1
  obtain ⟨Fw, hFw⟩ := wp_load hm1 hin
  have hsx := (hW hlt).2.1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hM.r14, hM.rax, Track3.Refine.idx_addrK 4 _ hi63]
    rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hsx]
  obtain ⟨Fl, hFl⟩ := lab_load hm1 hwn
  have hx63 : (s.workperm i).toNat < 2 ^ 63 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hM.r12, Track3.Refine.idx_addrK 4 _ hx63]
    rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl]
  have hnin : nnt + i < P.n := by omega
  obtain ⟨Fw2, hFw2⟩ := wp_load hm1 hnin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw2 ?_
    tsimp
    rw [hM.r11, hM.rax, hni hnin]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hM.r11, hM.rax, hni hnin, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    (hW hlt).2.2]
  refine gen_body _ _ (wp_store hm1 hnin (P.lab (s.workperm i).toNat)) fun m2 hm2 => ?_
  sym => kstep 2; tactic =>
  refine hK.out hlt _ ⟨hA.rsp, hA.df, hA.rom, hm2, hA.fix⟩
    (hM.ka_rax rfl rfl rfl rfl rfl ?_)
  tsimp
  rw [hM.rax]; exact Track3.Refine.ofNat64_add_one i

/-- **I**'s loop by induction on `init`'s fuel. -/
private theorem i_loop (t : MachineData) (P : TP) (fr : SF → Int) (hP : Fx P) (nnt : Nat)
    (h2 : 2 * nnt ≤ P.n) : ∀ (k i : Nat) (s : St) (d : MachineData), At t P s fr d →
      MapI P i nnt d → i ≤ nnt → (∀ v < nnt, 0 ≤ s.workperm v ∧ s.workperm v < P.n) →
      nnt - i ≤ k →
      Eventually (step1 t3tcProg.toExecutable)
        (fun st => st.pc = tA kR ∧ At t P (init P.par nnt k i s) fr st.data ∧ MapR P 1 st.data)
        ⟨d, tA kI⟩ := by
  intro k
  induction k with
  | zero =>
    intro i s d hA hM hi hwp hk
    refine i_step t P s fr d hP hA i nnt hi h2 hwp hM (THide.mk fun _ d' hA' hR' => ?_)
      (THide.mk fun h _ _ _ => by omega)
    exact .done _ ⟨rfl, hA', hR'⟩
  | succ k ih =>
    intro i s d hA hM hi hwp hk
    refine i_step t P s fr d hP hA i nnt hi h2 hwp hM (THide.mk fun hin d' hA' hR' => ?_)
      (THide.mk fun hlt d' hA' hM' => ?_)
    · rw [init, if_neg (by omega)]
      exact .done _ ⟨rfl, hA', hR'⟩
    · rw [init, if_pos hlt]
      refine ih (i + 1) (iStep P nnt i s) d' hA' hM' (by omega) (fun v hv => ?_) (by omega)
      have : (iStep P nnt i s).workperm v = s.workperm v := by
        simp only [iStep, upd]; rw [if_neg (by omega)]
      rw [this]; exact hwp v hv

/-- **I**: `SegI`. -/
theorem segI_ok : SegI := by
  intro t P s fr d k i nnt hP hA _ hM hi h2 hwp hk
  exact i_loop t P fr hP nnt h2 k i s d hA hM hi hwp hk

end

end Track3.Targetcell
