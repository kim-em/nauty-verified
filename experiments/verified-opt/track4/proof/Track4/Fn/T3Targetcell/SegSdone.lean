import Track4.Fn.T3Targetcell.SegHLib

/-!
# `t3_targetcell`: `.Ltc_S_done` and `.Ltc_Iinit` (`SegSdone'`) (agent KA)

`SegSdone` as stated in `Segs.lean` is false: it has no bound on `nnt`, and the code tests the
64-bit register `rbp = nnt mod 2^64` (for `nnt = 2^64` it takes the `nnt = 0` exit) and stores
`rbp` into `T_NNT` (`FrNnt.cnt` needs `nnt < 2^63`). `SegSdone'` adds `nnt ≤ P.n`, which
`SegS'` (`SegS.lean`) provides in its post.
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

/-- `SegSdone` with the hypothesis `nnt ≤ P.n`. -/
def SegSdone' [WellFormedLayout t3tcProg] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i nnt : Nat),
    Fx P → At t P s fr d → MapS P i nnt d → nnt ≤ P.n →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (nnt = 0 ∧ st.pc = tA kRet ∧ At t P s fr st.data ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 P.n) ∨
        (nnt ≠ 0 ∧ st.pc = tA kI ∧ ∃ fr', At t P s fr' st.data ∧ FrNnt P fr' nnt ∧
          MapI P 0 nnt st.data))
      ⟨d, tA kSdone⟩

theorem KA.FrFix.setF_nnt {t : MachineData} {P : TP} {fr : SF → Int} (h : FrFix t P fr)
    (v : Int) : FrFix t P (setF fr .nnt v) := by
  constructor <;> simp [setF, h.g, h.m, h.lev, h.lab, h.ptn, h.wp, h.ws, h.r15, h.r14, h.r13,
    h.r12, h.rbp, h.rbx]

theorem KA.FrFix.setF_wpc {t : MachineData} {P : TP} {fr : SF → Int} (h : FrFix t P fr)
    (v : Int) : FrFix t P (setF fr .wpc v) := by
  constructor <;> simp [setF, h.g, h.m, h.lev, h.lab, h.ptn, h.wp, h.ws, h.r15, h.r14, h.r13,
    h.r12, h.rbp, h.rbx]

section
variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 2000000 in
/-- **`.Ltc_S_done`**: `SegSdone'`. -/
theorem segSdone'_ok : SegSdone' := by
  intro t P s fr d i nnt hP hA hM hnn
  have hn := hP.nlt
  have hz : (BitVec.ofNat 64 nnt == BitVec.zero 64) = decide (nnt = 0) := by
    rw [Track3.Refine.zero_iff64, Track3.Refine.toInt_ofNat64 (by omega)]
    exact decide_eq_decide.2 (by omega)
  sym => kstep 1; tactic =>
  rename_i a _
  refine gen_status _ _ fun st hst => ?_
  have hzf : st.zf = decide (nnt = 0) := by
    rw [← hst]; simp only [a]; tsimp; rw [hM.rbp, BitVec.and_self]; exact hz
  clear_value a
  sym => kstep 1; tactic =>
  simp only [hzf]
  by_cases h0 : nnt = 0
  · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    exact .done _ (Or.inl ⟨h0, rfl, hA.ka_congr rfl rfl rfl rfl, hM.r9⟩)
  simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
  have hm := hA.mem
  have hn63 : nnt < 2 ^ 63 := by omega
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .nnt) ?_
    tsimp; exact slot_eq hA.rsp .nnt rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store' hm hA.rsp .nnt (k := 48) rfl _) fun m1 hm1 => ?_
  sym =>
  kstep 1
  tactic =>
  tsimp
  rw [hM.r14, hM.rbp, Track3.Refine.idx_addrK 4 _ hn63]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .wpc) ?_
    tsimp; exact slot_eq hA.rsp .wpc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  refine gen_body _ _ (fr_store' hm1 hA.rsp .wpc (k := 64) rfl _) fun m2 hm2 => ?_
  sym =>
  kstep 1
  tactic =>
  rename_i vx _
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  refine .done _ (Or.inr ⟨h0, rfl, _, ⟨hA.rsp, hA.df, hA.rom, hm2,
    KA.FrFix.setF_wpc (KA.FrFix.setF_nnt hA.fix _) _⟩, ⟨?_, ?_⟩, ⟨?_, hM.rbp, rfl, hM.r12, hM.r14, hM.r15⟩⟩)
  · simp [setF, hM.rbp, Track3.Refine.toInt_ofNat64 hn63]
  · simp [setF, hM.r14]
  · simp

end

end Track3.Targetcell
