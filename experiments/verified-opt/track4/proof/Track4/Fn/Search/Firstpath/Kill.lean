import Track4.Fn.Search.Firstpath.Hooks

/-!
# `firstpathnode0`: the kill test (index 114 to 295 or 120)

`seg_kill`: `nauty_kill_request` is `0` (`bssOf .killRequest`), so the `jne` at `0x403191` (to
the kill return at `0x4039be`) is not taken; the `kill` slot `:= 0`; then
`noncheaplevel ≥ level` goes to the `cheapautom` call (index 295), else to `L4031a3` (120).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section K
attribute [local instance] chunk020_layout

theorem c20a115 : chunk020.toExecutable.addrOf 115 = 0x40318b := by decide
theorem c20a119 : chunk020.toExecutable.addrOf 119 = 0x40319d := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The kill test and the `noncheaplevel` test** (index 114 to 295 or 120): `nauty_kill_request`
is `0`, so the `jne` at `0x403191` (to the kill return `0x4039be`) is not taken. -/
theorem seg_kill (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level : Nat) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hl : level < 2 ^ 31)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if level ≤ st.noncheaplevel then 295 else 120) ∧
      t.data.regs.rsp.toBitVec = E.a ∧
      t.data.df = s.df ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.regs.rcx = s.regs.rcx ∧
      Body E (setF b .kill 0) (NautyStatics S ctx st pre nsp chain ⋆ Y) t.data)
      ⟨s, chunk020.toExecutable.addrOf 114⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hsi := (NautyStatics.open hm1).1
  have hnc := hsi.scalars.2.2.1
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .killRequest
  obtain ⟨Fk, hfk⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .kill⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a115]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfk (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hk0 : Int.toBytes (nautyR.width .killRequest)
      (bssOf S n st nsp (chainHead chain) fr1 .killRequest) = Int.toBytes 4 0 := rfl
  simp only [hk0]
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm2 : dm1 =⋆ (frameR E.a).At (setF b .kill 0) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA1]
    refine storeInt_val (v' := 0) (by decide) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm0 .kill _)
  have hm3 : dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At (setF b .kill 0) ⋆
      Outer E)) := fp_conv (by ac_rfl) hm2
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm3 .noncheaplevel
  sym =>
  kstep 2
  tactic =>
  rename_i z1 af1
  have hz : z1 = 0#32 := by
    simp (config := { zetaDelta := true }) only
    decide
  clear_value z1; subst hz
  simp only [show (!(0#32 == BitVec.zero 32)) = false by decide, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a119]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have hd1 : d1 = BitVec.ofNat 32 st.noncheaplevel - BitVec.ofNat 32 level := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']
    rw [show nautyR.width .noncheaplevel = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .noncheaplevel = (st.noncheaplevel : Int) from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, e2]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) := toInt_ofNat32 hl
  have hnv : (BitVec.ofNat 32 st.noncheaplevel).toInt = (st.noncheaplevel : Int) :=
    toInt_ofNat32 hnc
  have hm4 : dm1 =⋆ (frameR E.a).At (setF b .kill 0) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm2
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hge : (sf.sf == sf.of) = decide ((level : Int) ≤ (st.noncheaplevel : Int)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [show nautyR.width .noncheaplevel = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .noncheaplevel = (st.noncheaplevel : Int) from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, e2, cond_ge32, hlv, hnv]
  clear_value fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : level ≤ st.noncheaplevel
  · have hc' : decide ((level : Int) ≤ (st.noncheaplevel : Int)) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [hc'] at hge
    simp only [hge, ↓reduceIte]
    exact .done _ ⟨by rw [if_pos hc], hrsp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm4⟩
  · have hc' : decide ((level : Int) ≤ (st.noncheaplevel : Int)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hc'] at hge
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨by rw [if_neg hc], hrsp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm4⟩

end K

end Track4.Search.Firstpath
