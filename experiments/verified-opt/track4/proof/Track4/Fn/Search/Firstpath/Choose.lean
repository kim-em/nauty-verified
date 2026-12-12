import Track4.Fn.Search.Firstpath.Hooks

/-!
# `firstpathnode0`: `tc = -1` and the `numcells == n` test (index 58 to 89 or 64)

* `seg_c0` (index 58, `L40309d`): `tc := -1`, `ecx = n`, `r9d = -1`; when `numcells == n` the
  `je` at `0x4030b5` goes to `L403123` (index 89), else on to the `maketargetcell` call (64).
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

/-- `ecx` after `mov n,%ecx`. -/
theorem rcx_n32 {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofNat 32 ({ toBitVec := BitVec.setWidth 64 (BitVec.ofInt 32 (n : Int)) } : UInt64).toNat =
      BitVec.ofNat 32 n := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [UInt64.toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem rcx_n32' {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (n : Int))) = BitVec.ofNat 32 n := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

section C0
attribute [local instance] chunk020_layout

theorem c20a61 : chunk020.toExecutable.addrOf 61 = 0x4030ab := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`tc = -1`, `numcells == n`** (index 58 to 89 or 64). -/
theorem seg_c0 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (ncv : Nat) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hnc : b .nc = ncv) (hncn : ncv ≤ n)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if ncv = n then 89 else 64) ∧
      t.data.regs.rsp.toBitVec = E.a ∧
      t.data.df = s.df ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      Body E (setF b .tc (-1)) (NautyStatics S ctx st pre nsp chain ⋆ Y) t.data)
      ⟨s, chunk020.toExecutable.addrOf 58⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hnl := hS.nlt
  obtain ⟨Ft, hft⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .tc⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hft (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm2 : dm1 =⋆ (frameR E.a).At (setF b .tc (-1)) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA1]
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm0 .tc _)
  have hm3 : dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At (setF b .tc (-1)) ⋆ Outer E)) := fp_conv (by ac_rfl) hm2
  obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm3 .n
  obtain ⟨Fn', hfn⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm2 .nc⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a61]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv4 : Int.ofBytes (Int.toBytes (nautyR.width .n)
      (bssOf S n st nsp (chainHead chain) fr4 .n)) = (n : Int) := by
    rw [show bssOf S n st nsp (chainHead chain) fr4 .n = (n : Int) from rfl,
      show nautyR.width .n = 4 from rfl, ofBytes_toBytes, Int.take,
      Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [hv4]
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hfn (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have hd1 : d1 = BitVec.ofNat 32 ncv - BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']
    rw [setF_ne _ _ (by decide), hnc, show FP.nc.width = 4 from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, rcx_n32 (by omega)]
  clear_value d1
  subst hd1
  have hnl' : ncv < 2 ^ 32 ∧ n < 2 ^ 32 := ⟨by omega, by omega⟩
  have hdec := cmp_z32 hnl'.1 hnl'.2
  sym =>
  kstep 1
  tactic =>
  simp only [hdec]
  by_cases hn : ncv = n
  · simp only [hn, decide_true, ↓reduceIte]
    exact .done _ ⟨rfl, hrsp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rcx_n32' (by omega), hm2⟩
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨rfl, hrsp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rcx_n32' (by omega), hm2⟩
