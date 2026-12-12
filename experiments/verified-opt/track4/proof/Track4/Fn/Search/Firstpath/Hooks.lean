import Track4.Fn.Search.Firstpath.Code

/-!
# `firstpathnode0`: `firsttc[level]`, the `usernodeproc` hook, the leaf test, the kill test

* `seg_hook` (index 89, `L403123`, to 383 or 114): `firsttc[level] = tc`; `usernodeproc` is
  `NULL` (`bssOf`), so the `je` at `0x403140` is taken and the hook call `*%r10` at `0x40316e`
  is not reached; then `numcells == n` sends the leaf to `L403590` (index 383).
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

/-- The low 32 bits of `r9`, sign-extended back, hold `tc`. -/
theorem r9_val {x : BitVec 64} {tc : Int} (h : x.setWidth 32 = BitVec.ofInt 32 tc)
    (h1 : -2147483648 ≤ tc) (h2 : tc < 2147483648) : (BitVec.ofNat 32 x.toNat).toInt = tc := by
  rw [BitVec.ofNat_toNat, h, BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

theorem lea4_val {x : BitVec 64} {level : Nat} (hx : x = BitVec.ofNat 64 level)
    (hl : level < 2 ^ 31) :
    0#64 + BitVec.ofInt 64 (x.toInt * 4) + BitVec.ofInt 64 (Int64.toInt 0) =
      BitVec.ofNat 64 (4 * level) := by
  subst hx
  rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 by decide, BitVec.add_zero, BitVec.zero_add,
    toInt_ofNat64 (by omega), show (level : Int) * 4 = ((4 * level : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

/-- `cmp` of two small numbers is zero exactly when they are equal. -/
theorem cmp_z32 {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) = decide (a = c) := by
  rw [cond_z32]
  refine decide_eq_decide.2 ⟨fun he => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

section H
attribute [local instance] chunk020_layout

theorem c20a91 : chunk020.toExecutable.addrOf 91 = 0x40312a := by decide
theorem c20a92 : chunk020.toExecutable.addrOf 92 = 0x403131 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`firsttc[level] = tc`, `usernodeproc`, `numcells == n`** (index 89 to 383 or 114). -/
theorem seg_hook (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level ncv : Nat) (tc : Int) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 level) (hl : level < n + 2)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofInt 32 tc)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (htc : -1 ≤ tc ∧ tc < n) (hnc : b .nc = ncv) (hncn : ncv ≤ n)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if ncv = n then 383 else 114) ∧
      t.data.regs.rsp.toBitVec = E.a ∧
      t.data.df = s.df ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12.toBitVec = BitVec.ofNat 64 (4 * level) ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      Body E b (NautyStatics S ctx { st with firsttc := st.firsttc.set! level tc } pre nsp chain ⋆
        Y) t.data)
      ⟨s, chunk020.toExecutable.addrOf 89⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hsi := (NautyStatics.open hm1).1
  have hnl := hS.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .firsttc
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .usernodeproc
  obtain ⟨F3, h3⟩ := statics_tc_load hm1 hl
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a91]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a92]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firsttc)
      (bssOf S n st nsp (chainHead chain) fr1 .firsttc))) = S.pTC := by
    rw [show nautyR.width .firsttc = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .usernodeproc)
      (bssOf S n st nsp (chainHead chain) fr2 .usernodeproc))) = 0#64 := by
    rw [show nautyR.width .usernodeproc = 8 from rfl, ofInt_bytes8]; rfl
  simp only [hv1, hv2]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by exact idx_addr' hrbp (by omega) (by decide))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have htc2 : tc < 2147483648 := by
    have h1 : ((n : Nat) : Int) ≤ 2147483648 := by
      have : n ≤ 2147483648 := by omega
      exact Int.ofNat_le.2 this
    exact Int.lt_of_lt_of_le htc.2 h1
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hsi1 : SInv { st with firsttc := st.firsttc.set! level tc } :=
    { hsi with
      firsttcRange := forall_set! (P := fun x : Int => -1 ≤ x ∧ x < (n : Int)) hsi.firsttcRange
        htc _
      firsttcSize := by simp only [Array.size_set!]; exact hsi.firsttcSize }
  have hm2 : dm1 =⋆ NautyStatics S ctx { st with firsttc := st.firsttc.set! level tc } pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA1]
    refine storeInt_val (v' := tc) (r9_val hr9 (by omega) htc2) ?_
    exact store_at (idx_addr' hrbp (by omega) (by decide)).symm (statics_tc_store hm1 hl tc hsi1)
  have hm3 : dm1 =⋆ (frameR E.a).At b ⋆ (Outer E ⋆
      (NautyStatics S ctx { st with firsttc := st.firsttc.set! level tc } pre nsp chain ⋆ Y)) :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨Fn', hfn⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm3 .nc⟩
  sym =>
  kstep 2
  tactic =>
  rename_i z1 af1
  have hz : z1 = 0#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', BitVec.and_self]
  clear_value z1; subst hz
  simp only [show (0#64 == BitVec.zero 64) = true by decide, ↓reduceIte]
  sym =>
  kstep 0
  kstep 2
  case h_mem => tactic =>
    exact sep_at hfn (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have e2 : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 n := by
    rw [← hrcx]; exact BitVec.ofNat_toNat _ _
  have hd1 : d1 = BitVec.ofNat 32 ncv - BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']
    rw [hnc, show FP.nc.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
      e2]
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
    exact .done _ ⟨rfl, hrsp, rfl, rfl, rfl, lea4_val hrbp (by omega), rfl, rfl, rfl, hrcx, hm3⟩
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨rfl, hrsp, rfl, rfl, rfl, lea4_val hrbp (by omega), rfl, rfl, rfl, hrcx, hm3⟩

end H

end Track4.Search.Firstpath
