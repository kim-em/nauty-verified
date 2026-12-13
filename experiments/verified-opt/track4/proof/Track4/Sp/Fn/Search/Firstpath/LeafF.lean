import Track4.Sp.Fn.Search.Firstpath.LeafE

/-!
# `firstpathnode0`'s leaf path: the canon scalars (438 to 449)

`seg_lb`: `getcanon` is `1`, so the `je` at 440 to `L403910` is not taken; `gca_canon`,
`eqlev_canon`, `canonlevel := level`, `comp_canon`, `samerows := 0`; `rdi := canonlab`,
`rdx := canonlab - (lab + 4)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section B
attribute [local instance] chunk020_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 438 to 449**: the canon scalars; `getcanon = 1` rules out `L403910`. -/
theorem seg_lb (s : MachineData) {n : Nat} (S : SLoc)
    (B : NautyF → Int) (T : StatsF → Int) (lab fl cl fc cc tz : Nat → Int) (Y : Mem 64 → Prop)
    (level : Nat) (hl : level < 2 ^ 31) (hBcl : B .canonlab = ptr S.pCL)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = 1#32)
    (hr9 : s.regs.r9.toBitVec = S.lab + 4#64)
    (hm : s.dmem =⋆ LV S n B T lab fl cl fc cc tz Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 449 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rdi.toBitVec = S.pCL ∧ t.data.regs.rdx.toBitVec = S.pCL - (S.lab + 4#64) ∧
      t.data.dmem =⋆ LV S n (setF (setF (setF (setF (setF B .gcaCanon (level : Int)) .eqlevCanon
        (level : Int)) .canonlevel (level : Int)) .compCanon 0) .samerows 0) T lab fl cl fc cc tz Y)
      ⟨s, chunk020.toExecutable.addrOf 438⟩ := by
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have hlv : ((BitVec.ofNat 32 level).toInt) = ((level : Nat) : Int) := toInt_ofNat32 hl
  have e15 : BitVec.ofNat 32 (BitVec.ofNat 64 s.regs.r15.toBitVec.toNat).toNat = 1#32 := by
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hr15
  obtain ⟨F1, h1⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .canonlab⟩
  obtain ⟨F2, h2⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .gcaCanon⟩
  sym =>
  kstep 2
  tactic =>
  rename_i z _
  have hz : z = 1#32 := by
    simp (config := { zetaDelta := true }) only [e15, BitVec.and_self, Nat.shiftRight_zero,
      Track4.Sp.Fn.ofNat_toNat_shr0']
  clear_value z; subst hz
  simp only [show (1#32 == BitVec.zero 32) = false by decide, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_False']
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a442]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canonlab) (B .canonlab))) =
      S.pCL := by
    rw [show nautyR.width .canonlab = 8 from rfl, hBcl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a443]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ LV S n (setF B .gcaCanon (level : Int)) T lab fl cl fc cc tz Y := by
    rw [← hA1]
    refine storeInt_val (v' := ((level : Nat) : Int)) (by rw [e2, hlv]) ?_
    simp only [address_size, rip_addr, c20a443]
    exact store_at (by decide) (nautyR.store hm .gcaCanon _)
  clear hA1
  obtain ⟨F3, h3⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, nautyR.load hm1 .eqlevCanon⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a444]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 : dm2 =⋆ LV S n (setF (setF B .gcaCanon (level : Int)) .eqlevCanon (level : Int)) T
      lab fl cl fc cc tz Y := by
    rw [← hA2]
    refine storeInt_val (v' := ((level : Nat) : Int)) (by rw [e2, hlv]) ?_
    simp only [address_size, rip_addr, c20a444]
    exact store_at (by decide) (nautyR.store hm1 .eqlevCanon _)
  clear hA2
  obtain ⟨F4, h4⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, nautyR.load hm2 .canonlevel⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a446]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 : dm3 =⋆ LV S n (setF (setF (setF B .gcaCanon (level : Int)) .eqlevCanon (level : Int))
      .canonlevel (level : Int)) T lab fl cl fc cc tz Y := by
    rw [← hA3]
    refine storeInt_val (v' := ((level : Nat) : Int)) (by rw [e2, hlv]) ?_
    simp only [address_size, rip_addr, c20a446]
    exact store_at (by decide) (nautyR.store hm2 .canonlevel _)
  clear hA3
  obtain ⟨F5, h5⟩ : ∃ F, dm3 =⋆ _ ⋆ F := ⟨_, nautyR.load hm3 .compCanon⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a447]
    exact sep_at h5 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt dm3 _ 4 _ = dm4
  have hm4 : dm4 =⋆ LV S n (setF (setF (setF (setF B .gcaCanon (level : Int)) .eqlevCanon
      (level : Int)) .canonlevel (level : Int)) .compCanon 0) T lab fl cl fc cc tz Y := by
    rw [← hA4]
    refine storeInt_val (v' := 0) (by decide) ?_
    simp only [address_size, rip_addr, c20a447]
    exact store_at (by decide) (nautyR.store hm3 .compCanon _)
  clear hA4
  obtain ⟨F6, h6⟩ : ∃ F, dm4 =⋆ _ ⋆ F := ⟨_, nautyR.load hm4 .samerows⟩
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hx : x = S.pCL - (S.lab + 4#64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, hr9]
  clear_value x; subst hx
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a449]
    exact sep_at h6 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA5 : Mem.storeInt dm4 _ 4 _ = dm5
  have hm5 : dm5 =⋆ LV S n (setF (setF (setF (setF (setF B .gcaCanon (level : Int)) .eqlevCanon
      (level : Int)) .canonlevel (level : Int)) .compCanon 0) .samerows 0) T lab fl cl fc cc tz Y := by
    rw [← hA5]
    refine storeInt_val (v' := 0) (by decide) ?_
    simp only [address_size, rip_addr, c20a449]
    exact store_at (by decide) (nautyR.store hm4 .samerows _)
  clear hA5
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm5⟩

end B

end Track4.Sp.Search.Firstpath
