import Track4.Sp.Fn.Search.Firstpath.LeafLib

/-!
# `firstpathnode0`'s leaf path: the first stores (index 383 to 398)

`seg_la`: `eqlev_first`, `allsamelevel`, `stats->maxlevel`, `gca_first := level`,
`firstcode[level + 1] = 0x7fff`, `firsttc[level + 1] = -1`, `r15d := getcanon`; `n > 0`
(`S.Ok`), so the `jle` at 397 to `L40392e` is not taken.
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

section A
attribute [local instance] chunk020_layout


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 383 to 398**: the first scalar stores and `n > 0`. -/
theorem seg_la (a : BitVec 64) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (B : NautyF → Int) (T : StatsF → Int) (lab fl cl fc cc tz : Nat → Int) (Y : Mem 64 → Prop)
    (level : Nat) (hl : level ≤ n) (hn : n < 2 ^ 30) (hn0 : 0 < n)
    (hBst : B .stats = ptr S.stats) (hBfc : B .firstcode = ptr S.pFC)
    (hBtc : B .firsttc = ptr S.pTC) (hBgc : B .getcanon = 1)
    (hrsp : s.regs.rsp.toBitVec = a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (4 * level))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hv08 : b .v08 = ((2 * level : Nat) : Int))
    (hm : s.dmem =⋆ LV S n B T lab fl cl fc cc tz ((frameR a).At b ⋆ Y)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 398 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r8.toBitVec = S.stats ∧ t.data.regs.rsi.toBitVec = S.pFC ∧
      t.data.regs.r15.toBitVec.setWidth 32 = 1#32 ∧
      t.data.dmem =⋆ LV S n (setF (setF (setF B .eqlevFirst (level : Int)) .allsamelevel
        (level : Int)) .gcaFirst (level : Int)) (setF T .maxlevel (level : Int)) lab fl cl
        (upd fc (level + 1) 32767) cc (upd tz (level + 1) (-1)) ((frameR a).At b ⋆ Y))
      ⟨s, chunk020.toExecutable.addrOf 383⟩ := by
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have hlv : ((BitVec.ofNat 32 level).toInt) = ((level : Nat) : Int) := toInt_ofNat32 (by omega)
  obtain ⟨F1, h1⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .stats⟩
  obtain ⟨F2, h2⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .firstcode⟩
  obtain ⟨F3, h3⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .eqlevFirst⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a385]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a386]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (B .stats))) =
      S.stats := by
    rw [show nautyR.width .stats = 8 from rfl, hBst, ofInt_bytes8]; exact ofInt_ptr _
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firstcode) (B .firstcode))) =
      S.pFC := by
    rw [show nautyR.width .firstcode = 8 from rfl, hBfc, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1, hv2]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a388]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ LV S n (setF B .eqlevFirst (level : Int)) T lab fl cl fc cc tz
      ((frameR a).At b ⋆ Y) := by
    rw [← hA1]
    refine storeInt_val (v' := ((level : Nat) : Int)) (by rw [e2, hlv]) ?_
    simp only [address_size, rip_addr, c20a388]
    exact store_at (by decide) (nautyR.store hm .eqlevFirst _)
  clear hA1
  have hm1' := hm1
  rw [lv_out] at hm1'
  obtain ⟨F4, h4⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm1' .v08⟩
  obtain ⟨F5, h5⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, nautyR.load hm1 .firsttc⟩
  obtain ⟨F6, h6⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, nautyR.load hm1 .allsamelevel⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h4 (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a390]
    exact sep_at h5 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FP.v08.width (b .v08))) =
      BitVec.ofNat 64 (2 * level) := by
    rw [show FP.v08.width = 8 from rfl, ofInt_bytes8, hv08, BitVec.ofInt_natCast]
  have hv4 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firsttc)
      (setF B .eqlevFirst (level : Int) .firsttc))) = S.pTC := by
    rw [show nautyR.width .firsttc = 8 from rfl, setF_ne _ _ (by decide), hBtc, ofInt_bytes8]
    exact ofInt_ptr _
  simp only [hv3, hv4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a391]
    exact sep_at h6 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 : dm2 =⋆ LV S n (setF (setF B .eqlevFirst (level : Int)) .allsamelevel (level : Int)) T
      lab fl cl fc cc tz ((frameR a).At b ⋆ Y) := by
    rw [← hA2]
    refine storeInt_val (v' := ((level : Nat) : Int)) (by rw [e2, hlv]) ?_
    simp only [address_size, rip_addr, c20a391]
    exact store_at (by decide) (nautyR.store hm1 .allsamelevel _)
  clear hA2
  have hm2' := hm2
  rw [lv_stats] at hm2'
  obtain ⟨F7, h7⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, (statsR S.stats).load hm2' .maxlevel⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h7 (by simp (config := { zetaDelta := true }) only [statsR, StatsF.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 : dm3 =⋆ LV S n (setF (setF B .eqlevFirst (level : Int)) .allsamelevel (level : Int))
      (setF T .maxlevel (level : Int)) lab fl cl fc cc tz ((frameR a).At b ⋆ Y) := by
    rw [← hA3, lv_stats]
    refine storeInt_val (v' := ((level : Nat) : Int)) (by rw [e2, hlv]) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [statsR, StatsF.off]; daddr)
      ((statsR S.stats).store hm2' .maxlevel _)
  clear hA3
  obtain ⟨F8, h8⟩ : ∃ F, dm3 =⋆ _ ⋆ F := ⟨_, nautyR.load hm3 .gcaFirst⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a393]
    exact sep_at h8 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt dm3 _ 4 _ = dm4
  have hm4 : dm4 =⋆ LV S n (setF (setF (setF B .eqlevFirst (level : Int)) .allsamelevel
      (level : Int)) .gcaFirst (level : Int)) (setF T .maxlevel (level : Int)) lab fl cl fc cc tz
      ((frameR a).At b ⋆ Y) := by
    rw [← hA4]
    refine storeInt_val (v' := ((level : Nat) : Int)) (by rw [e2, hlv]) ?_
    simp only [address_size, rip_addr, c20a393]
    exact store_at (by decide) (nautyR.store hm3 .gcaFirst _)
  clear hA4
  have hm4' := hm4
  rw [lv_fc] at hm4'
  obtain ⟨F9, h9⟩ := CellsAt.load hm4' (i := level + 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h9 (by simp (config := { zetaDelta := true }) only [cellAddr]; laddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA5 : Mem.storeInt dm4 _ 2 _ = dm5
  have hm5 : dm5 =⋆ LV S n (setF (setF (setF B .eqlevFirst (level : Int)) .allsamelevel
      (level : Int)) .gcaFirst (level : Int)) (setF T .maxlevel (level : Int)) lab fl cl
      (upd fc (level + 1) 32767) cc tz ((frameR a).At b ⋆ Y) := by
    rw [← hA5, lv_fc]
    refine storeInt_val (v' := 32767) (by decide) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [cellAddr]; laddr)
      (CellsAt.store hm4' (by omega) _)
  clear hA5
  obtain ⟨F10, h10⟩ : ∃ F, dm5 =⋆ _ ⋆ F := ⟨_, nautyR.load hm5 .getcanon⟩
  have hm5' := hm5
  rw [lv_tz] at hm5'
  obtain ⟨F11, h11⟩ := CellsAt.load hm5' (i := level + 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a395]
    exact sep_at h10 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv5 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .getcanon)
      (setF (setF (setF B .eqlevFirst (level : Int)) .allsamelevel (level : Int)) .gcaFirst
        (level : Int) .getcanon))) = 1#32 := by
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide), hBgc]
    decide
  simp only [hv5]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h11 (by simp (config := { zetaDelta := true }) only [cellAddr, hr12]; laddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA6 : Mem.storeInt dm5 _ 4 _ = dm6
  have hm6 : dm6 =⋆ LV S n (setF (setF (setF B .eqlevFirst (level : Int)) .allsamelevel
      (level : Int)) .gcaFirst (level : Int)) (setF T .maxlevel (level : Int)) lab fl cl
      (upd fc (level + 1) 32767) cc (upd tz (level + 1) (-1)) ((frameR a).At b ⋆ Y) := by
    rw [← hA6, lv_tz]
    refine storeInt_val (v' := -1) (by decide) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [cellAddr, hr12]; laddr)
      (CellsAt.store hm5' (by omega) _)
  clear hA6
  sym =>
  kstep 1
  tactic =>
  rename_i z _
  have e3 : BitVec.ofNat 32 (BitVec.ofNat 64 s.regs.rcx.toBitVec.toNat).toNat =
      BitVec.ofNat 32 n := by
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hrcx
  have hz : z = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [e3, BitVec.and_self, Nat.shiftRight_zero,
      Track4.Sp.Fn.ofNat_toNat_shr0']
  clear_value z; subst hz
  have h0 : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h0, hmsb, Bool.false_or, Bool.or_false, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_False']
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm6⟩

end A

end Track4.Sp.Search.Firstpath
