import Track4.Fn.Search.Firstpath.Choose

/-!
# `firstpathnode0`: the `maketargetcell` call (index 64 to its entry)

`seg_c1`: the eight 8-byte cells of the call area at `E.a - 64` (from the bottom: `&tc`,
`tc_level`, `digraph`, `hint = -1`, `targetcell`, `m`, `n`, a pad), `r9 = &tcellsize`,
`r8 = tcell`, and the call (return address at `E.a - 72`, `maketargetcell` reserving 312 bytes).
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

/-- The stack below the frame at the `maketargetcell` call, its 64-byte argument area first. -/
def DW64 (E : Env) (b : FP → Int) (Y : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 8 (E.a - BitVec.ofNat 64 72) ⋆ (Reserve 312 (E.a - BitVec.ofNat 64 72) ⋆
    ((frameR E.a).At b ⋆ (Low E 64 312 ⋆ Y)))

theorem body_area64 (E : Env) (b : FP → Int) (h : 520 ≤ E.D) (hD : E.D < 2 ^ 64)
    {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
    {chain : List TcNode} {Y : Mem 64 → Prop} {s : MachineData}
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    ∃ vs, s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs 8 ⋆ DW64 E b Y) := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [body_call E 64 312 (by omega) hD] at hm0
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm0
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h2
  obtain ⟨m5, m6, hu'', hd'', h5, h6⟩ := h4
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (E.a - BitVec.ofNat 64 64) 8 m5 (by decide) h5
  refine ⟨vs, ?_⟩
  have h' : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 (64 + 8)) ⋆
      (Reserve 312 (E.a - BitVec.ofNat 64 (64 + 8)) ⋆
        (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs 8 ⋆ ((frameR E.a).At b ⋆
          (Low E 64 312 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))))) :=
    ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', hvs, h6⟩
  refine fp_conv ?_ h'
  unfold DW64; ac_rfl

section C1
attribute [local instance] chunk020_layout

theorem c20a65 : chunk020.toExecutable.addrOf 65 = 0x4030bd := by decide
theorem c20a70 : chunk020.toExecutable.addrOf 70 = 0x4030cf := by decide
theorem c20a73 : chunk020.toExecutable.addrOf 73 = 0x4030d8 := by decide
theorem c20a74 : chunk020.toExecutable.addrOf 74 = 0x4030de := by decide
theorem c20a77 : chunk020.toExecutable.addrOf 77 = 0x4030e7 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `maketargetcell` call** (index 64 to `maketargetcell`'s entry). -/
theorem seg_c1 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (vs : Nat → Int)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs 8 ⋆ DW64 E b Y)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 83 + 12066 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 72 ∧
      t.data.regs.rdi.toBitVec = S.g ∧ t.data.regs.rsi = s.regs.r13 ∧
      t.data.regs.rdx = s.regs.r14 ∧
      t.data.regs.rcx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat) ∧
      t.data.regs.r8 = s.regs.r15 ∧ t.data.regs.r9.toBitVec = E.a + 64#64 ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      ∃ vs' : Nat → Int, vs' 7 = vs 7 ∧
        BitVec.ofInt 64 (vs' 0) = E.a + 68#64 ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 100 ∧ vs' 1 = c.toInt) ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ vs' 2 = c.toInt) ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 (-1) ∧ vs' 3 = c.toInt) ∧
        BitVec.ofInt 64 (vs' 4) = BitVec.ofInt 64 targetcellA ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ vs' 5 = c.toInt) ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs' 6 = c.toInt) ∧
        (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 83) (E.a - BitVec.ofNat 64 72) ⋆
          (NautyStatics S ctx st pre nsp chain ⋆
            (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs' 8 ⋆ (Reserve 312 (E.a - BitVec.ofNat 64 72) ⋆
              ((frameR E.a).At b ⋆ (Low E 64 312 ⋆ Y)))))))
      ⟨s, chunk020.toExecutable.addrOf 64⟩ := by
  obtain ⟨_, _, hlm⟩ := NautyStatics.load hm1 .m
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a65]
    exact sep_at hlm (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i rsp1 _
  have hr1 : rsp1 = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', hrsp]; try rfl
  clear_value rsp1; subst hr1
  obtain ⟨_, gs6⟩ : ∃ G, s.dmem =⋆ Eq ((Int.toBytes 8 (vs 6)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 6)) ⋆ G := by
    have h' := hm1; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 6 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs6
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm2
  obtain ⟨v6, hm2, hv6⟩ : ∃ v, (dm2 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd vs 6 v) 8 ⋆ DW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm1 (by decide) _, ⟨s.regs.rcx.toBitVec, by rw [hrcx, BitVec.ofInt_natCast], by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩⟩
  clear hA gs6 hm1
  obtain ⟨frg, _, hlg⟩ := NautyStatics.load hm2 .g
  obtain ⟨_, gs5⟩ : ∃ G, dm2 =⋆ Eq ((Int.toBytes 8 ((upd vs 6 v6) 5)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 5)) ⋆ G := by
    have h' := hm2; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a70]
    exact sep_at hlg (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hvg : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .g)
      (bssOf S n st nsp (chainHead chain) frg .g))) = S.g := by
    rw [show nautyR.width .g = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hvg]
  sym =>
  kstep 2
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 5 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs5
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm2 _ 8 _ = dm3
  obtain ⟨v5, hm3, hv5⟩ : ∃ v, (dm3 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd vs 6 v6) 5 v) 8 ⋆ DW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm2 (by decide) _, push32 _ _ rfl⟩
  clear hA gs5 hm2
  obtain ⟨_, _, hld⟩ := NautyStatics.load hm3 .digraph
  obtain ⟨_, _, hlt⟩ := NautyStatics.load hm3 .dTargetcell
  obtain ⟨_, gs4⟩ : ∃ G, dm3 =⋆ Eq ((Int.toBytes 8 ((upd (upd vs 6 v6) 5 v5) 4)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 4)) ⋆ G := by
    have h' := hm3; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a73]
    exact sep_at hld (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a74]
    exact sep_at hlt (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 4 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs4
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm3 _ 8 _ = dm4
  obtain ⟨v4, hm4, hv4⟩ : ∃ v, (dm4 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd vs 6 v6) 5 v5) 4 v) 8 ⋆ DW64 E b Y)) ∧
      BitVec.ofInt 64 v = BitVec.ofInt 64 targetcellA :=
    ⟨_, by rw [← hA]; exact area_store hm3 (by decide) _, by simp only [BitVec.ofInt_toInt, show nautyR.width .dTargetcell = 8 from rfl, ofInt_bytes8]; rfl⟩
  clear hA gs4 hm3
  obtain ⟨_, gs3⟩ : ∃ G, dm4 =⋆ Eq ((Int.toBytes 8 ((upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 3)) ⋆ G := by
    have h' := hm4; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 3 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs3
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm4 _ 8 _ = dm5
  obtain ⟨v3, hm5, hv3⟩ : ∃ v, (dm5 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v) 8 ⋆ DW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 (-1) ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm4 (by decide) _, ⟨BitVec.ofInt 64 (-1), by decide, by decide⟩⟩
  clear hA gs3 hm4
  obtain ⟨_, gs2⟩ : ∃ G, dm5 =⋆ Eq ((Int.toBytes 8 ((upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 2)) ⋆ G := by
    have h' := hm5; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 2 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs2
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm5 _ 8 _ = dm6
  obtain ⟨v2, hm6, hv2⟩ : ∃ v, (dm6 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2 v) 8 ⋆ DW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm5 (by decide) _, push32 _ _ rfl⟩
  clear hA gs2 hm5
  obtain ⟨_, _, hll⟩ := NautyStatics.load hm6 .tcLevel
  obtain ⟨_, gs1⟩ : ∃ G, dm6 =⋆ Eq ((Int.toBytes 8 ((upd (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2 v2) 1)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 1)) ⋆ G := by
    have h' := hm6; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a77]
    exact sep_at hll (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 1 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs1
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm6 _ 8 _ = dm7
  obtain ⟨v1, hm7, hv1⟩ : ∃ v, (dm7 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2 v2) 1 v) 8 ⋆ DW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 100 ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm6 (by decide) _, push32 _ _ rfl⟩
  clear hA gs1 hm6
  obtain ⟨_, gs0⟩ : ∃ G, dm7 =⋆ Eq ((Int.toBytes 8 ((upd (upd (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2 v2) 1 v1) 0)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 0)) ⋆ G := by
    have h' := hm7; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 2
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 0 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs0
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm7 _ 8 _ = dm8
  obtain ⟨v0, hm8, hv0⟩ : ∃ v, (dm8 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2 v2) 1 v1) 0 v) 8 ⋆ DW64 E b Y)) ∧
      BitVec.ofInt 64 v = E.a + 68#64 :=
    ⟨_, by rw [← hA]; exact area_store hm7 (by decide) _, by
      simp only [address_size, Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, cellAddr]
      daddr⟩
  clear hA gs0 hm7
  -- `mov %r14,%rdx; lea 0x80(%rsp),%r9; call maketargetcell`
  have hR : dm8 =⋆ Owned 8 (E.a - BitVec.ofNat 64 72) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2 v2) 1 v1) 0 v0) 8 ⋆
        (Reserve 312 (E.a - BitVec.ofNat 64 72) ⋆ ((frameR E.a).At b ⋆ (Low E 64 312 ⋆ Y))))) :=
    fp_conv (by unfold DW64; ac_rfl) hm8
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 3
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 72 := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', cellAddr]; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 72 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', cellAddr]; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (upd (upd (upd (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3) 2 v2) 1 v1) 0 v0), by simp [upd], by simpa [upd] using hv0, by simpa [upd] using hv1,
    by simpa [upd] using hv2, by simpa [upd] using hv3, by simpa [upd] using hv4,
    by simpa [upd] using hv5, by simpa [upd] using hv6, Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩
  simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
    BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, cellAddr]
  daddr

end C1

end Track4.Search.Firstpath
