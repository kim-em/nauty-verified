import Track4.Sp.Fn.Search.Firstpath.Call
import Track4.Sp.Fn.Search.Firstpath.RetPure

/-!
# `firstpathnode0`: after the child returns (index 187 to 190, 337 to 343)

* `seg_or` (187 to 190, after `othernode0`): `childcount++` (the `kill` slot), `r11 = bit`,
  `r9` = the fixed-point word's offset (slots `s30`, `s28`).
* `seg_fr` (337 to 343, then 190, after `firstpathnode0`): `gca_first = level`,
  `childcount = 1`, `stabvertex = tv1` (HexGraphIso's `afterChildFirst level tv1`), and the
  same two reloads.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)
open NautyVerified.Spec (SetRep bitAt)

section R0
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 187 to 190** (after `othernode0`): `childcount++`, `r11 = s30`, `r9 = s28`. -/
theorem seg_or (E : Env) (b : FP → Int) (s : MachineData) (X : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 190 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r11.toBitVec = BitVec.ofInt 64 (b .s30) ∧
      t.data.regs.r9.toBitVec = BitVec.ofInt 64 (b .s28) ∧
      ∃ v, t.data.dmem =⋆ (frameR E.a).At (setF b .kill v) ⋆ (Outer E ⋆ X))
      ⟨s, chunk020.toExecutable.addrOf 187⟩ := by
  obtain ⟨Fk, hfk⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm .kill⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfk (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at hfk (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  obtain ⟨v, hm1⟩ : ∃ v, dm1 =⋆ (frameR E.a).At (setF b .kill v) ⋆ (Outer E ⋆ X) := by
    rw [← hA1]
    exact ⟨_, store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm .kill _)⟩
  obtain ⟨F3, hf3⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm1 .s30⟩
  obtain ⟨F4, hf4⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm1 .s28⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf3 (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf4 (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, v, hm1⟩
  · dsimp only
    rw [show FP.s30.width = 8 from rfl, ofInt_bytes8, setF_ne _ _ (by decide)]
  · dsimp only
    rw [show FP.s28.width = 8 from rfl, ofInt_bytes8, setF_ne _ _ (by decide)]

theorem c20a339 : chunk020.toExecutable.addrOf 339 = 0x403517 := by decide
theorem c20a342 : chunk020.toExecutable.addrOf 342 = 0x40352a := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 337 to 343, then 190** (after `firstpathnode0`): `gca_first = level`,
`childcount = 1`, `stabvertex = tv1`, `r11 = s30`, `r9 = s28`. -/
theorem seg_fr (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level tv1 : Nat) (hl : level < 2 ^ 31) (htv1 : tv1 < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hb8 : b .v08 = tv1)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 190 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r11.toBitVec = BitVec.ofInt 64 (b .s30) ∧
      t.data.regs.r9.toBitVec = BitVec.ofInt 64 (b .s28) ∧
      t.data.dmem =⋆ (frameR E.a).At (setF b .kill 1) ⋆ (Outer E ⋆
        (NautyStatics S ctx (Hex.GraphIso.Nauty.afterChildFirst level tv1 st) pre nsp chain ⋆ Y)))
      ⟨s, chunk020.toExecutable.addrOf 337⟩ := by
  obtain ⟨F8, h8, -⟩ := v08_4 hm (by rw [hb8]; omega) (by rw [hb8]; omega)
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm
  have hsi := (NautyStatics.open hm1).1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .gcaFirst
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a339]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hsi1 : SInv { st with gcaFirst := level } := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
    exact { hsi with scalars := ⟨by simp only; omega, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ }
  have hm2 : dm1 =⋆ NautyStatics S ctx { st with gcaFirst := level } pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA]
    refine storeInt_val (v' := ((level : Nat) : Int)) ?_ ?_
    · rw [show BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level by
        rw [← hrbx]; exact BitVec.ofNat_toNat _ _, toInt_ofNat32 (by omega)]
    · simp only [address_size, rip_addr, c20a339]
      exact store_at (by decide) (NautyStatics.store hm1 .gcaFirst _ hsi1
        (fun fr => ⟨fr, bssOf_setF_gcaFirst level⟩) rfl)
  have hm3 : dm1 =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx { st with gcaFirst := level }
      pre nsp chain ⋆ Y)) := fp_conv (by ac_rfl) hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at (frame_load hm3 .kill) (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm4 : dm2 =⋆ (frameR E.a).At (setF b .kill 1) ⋆ (Outer E ⋆ (NautyStatics S ctx
      { st with gcaFirst := level } pre nsp chain ⋆ Y)) := by
    rw [← hA2]
    refine storeInt_val (v' := 1) (by decide) ?_
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm3 .kill _)
  have hm5 : dm2 =⋆ NautyStatics S ctx { st with gcaFirst := level } pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At (setF b .kill 1) ⋆ Outer E)) := fp_conv (by ac_rfl) hm4
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm5 .stabvertex
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at (frame_load hm4 .s28) (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a342]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hsi2 : SInv { st with gcaFirst := level, stabvertex := tv1 } := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
    exact { hsi with scalars := ⟨by simp only; omega, a2, a3, a4, a5, a6, a7, a8, a9, a10,
      by simp only; omega, a12⟩ }
  have hm6 : dm3 =⋆ NautyStatics S ctx (Hex.GraphIso.Nauty.afterChildFirst level tv1 st) pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At (setF b .kill 1) ⋆ Outer E)) := by
    rw [← hA3]
    refine storeInt_val (v' := ((tv1 : Nat) : Int)) ?_ ?_
    · rw [hb8, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
        show (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 tv1)).toNat).toNat = tv1 by
          simp; omega, toInt_ofNat32 (by omega)]
    · simp only [address_size, rip_addr, c20a342]
      exact store_at (by decide) (NautyStatics.store hm5 .stabvertex _ hsi2
        (fun fr => ⟨fr, bssOf_setF_stabvertex tv1⟩) rfl)
  have hm7 : dm3 =⋆ (frameR E.a).At (setF b .kill 1) ⋆ (Outer E ⋆
      (NautyStatics S ctx (Hex.GraphIso.Nauty.afterChildFirst level tv1 st) pre nsp chain ⋆ Y)) :=
    fp_conv (by ac_rfl) hm6
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at (frame_load hm7 .s30) (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hm7⟩
  · dsimp only
    rw [show FP.s30.width = 8 from rfl, ofInt_bytes8, setF_ne _ _ (by decide)]
  · dsimp only
    rw [show FP.s28.width = 8 from rfl, ofInt_bytes8, setF_ne _ _ (by decide)]

theorem c20a192 : chunk020.toExecutable.addrOf 192 = 0x403308 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 190 to 196 or 285**: `fixedpts[tv / 64] &= ~bit[tv % 64]` (`DELELEMENT`), then
`rtn < level` (signed) unwinds to `L403403` (285). -/
theorem seg_er (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv level : Nat) (rv : Int) (htv : tv < n) (hl : level < 2 ^ 31)
    (hrv0 : 0 ≤ rv) (hrv : rv < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (8 * (tv / 64)))
    (hr11 : s.regs.r11.toBitVec = bitAt (tv % 64))
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 rv)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if rv < level then 285 else 196) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆
        (NautyStatics S ctx { st with fixedpts := st.fixedpts.erase tv } pre nsp chain ⋆ Y)))
      ⟨s, chunk020.toExecutable.addrOf 190⟩ := by
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .fixedpts
  obtain ⟨hsi, hS, ws, hws, hm2, hback⟩ := statics_fx hm1
  have hnl := hS.nlt
  have hnM := hS.nM
  have hw : tv / 64 < S.M := by omega
  obtain ⟨F, hld⟩ := CellsAt.load hm2 hw
  have ha : BitVec.ofInt 64 (bssOf S n st nsp (chainHead chain) fr1 NautyF.fixedpts) +
      s.regs.r9.toBitVec = cellAddr 8 S.pF (tv / 64) := by
    rw [show bssOf S n st nsp (chainHead chain) fr1 NautyF.fixedpts = ptr S.pF from rfl, ofInt_ptr,
      hr9, cellAddr]
  have ha' : ∀ x : BitVec 64, x = cellAddr 8 S.pF (tv / 64) →
      cellAddr 8 S.pF (tv / 64) = BitVec.setWidth 64 (BitVec.ofNat 64 x.toNat + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 0)) := by
    rintro x rfl
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a192]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at hld ?_
    simp (config := { zetaDelta := true }) only [address_size, show nautyR.width .fixedpts = 8 from rfl,
      ofInt_bytes8, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    exact ha' _ ha
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at hld ?_
    simp (config := { zetaDelta := true }) only [address_size, show nautyR.width .fixedpts = 8 from rfl,
      ofInt_bytes8, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero,
      BitVec.setWidth_eq, ha]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i va _ vn vand _ _
  have hva : BitVec.setWidth 64 (va + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)) =
      cellAddr 8 S.pF (tv / 64) := by
    simp (config := { zetaDelta := true }) only [address_size, show nautyR.width .fixedpts = 8 from rfl,
      ofInt_bytes8, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero,
      BitVec.setWidth_eq, ha]
  have hv : vand = ~~~bitAt (tv % 64) &&& ws (tv / 64) := by
    simp (config := { zetaDelta := true }) only [words, hr11, Track4.Sp.Fn.ofNat_toNat_shr0']
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.and_comm]
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 8 S.pF (tv / 64)) 8
      (~~~bitAt (tv % 64) &&& ws (tv / 64)).toInt := by
    rw [← hdm, ← hv]
    refine Track4.Sp.Fn.Breakout.storeInt_congr ?_ rfl
    rw [← hva]
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value va vn vand
  have hm3 := CellsAt.store hm2 hw (~~~bitAt (tv % 64) &&& ws (tv / 64)).toInt
  rw [upd_words, ← hdm'] at hm3
  have hm4 := hback _ _ _ _ (Track4SpSweep.setRep_eraseW hws _ rfl) hm3
  have hm5 : dm =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx
      { st with fixedpts := st.fixedpts.erase tv } pre nsp chain ⋆ Y)) := fp_conv (by ac_rfl) hm4
  clear hdm hdm' hm3 hm4
  sym =>
  kstep 1
  tactic =>
  rename_i d1 fl1
  have e1 : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofInt 32 rv := by
    rw [← hrax]; exact BitVec.ofNat_toNat _ _
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) := toInt_ofNat32 hl
  have hrvv : (BitVec.ofInt 32 rv).toInt = rv := by
    rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega
  refine gen_status _ _ fun sf hsf => ?_
  have hlt : (sf.sf != sf.of) = decide (rv < (level : Int)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', Nat.shiftRight_zero,
      BitVec.ofNat_toNat, hrax, hrbx]
    rw [cond_l32, BitVec.setWidth_eq, BitVec.setWidth_eq, hrax, hrbx, hlv, hrvv]
  clear_value d1 fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : rv < (level : Int)
  · rw [show decide (rv < (level : Int)) = true by simpa using hc] at hlt
    simp only [hlt, ↓reduceIte, hc]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm5⟩
  · rw [show decide (rv < (level : Int)) = false by simpa using hc] at hlt
    simp only [hlt, Bool.false_eq_true, ↓reduceIte, hc]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm5⟩
end R0

end Track4.Sp.Search.Firstpath
