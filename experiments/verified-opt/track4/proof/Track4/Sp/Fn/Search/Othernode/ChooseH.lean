import Track4.Sp.Fn.Search.Othernode.ChooseU
import Track4.Sp.Fn.Search.Othernode.Rip2
import Track4.Sp.Fn.Search.Firstpath.Focus

/-!
# `othernode0`: the hinted `maketargetcell` call (index 607 to the call)

* `oseg_h0a` (`L402b8c`, 607 to 610): `edx = m`, `eax` into the low half of `s10`.
* `oseg_h0b` (610 to 622): pushes of `n`, `m`, `dispatch.targetcell`; `rdx` = the hint
  `firsttc[level]`; `level` into the slot `v08`.
* `oseg_h0c` (622 to `maketargetcell`'s entry, return address index 632).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr storeInt_val idx_addr' statics_tc_load)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)
open Track4.Sp.Search.Firstpath (Low owned_pull area_store push32)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402b8c` (607 to 610): `edx = m`, and `eax` saved in the low half of slot `s10`. -/
theorem oseg_h0a (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 610 ∧
      (∃ x : Int, BitVec.ofInt 32 x = s.regs.rax.toBitVec.setWidth 32 ∧
        OBody E (setF b .s10 (lo4 x (b .s10))) (NautyStatics S ctx st pre nsp chain ⋆ Y) t.data) ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 S.M ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 607⟩ := by
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ Y)) :=
    fp_conv (by ac_rfl) hm
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm0 .m
  obtain ⟨F2, h2⟩ := obody_load4 hm .s10 rfl
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a609]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hdm : dm1 =⋆ (oframeR E.a).At (setF b .s10 (lo4 (BitVec.ofNat 32 s.regs.rax.toNat).toInt
      (b .s10))) ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA]
    exact store_at (by simp only [OP.off]; daddr) (obody_store4 hm .s10 rfl _)
  have hM : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes
      (Int.toBytes (nautyR.width .m) (bssOf S n st nsp (chainHead chain) fr1 .m))))) =
      BitVec.ofInt 32 S.M := by
    rw [show nautyR.width .m = 4 from rfl, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]; rfl
  exact .done _ ⟨rfl, ⟨_, by rw [BitVec.ofInt_toInt]; show BitVec.ofNat 32 s.regs.rax.toBitVec.toNat = _; rw [BitVec.ofNat_toNat], hdm⟩, hM,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 610 to 622 (hinted call): pushes of `n`, `m` and `dispatch.targetcell`, `rdx` the hint
`firsttc[level]`, and `level` (sign-extended) stored into the slot `v08`. -/
theorem oseg_h0b (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (vs : Nat → Int) (level : Nat) (hln : level ≤ n)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 S.M)
    (hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs 8 ⋆ ODW64 E b Y)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 622 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 32 ∧
      t.data.regs.rdi.toBitVec = S.g ∧ t.data.regs.rsi = s.regs.r12 ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 st.firsttc[level]! ∧
      t.data.regs.rcx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 level) ∧
      t.data.regs.r8 = s.regs.r13 ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      ∃ vs' : Nat → Int,
        BitVec.ofInt 64 (vs' 4) = BitVec.ofInt 64 targetcellA ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ vs' 5 = c.toInt) ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs' 6 = c.toInt) ∧
        (t.data.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
          (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs' 8 ⋆
            ODW64 E (setF b .v08 (level : Int)) Y)))
      ⟨s, chunk019.toExecutable.addrOf 610⟩ := by
  have hsi := (NautyStatics.open hm1).1
  have hS := (NautyStatics.open hm1).2.1
  have hnl := hS.nlt
  sym =>
  kstep 2
  tactic =>
  rename_i rsp1 _
  have hr1 : rsp1 = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; try rfl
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
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd vs 6 v) 8 ⋆ ODW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm1 (by decide) _, ⟨s.regs.r9.toBitVec, by rw [hr9, BitVec.ofInt_natCast], by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩⟩
  clear hA gs6 hm1
  obtain ⟨frg, _, hlg⟩ := NautyStatics.load hm2 .g
  obtain ⟨_, gs5⟩ : ∃ G, dm2 =⋆ Eq ((Int.toBytes 8 ((upd vs 6 v6) 5)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 5)) ⋆ G := by
    have h' := hm2; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a615]
    exact sep_at hlg (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hvg : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .g)
      (bssOf S n st nsp (chainHead chain) frg .g))) = S.g := by
    rw [show nautyR.width .g = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hvg, hb32, Track4.Sp.Fn.signExtend_ofNat32 (show level < 2 ^ 31 by omega)]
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
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd vs 6 v6) 5 v) 8 ⋆ ODW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm2 (by decide) _, ⟨s.regs.rdx.toBitVec, hrdx, by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩⟩
  clear hA gs5 hm2
  obtain ⟨fr1, _, hl1⟩ := NautyStatics.load hm3 .firsttc
  obtain ⟨_, _, hlt⟩ := NautyStatics.load hm3 .dTargetcell
  obtain ⟨_, gs4⟩ : ∃ G, dm3 =⋆ Eq ((Int.toBytes 8 ((upd (upd vs 6 v6) 5 v5) 4)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 4)) ⋆ G := by
    have h' := hm3; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a618]
    exact sep_at hl1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firsttc)
      (bssOf S n st nsp (chainHead chain) fr1 .firsttc))) = S.pTC := by
    rw [show nautyR.width .firsttc = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a620]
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
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd vs 6 v6) 5 v5) 4 v) 8 ⋆ ODW64 E b Y)) ∧
      BitVec.ofInt 64 v = BitVec.ofInt 64 targetcellA :=
    ⟨_, by rw [← hA]; exact area_store hm3 (by decide) _, by simp only [BitVec.ofInt_toInt, show nautyR.width .dTargetcell = 8 from rfl, ofInt_bytes8]; rfl⟩
  clear hA gs4 hm3
  obtain ⟨F3, h3⟩ := statics_tc_load hm4 (i := level) (by omega)
  have hf : dm4 =⋆ (oframeR E.a).At b ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 8 ⋆
        (Owned 8 (E.a - BitVec.ofNat 64 72) ⋆ (Reserve 312 (E.a - BitVec.ofNat 64 72) ⋆
          (Low E 64 312 ⋆ Y))))) :=
    fp_conv (by unfold ODW64; ac_rfl) hm4
  obtain ⟨Fv, hfv⟩ : ∃ F, dm4 =⋆ _ ⋆ F := ⟨_, oframe_load hf .v08⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by exact idx_addr' rfl (by omega) (by decide))
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfv (by simp (config := { zetaDelta := true }) only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm4 _ 8 _ = dm5
  have hm5 : dm5 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 8 ⋆
        ODW64 E (setF b .v08 (level : Int)) Y) := by
    rw [← hA]
    refine storeInt_val (v' := (level : Int)) ?_ ?_
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hb32,
        Track4.Sp.Fn.signExtend_ofNat32 (show level < 2 ^ 31 by omega)]
      rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega
    refine store_at (a' := E.a + BitVec.ofNat 64 OP.v08.off) (by simp (config := { zetaDelta := true }) only [OP.off]; daddr) ?_
    exact fp_conv (by unfold ODW64; ac_rfl) (oframe_store hf .v08 (level : Int))
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', cellAddr]; bv_omega,
    rfl, rfl, by simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, intsZ,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (upd (upd (upd vs 6 v6) 5 v5) 4 v4), by simpa [upd] using hv4, by simpa [upd] using hv5,
    by simpa [upd] using hv6, hm5⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 622 to `maketargetcell`'s entry (hinted call): pushes of the hint, `digraph`,
`tc_level` and `&tc`, `r9 = &tcsz`, and the call (return address index 632). -/
theorem oseg_h0c (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (vs : Nat → Int) (hint : Int)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 32)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 hint)
    (hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs 8 ⋆ ODW64 E b Y)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 632 + 13366 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 72 ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rdx = s.regs.rbp ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9.toBitVec = E.a + 64#64 ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      ∃ vs' : Nat → Int, vs' 4 = vs 4 ∧ vs' 5 = vs 5 ∧ vs' 6 = vs 6 ∧ vs' 7 = vs 7 ∧
        BitVec.ofInt 64 (vs' 0) = E.a + 68#64 ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 100 ∧ vs' 1 = c.toInt) ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ vs' 2 = c.toInt) ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 hint ∧ vs' 3 = c.toInt) ∧
        (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 632) (E.a - BitVec.ofNat 64 72) ⋆
          (NautyStatics S ctx st pre nsp chain ⋆
            (CellsAt 8 (E.a - BitVec.ofNat 64 64) vs' 8 ⋆ (Reserve 312 (E.a - BitVec.ofNat 64 72) ⋆
              ((oframeR E.a).At b ⋆ (Low E 64 312 ⋆ Y)))))))
      ⟨s, chunk019.toExecutable.addrOf 622⟩ := by
  obtain ⟨_, gs3⟩ : ∃ G, s.dmem =⋆ Eq ((Int.toBytes 8 (vs 3)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 3)) ⋆ G := by
    have h' := hm1; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 64) 3 := by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
    rw [hrr]; exact gs3
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 64) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm5
  obtain ⟨v3, hm5, hv3⟩ : ∃ v, (dm5 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd vs 3 v) 8 ⋆ ODW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 hint ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm1 (by decide) _, ⟨s.regs.rdx.toBitVec, hrdx, by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩⟩
  clear hA gs3 hm1
  obtain ⟨_, _, hld⟩ := NautyStatics.load hm5 .digraph
  obtain ⟨_, gs2⟩ : ∃ G, dm5 =⋆ Eq ((Int.toBytes 8 ((upd vs 3 v3) 2)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 2)) ⋆ G := by
    have h' := hm5; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a624]
    exact sep_at hld (by decide)
  case h_len => exact Int.toBytes_length _ _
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
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd vs 3 v3) 2 v) 8 ⋆ ODW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm5 (by decide) _, push32 _ _ rfl⟩
  clear hA gs2 hm5
  obtain ⟨_, _, hll⟩ := NautyStatics.load hm6 .tcLevel
  obtain ⟨_, gs1⟩ : ∃ G, dm6 =⋆ Eq ((Int.toBytes 8 ((upd (upd vs 3 v3) 2 v2) 1)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 64) 1)) ⋆ G := by
    have h' := hm6; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a626]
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
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd vs 3 v3) 2 v2) 1 v) 8 ⋆ ODW64 E b Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 100 ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm6 (by decide) _, push32 _ _ rfl⟩
  clear hA gs1 hm6
  obtain ⟨_, gs0⟩ : ∃ G, dm7 =⋆ Eq ((Int.toBytes 8 ((upd (upd (upd vs 3 v3) 2 v2) 1 v1) 0)).At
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
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd (upd vs 3 v3) 2 v2) 1 v1) 0 v) 8 ⋆ ODW64 E b Y)) ∧
      BitVec.ofInt 64 v = E.a + 68#64 :=
    ⟨_, by rw [← hA]; exact area_store hm7 (by decide) _, by
      simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, cellAddr]
      daddr⟩
  clear hA gs0 hm7
  have hR : dm8 =⋆ Owned 8 (E.a - BitVec.ofNat 64 72) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 64) (upd (upd (upd (upd vs 3 v3) 2 v2) 1 v1) 0 v0) 8 ⋆
        (Reserve 312 (E.a - BitVec.ofNat 64 72) ⋆ ((oframeR E.a).At b ⋆ (Low E 64 312 ⋆ Y))))) :=
    fp_conv (by unfold ODW64; ac_rfl) hm8
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 3
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 72 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', cellAddr]; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 72 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', cellAddr]; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (upd (upd (upd (upd vs 3 v3) 2 v2) 1 v1) 0 v0), by simp [upd], by simp [upd], by simp [upd],
    by simp [upd], by simpa [upd] using hv0, by simpa [upd] using hv1,
    by simpa [upd] using hv2, by simpa [upd] using hv3, Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩
  simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
    BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, cellAddr]
  daddr

end C
end Track4.Sp.Search.Othernode
