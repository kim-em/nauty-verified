import Track4.Fn.Search.Othernode.CmpLib
import Track4.Fn.Search.Othernode.Rip
import Track4.Fn.Search.Othernode.Refproc

/-!
# `othernode0`: `qinvar` and `compareCodes` (index 47 to 76)

* `oseg_q` (47 to 55): the slots `qinvar`/`code` are loaded and the 96-byte argument area is
  popped; `qinvar = 0` (`doref`'s post), so the `jle` is taken and `invapplics`/`L402a58` are not
  reached.
* `oseg_cf` (55 to 61): `cmpFirst`; the `ret` slot gets `level - 1`.
* `oseg_cc` (61 to 76): `getcanon = 1`, then `cmpCanon` (`oseg_cceq` for `L402b54`,
  `oseg_ccstore` for `L402327`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr statics_fc_load storeInt_val idx_addr'
  rbp_level st2)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 47 to `L4022e0` (55): `qinvar` (`0`) and the code into `edx`/`eax`, the argument
area popped; `qinvar > 0` is false, so the `invapplics` path (52-54, `L402a58`) is not reached. -/
theorem oseg_q (E : Env) (b : OP → Int) (X : Mem 64 → Prop) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 96) (hm : OBody E b X s)
    (hq : b .qinv = 0) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 55 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rsp.toBitVec = E.a ∧ t.data.df = s.df ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .code) ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 47⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := hm
  obtain ⟨F0, h0⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .qinv⟩
  obtain ⟨F1, h1⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .code⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h0 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at h1 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show OP.qinv.width = 4 from rfl, hq, show OP.code.width = 4 from rfl]
  rw [show ((0:Int)) = ((0:Nat):Int) from rfl, Track4.IO.ofInt_cell4]
  sym =>
  kstep 3
  tactic =>
  rename_i vr st3 vt _
  have hvt : vt = 0#32 := rfl
  have hvr : vr = E.a := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [hrsp]; bv_omega
  simp only [hvt, hvr, show ((0#32).msb != false || 0#32 == BitVec.zero 32) = true from rfl, ite_true]
  exact .done _ ⟨rfl, rfl, rfl, rfl, by simp [Track4.ofInt_ofBytes_toBytes 32 4 rfl], rfl, rfl, rfl, rfl, rfl, rfl⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4022e0` (55) to `L4022f5` (61), through `L402a08` when `eqlev_first == level - 1`:
`cmpFirst` (`eqlev_first = level` when the first-path code agrees). -/
theorem oseg_cf (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level code : Nat) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hc : code < 32768)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 61 ∧
      ∃ v, OBody E (setF b .ret v) (NautyStatics S ctx (cmpFirst level code st) pre nsp chain ⋆ Y) t.data ∧
      BitVec.ofInt 32 v = BitVec.ofNat 32 (level - 1) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (cmpFirst level code st).eqlevFirst ∧
      t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 55⟩ := by
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ Y)) :=
    fp_conv (by ac_rfl) hm
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm0 .eqlevFirst
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a57]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .eqlevFirst = 4 from rfl,
    show bssOf S n st nsp (chainHead chain) fr1 .eqlevFirst = ((st.eqlevFirst : Nat) : Int) from rfl,
    Track4.IO.ofInt_cell4]
  have hm1 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  obtain ⟨F2, h2⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm1 .ret⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h2 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hdm1 : dm1 =⋆ (oframeR E.a).At (setF b .ret ((level - 1 : Nat) : Int)) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA]
    refine storeInt_val (v' := ((level - 1 : Nat) : Int)) ?_ ?_
    rotate_left
    · exact store_at (by simp only [OP.off]; daddr) (oframe_store hm1 .ret _)
    · have hS := (NautyStatics.open hm0).2.1
      have hnl := hS.nlt
      simp (config := { zetaDelta := true }) only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        Track4.Fn.ofNat_toNat_shr0', BitVec.ofInt_toInt]
      rw [show (-1 : Int64).toInt = -1 from rfl]
      have key : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofNat 64 s.regs.rbx.toNat + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-1)))) =
          BitVec.ofNat 32 (level - 1) := by
        rw [Track4.Fn.ofNat_toNat_u64]; bv_omega
      rw [key, BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega
  sym =>
  kstep 1
  tactic =>
  rename_i vd fl
  have hvd : vd = BitVec.ofNat 32 (level - 1) - BitVec.ofNat 32 st.eqlevFirst := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_u64,
      show (-1 : Int64).toInt = -1 from rfl, Nat.shiftRight_zero, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  clear_value vd
  subst hvd
  sym =>
  kstep 1
  tactic =>
  have hsi := (NautyStatics.open hm0).1
  have hsc := hsi.scalars
  have hS := (NautyStatics.open hm0).2.1
  have hnl := hS.nlt
  have hz : (BitVec.ofNat 32 (level - 1) - BitVec.ofNat 32 st.eqlevFirst == BitVec.zero 32) =
      decide (st.eqlevFirst = level - 1) := by
    rw [cond_z32]
    refine decide_eq_decide.2 ⟨fun he => ?_, fun h => h ▸ rfl⟩
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [hz]
  by_cases he : st.eqlevFirst = level - 1
  · simp only [he, decide_true, ite_true]
    have hm2 : dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆
        (Y ⋆ ((oframeR E.a).At (setF b .ret ((level - 1 : Nat) : Int)) ⋆ Outer E)) :=
      fp_conv (by ac_rfl) hdm1
    obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm2 .firstcode
    obtain ⟨F4, h4⟩ := statics_fc_load hm2 (i := level) (by omega)
    sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a514]
      exact sep_at h3 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .firstcode)
        (bssOf S n st nsp (chainHead chain) fr3 .firstcode))) = S.pFC := by
      rw [show nautyR.width .firstcode = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
    simp only [hv3]
    have hx : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rbx.toNat) = BitVec.ofNat 64 level :=
      Track4.Search.Firstpath.rbp_level (by omega) hrbx rfl
    sym =>
    kstep 2
    case h_mem => tactic =>
      exact sep_at h4 (by rw [cellAddr]; exact idx_addr' hx (by omega) (by decide))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i d16 fl2
    have hfc := (hsi.codesSmall level (by omega)).1
    have hd16 : d16 = BitVec.ofNat 16 st.firstcode[level]! - BitVec.ofNat 16 code := by
      simp (config := { zetaDelta := true }) only
      rw [Track4.ofInt_ofBytes_toBytes 16 2 rfl, arrInt, BitVec.ofInt_natCast]
      congr 1
      rw [show s.regs.rax.toNat = s.regs.rax.toBitVec.toNat from rfl]
      bv_omega
    sym =>
    kstep 1
    tactic =>
    simp only [hd16, cmp_z16 hfc hc]
    by_cases hq : st.firstcode[level]! = code
    · simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      have hm5 : dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆
          (Y ⋆ ((oframeR E.a).At (setF b .ret ((level - 1 : Nat) : Int)) ⋆ Outer E)) := hm2
      obtain ⟨fr5, F5, h5⟩ := NautyStatics.load hm5 .eqlevFirst
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, c19a518]
        exact sep_at h5 (by decide)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
      have hsi' : SInv { st with eqlevFirst := level } :=
        sinv_ofRest hsi { hsi.rest with scalars := by have := hsi.scalars; simp only; omega } rfl rfl
      have hm6 : dm2 =⋆ NautyStatics S ctx { st with eqlevFirst := level } pre nsp chain ⋆
          (Y ⋆ ((oframeR E.a).At (setF b .ret ((level - 1 : Nat) : Int)) ⋆ Outer E)) := by
        rw [← hA2]
        refine storeInt_val (v' := ((level : Nat) : Int)) ?_ ?_
        · rw [show BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level by
            rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega]
          rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega
        refine store_at ?_ (NautyStatics.store hm5 .eqlevFirst _ hsi'
          (fun fr => ⟨fr, bssOf_setF_eqlevFirst level⟩) rfl)
        simp only [address_size, rip_addr, c19a518]; decide
      have hcf : cmpFirst level code st = { st with eqlevFirst := level } := by
        simp [cmpFirst, he, hq]
      rw [hcf]
      sym =>
      kstep 2
      tactic =>
      exact .done _ ⟨rfl, _, fp_conv (by ac_rfl) hm6, by simp, rfl, rfl, by
        simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hq, decide_false, Bool.not_false, ite_true]
      have hcf : cmpFirst level code st = st := by simp [cmpFirst, Ne.symm hq]
      rw [hcf]
      exact .done _ ⟨rfl, _, hdm1, by simp, rfl, rfl, by simp [he], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [he, decide_false, Bool.false_eq_true, ite_false]
    have hcf : cmpFirst level code st = st := by simp [cmpFirst, he]
    rw [hcf]
    exact .done _ ⟨rfl, _, hdm1, by simp, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402327: mov %ax,(%rdx)` (index 74 to 76): `canoncode[level] = code`. -/
theorem oseg_ccstore (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level code : Nat) (hln : level < n + 2) (hc : code < 32768)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code)
    (hrdx : s.regs.rdx.toBitVec = cellAddr 2 S.pCC level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 76 ∧ t.data.regs = s.regs ∧ t.data.df = s.df ∧
      t.data.dmem =⋆ NautyStatics S ctx { st with canoncode := st.canoncode.set! level code }
        pre nsp chain ⋆ Y)
      ⟨s, chunk019.toExecutable.addrOf 74⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hsi' : SInv { st with canoncode := st.canoncode.set! level code } :=
    sinv_ofRest hsi { hsi.rest with
      codesSmall := fun j hj => ⟨(hsi.codesSmall j hj).1, (codes_set hsi.rest hc).2 j hj⟩
      canoncodeSize := by simp only [Array.size_set!]; exact hsi.canoncodeSize } rfl rfl
  obtain ⟨F, hF⟩ := statics_cc_load hm hln
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF (by rw [← hrdx]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, ?_⟩
  refine storeInt_val (v' := (code : Int)) ?_ ?_
  · rw [show BitVec.ofNat 16 s.regs.rax.toNat = BitVec.ofNat 16 code by
      rw [show s.regs.rax.toNat = s.regs.rax.toBitVec.toNat from rfl]; bv_omega]
    exact toInt16_small hc
  · exact store_at (by rw [← hrdx]; daddr) (statics_cc_store hm hln code hsi')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402b54` (index 593 to 598): `cmp %ax, canoncode[level]`. -/
theorem oseg_cceqA (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level code : Nat) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hc : code < 32768)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 598 ∧ t.data.dmem = s.dmem ∧
      (t.data.status.sf != t.data.status.of || t.data.status.zf) =
        decide (st.canoncode[level]! ≤ code) ∧
      (t.data.status.sf == t.data.status.of) = decide (code ≤ st.canoncode[level]!) ∧
      t.data.regs.rdx.toBitVec = cellAddr 2 S.pCC level ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 593⟩ := by
  have hm1 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm1
  have hsi := (NautyStatics.open hm0).1
  have hsc := hsi.scalars
  have hS := (NautyStatics.open hm0).2.1
  have hnl := hS.nlt
  have hcc := (hsi.codesSmall level (by omega)).2
  obtain ⟨fr5, F5, h5⟩ := NautyStatics.load hm0 .canoncode
  obtain ⟨F6, h6⟩ := statics_cc_load hm0 (i := level) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a595]
    exact sep_at h5 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv5 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canoncode)
      (bssOf S n st nsp (chainHead chain) fr5 .canoncode))) = S.pCC := by
    rw [show nautyR.width .canoncode = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv5]
  have hx : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rbx.toNat) = BitVec.ofNat 64 level :=
    rbp_level (by omega) hrbx rfl
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at h6 ?_
    rw [cellAddr, idx_addr' hx (by omega) (by decide)]
    exact (addr_disp0 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d16 fl2
  have hmem : BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 (arrInt st.canoncode level))) =
      BitVec.ofNat 16 st.canoncode[level]! := by
    rw [Track4.ofInt_ofBytes_toBytes 16 2 rfl, arrInt, BitVec.ofInt_natCast]
  have hax : BitVec.ofNat 16 s.regs.rax.toNat = BitVec.ofNat 16 code := by
    rw [show s.regs.rax.toNat = s.regs.rax.toBitVec.toNat from rfl]; bv_omega
  have hle : (fl2.sf != fl2.of || fl2.zf) = decide (st.canoncode[level]! ≤ code) := by
    simp (config := { zetaDelta := true }) only [hmem, hax]
    exact cmp_le16 hcc hc
  have hge : (fl2.sf == fl2.of) = decide (code ≤ st.canoncode[level]!) := by
    simp (config := { zetaDelta := true }) only [hmem, hax]
    exact cmp_ge16 hcc hc
  have hrdx : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 S.pCC.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.signExtend 64
        (BitVec.ofNat 32 s.regs.rbx.toNat)).toNat).toInt * (2 : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = cellAddr 2 S.pCC level := by
    rw [cellAddr, idx_addr' hx (by omega) (by decide)]; rfl
  exact .done _ ⟨rfl, rfl, hle, hge, hrdx, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 598 to 76: the three-way branch on `cmp %ax, canoncode[level]`. -/
theorem oseg_cceqB (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level code : Nat) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hc : code < 32768)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s)
    (hec : st.eqlevCanon = ((level - 1 : Nat) : Int))
    (hle : (s.status.sf != s.status.of || s.status.zf) = decide (st.canoncode[level]! ≤ code))
    (hge : (s.status.sf == s.status.of) = decide (code ≤ st.canoncode[level]!))
    (hrdx : s.regs.rdx.toBitVec = cellAddr 2 S.pCC level) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 76 ∧
      OBody E b (NautyStatics S ctx (cmpCanon level code st) pre nsp chain ⋆ Y) t.data ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 598⟩ := by
  have hm1 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm1
  have hsi := (NautyStatics.open hm0).1
  have hsc := hsi.scalars
  have hS := (NautyStatics.open hm0).2.1
  have hnl := hS.nlt
  have hcc := (hsi.codesSmall level (by omega)).2
  have hecI : (st.eqlevCanon == Int.ofNat level - 1) = true := by
    rw [hec, beq_iff_eq]; show ((level - 1 : Nat) : Int) = (level : Int) - 1; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  have hsr := hsi.rest
  have hA : ∀ k : Int, -1 ≤ k → k ≤ 1 → SInv { st with compCanon := k } := by
    intro k h1 h2
    have := hsr.scalars
    refine sinv_ofRest hsi { hsr with scalars := ?_ } rfl rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  by_cases hle' : st.canoncode[level]! ≤ code
  · simp only [hle', decide_true, ite_true]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    tactic =>
    simp only [hge]
    by_cases hge' : code ≤ st.canoncode[level]!
    · have heq : code = st.canoncode[level]! := by omega
      simp only [hge', decide_true, ite_true]
      have hres : cmpCanon level code st =
          { st with compCanon := 0, eqlevCanon := Int.ofNat level } := by
        have hecP : st.eqlevCanon = (level : Int) - 1 := by rw [hec]; exact Int.ofNat_sub hl1
        simp [cmpCanon, hecP, heq]
      rw [hres]
      obtain ⟨fr7, F7, h7⟩ := NautyStatics.load hm0 .compCanon
      sym =>
      kstep 2
      case h_mem => tactic =>
        simp only [address_size, rip_addr, c19a654]
        exact sep_at h7 (by decide)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      generalize hA7 : Mem.storeInt s.dmem _ 4 _ = dm7
      have hm7 : dm7 =⋆ NautyStatics S ctx { st with compCanon := 0 } pre nsp chain ⋆
          (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
        rw [← hA7]
        refine storeInt_val (v' := 0) (by decide) ?_
        refine store_at ?_ (NautyStatics.store hm0 .compCanon _ (hA 0 (by omega) (by omega))
          (fun fr => ⟨fr, bssOf_setF_compCanon 0⟩) rfl)
        simp only [address_size, rip_addr, c19a654]; decide
      obtain ⟨fr8, F8, h8⟩ := NautyStatics.load hm7 .eqlevCanon
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, c19a655]
        exact sep_at h8 (by decide)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      generalize hA8 : Mem.storeInt dm7 _ 4 _ = dm8
      have hsr7 := (hA 0 (by omega) (by omega)).rest
      have hsi8 : SInv { st with compCanon := 0, eqlevCanon := Int.ofNat level } := by
        have := hsr7.scalars
        refine sinv_ofRest hsi { hsr7 with scalars := ?_ } rfl rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
          (try simp only [Int.ofNat_eq_natCast]) <;> omega
      have hm8 : dm8 =⋆ NautyStatics S ctx { st with compCanon := 0, eqlevCanon := Int.ofNat level }
          pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
        rw [← hA8]
        refine storeInt_val (v' := ((level : Nat) : Int)) ?_ ?_
        · rw [show BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level by
            rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega]
          rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega
        refine store_at ?_ (NautyStatics.store hm7 .eqlevCanon _ hsi8
          (fun fr => ⟨fr, bssOf_setF_eqlevCanon _⟩) rfl)
        simp only [address_size, rip_addr, c19a655]; decide
      sym =>
      kstep 1
      tactic =>
      exact .done _ ⟨rfl, fp_conv (by ac_rfl) hm8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hge', decide_false, Bool.false_eq_true, ite_false]
      have hgt : st.canoncode[level]! < code := by omega
      have hres : cmpCanon level code st =
          { ({ st with compCanon := 1 } : Search n) with
            canoncode := st.canoncode.set! level code } := by
        have hecP : st.eqlevCanon = (level : Int) - 1 := by rw [hec]; exact Int.ofNat_sub hl1
        have h1 : ¬ code < st.canoncode[level]! := by omega
        simp [cmpCanon, hecP, h1, hgt]
      rw [hres]
      obtain ⟨fr7, F7, h7⟩ := NautyStatics.load hm0 .compCanon
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, c19a645]
        exact sep_at h7 (by decide)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      generalize hA7 : Mem.storeInt s.dmem _ 4 _ = dm7
      have hm7 : dm7 =⋆ NautyStatics S ctx { st with compCanon := 1 } pre nsp chain ⋆
          (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
        rw [← hA7]
        refine storeInt_val (v' := 1) (by decide) ?_
        refine store_at ?_ (NautyStatics.store hm0 .compCanon _ (hA 1 (by omega) (by omega))
          (fun fr => ⟨fr, bssOf_setF_compCanon 1⟩) rfl)
        simp only [address_size, rip_addr, c19a645]; decide
      sym =>
      kstep 1
      tactic =>
      refine eventually_weaken _ _ _ _ (fun t ht => ?_) (oseg_ccstore _ S ctx _ pre nsp chain
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) level code (by omega) hc hrax hrdx hm7)
      obtain ⟨hpc, hregs, hdf, hmem⟩ := ht
      exact ⟨hpc, fp_conv (by ac_rfl) hmem, by rw [hregs], hdf, by rw [hregs], by rw [hregs],
        by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs],
        by rw [hregs]⟩
  · simp only [hle', decide_false, Bool.false_eq_true, ite_false]
    have hlt : code < st.canoncode[level]! := by omega
    have hres : cmpCanon level code st = { st with compCanon := -1 } := by
      have hecP : st.eqlevCanon = (level : Int) - 1 := by rw [hec]; exact Int.ofNat_sub hl1
      simp [cmpCanon, hecP, hlt]
    rw [hres]
    obtain ⟨fr7, F7, h7⟩ := NautyStatics.load hm0 .compCanon
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a600]
      exact sep_at h7 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA7 : Mem.storeInt s.dmem _ 4 _ = dm7
    have hm7 : dm7 =⋆ NautyStatics S ctx { st with compCanon := -1 } pre nsp chain ⋆
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
      rw [← hA7]
      refine storeInt_val (v' := -1) (by decide) ?_
      refine store_at ?_ (NautyStatics.store hm0 .compCanon _ (hA (-1) (by omega) (by omega))
        (fun fr => ⟨fr, bssOf_setF_compCanon (-1)⟩) rfl)
      simp only [address_size, rip_addr, c19a600]; decide
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, fp_conv (by ac_rfl) hm7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `L402b54` (index 593 to 76). -/
theorem oseg_cceq (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level code : Nat) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hc : code < 32768)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s)
    (hec : st.eqlevCanon = ((level - 1 : Nat) : Int)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 76 ∧
      OBody E b (NautyStatics S ctx (cmpCanon level code st) pre nsp chain ⋆ Y) t.data ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 593⟩ := by
  refine eventually_trans _ _ _ _ (oseg_cceqA E b s S ctx st pre nsp chain Y level code hl1 hln hc
    hrsp hrax hrbx hm) ?_
  rintro ⟨t, pc⟩ ⟨hpc, hdm, hle, hge, hrdx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  simp only at hpc hdm hle hge hrdx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst hpc
  refine eventually_weaken _ _ _ _ (fun u hu => ?_) (oseg_cceqB E b t S ctx st pre nsp chain Y
    level code hl1 hln hc (by rw [h1]; exact hrsp) (by rw [h5]; exact hrax) (by rw [h6]; exact hrbx)
    (by unfold OBody; rw [hdm]; exact hm) hec hle hge hrdx)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩ := hu
  exact ⟨u1, u2, u3.trans h1, u4.trans h2, u5.trans h3, u6.trans h4, u7.trans h5, u8.trans h6,
    u9.trans h7, u10.trans h8, u11.trans h9, u12.trans h10, u13.trans h11⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4022f5` (61) to `L40232a` (76): `getcanon` (`1`), then `cmpCanon` (through `L402b54`
when `eqlev_canon == level - 1`, else the `comp_canon > 0` save). -/
theorem oseg_cc (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level code : Nat) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hc : code < 32768)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 code)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hret : BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1))
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 76 ∧
      OBody E b (NautyStatics S ctx (cmpCanon level code st) pre nsp chain ⋆ Y) t.data ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi.toBitVec.setWidth 32 = 1#32 ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 61⟩ := by
  have hm1 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm1
  have hsi := (NautyStatics.open hm0).1
  have hsc := hsi.scalars
  have hS := (NautyStatics.open hm0).2.1
  have hnl := hS.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm0 .getcanon
  obtain ⟨F2, h2⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm1 .ret⟩
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm0 .eqlevCanon
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a63]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .getcanon = 4 from rfl,
    show bssOf S n st nsp (chainHead chain) fr1 .getcanon = ((1 : Nat) : Int) from rfl,
    Track4.IO.ofInt_cell4]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 1#32 := rfl
  simp only [hvt, show ((1#32 : BitVec 32) == BitVec.zero 32) = false from rfl, Bool.false_eq_true,
    ite_false]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a67]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 32 (level - 1) - BitVec.ofInt 32 st.eqlevCanon := by
    simp (config := { zetaDelta := true }) only [Track4.ofInt_ofBytes_toBytes 32 4 rfl,
      show OP.ret.width = 4 from rfl, show nautyR.width .eqlevCanon = 4 from rfl, hret]
    rw [show bssOf S n st nsp (chainHead chain) fr3 .eqlevCanon = st.eqlevCanon from rfl]
    congr 1
    bv_omega
  sym =>
  kstep 1
  tactic =>
  simp only [hvd, cmp_zi32 (by omega : level - 1 < 2147483648) hsc.2.2.2.2.2.1 hsc.2.2.2.2.2.2.1]
  by_cases hec : st.eqlevCanon = ((level - 1 : Nat) : Int)
  · simp only [hec, decide_true, ite_true]
    refine eventually_weaken _ _ _ _ (fun t ht => ?_) (oseg_cceq E b _ S ctx st pre nsp chain Y
      level code hl1 hln hc hrsp hrax hrbx hm hec)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := ht
    exact ⟨h1, h2, h3, h4, by rw [h5]; rfl, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · simp only [hec, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm0 .compCanon
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a69]
      exact sep_at h4 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rw [show nautyR.width .compCanon = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr4 .compCanon = st.compCanon from rfl,
      Track4.ofInt_ofBytes_toBytes 32 4 rfl]
    sym =>
    kstep 1
    tactic =>
    rename_i vc _
    have hvc : vc = BitVec.ofInt 32 st.compCanon := by
      simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        BitVec.setWidth_eq]
    have hec' : ¬ (st.eqlevCanon = Int.ofNat level - 1) := by
      intro h; apply hec; rw [h]; show (level : Int) - 1 = ((level - 1 : Nat) : Int); omega
    have hA : cmpCanonA level code st = st := by simp only [cmpCanonA, beq_iff_eq, hec', ite_false]
    rw [cmpCanon_eq, hA]
    have h3c : st.compCanon = -1 ∨ st.compCanon = 0 ∨ st.compCanon = 1 := by omega
    rcases h3c with hcc | hcc | hcc
    · have hB : cmpCanonB level code st = st := by simp [cmpCanonB, hcc]
      rw [hB]; simp only [hvc, hcc]
      sym =>
      kstep 1
      tactic =>
      simp only [show ((4294967295#32).msb != false || 4294967295#32 == BitVec.zero 32) = true
        from rfl, ite_true]
      exact .done _ ⟨rfl, hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hB : cmpCanonB level code st = st := by simp [cmpCanonB, hcc]
      rw [hB]; simp only [hvc, hcc]
      sym =>
      kstep 1
      tactic =>
      simp only [show ((0#32).msb != false || 0#32 == BitVec.zero 32) = true
        from rfl, ite_true]
      exact .done _ ⟨rfl, hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hvc, hcc]
      sym =>
      kstep 1
      tactic =>
      simp only [show ((1#32).msb != false || 1#32 == BitVec.zero 32) = false
        from rfl, Bool.false_eq_true, ite_false]
      have hB : cmpCanonB level code st = { st with canoncode := st.canoncode.set! level code } := by
        simp [cmpCanonB, hcc]
      rw [hB]
      obtain ⟨fr5, F5, h5⟩ := NautyStatics.load hm0 .canoncode
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, c19a72]
        exact sep_at h5 (by decide)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      have hv5 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canoncode)
          (bssOf S n st nsp (chainHead chain) fr5 .canoncode))) = S.pCC := by
        rw [show nautyR.width .canoncode = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
      simp only [hv5]
      have hx : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rbx.toNat) = BitVec.ofNat 64 level :=
        rbp_level (by omega) hrbx rfl
      sym =>
      kstep 2
      tactic =>
      refine eventually_weaken _ _ _ _ (fun t ht => ?_) (oseg_ccstore _ S ctx st pre nsp chain
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) level code (by omega) hc hrax
        (by
          show _ = S.pCC + BitVec.ofNat 64 (2 * level)
          simp (config := { zetaDelta := true }) only [hx]
          exact (idx_addr' (x := BitVec.ofNat 64 level) rfl (by omega) (by decide)).symm) hm0)
      obtain ⟨hpc, hregs, hdf, hmem⟩ := ht
      refine ⟨hpc, fp_conv (by ac_rfl) hmem, by rw [hregs], hdf, by rw [hregs]; rfl, by rw [hregs],
        by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs],
        by rw [hregs]⟩

end C

end Track4.Search.Othernode
