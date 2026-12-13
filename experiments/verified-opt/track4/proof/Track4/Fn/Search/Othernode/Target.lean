import Track4.Fn.Search.Othernode.CmpLib
import Track4.Fn.Search.Othernode.Rip
import Track4.Fn.Search.Othernode.Refproc
/-! # `othernode0`: choosing the target cell, the tests before `maketargetcell` (index 76 to 109).

`oseg_t0` (76-82), `oseg_t1` (83-103: `usernodeproc = 0`, so the call at `0x40237d` is not
reached), `oseg_t2` (230), `oseg_t3` (601), `oseg_t4` (536: `usernodeproc = 0`, so the `jne` to
`0x402360` is not taken). -/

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

theorem nat32_val {a : Nat} (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat).toNat =
      BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem cmp_l32n {a c : Nat} (ha : a < 2 ^ 31) (hc : c < 2 ^ 31) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb != ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt)) = decide (a < c) := by
  rw [cond_l32]
  have e : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 32 x).toInt = x := fun x hx => by
    rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega
  rw [e a ha, e c hc]; simp

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 76 to the `jl` at 82: `tc = -1`; to `L4025a0` (230) if `numcells < n`, else to
`L402349` (83). -/
theorem oseg_t0 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (nc : Nat) (hnc : nc ≤ n) (hb : b .nc = (nc : Int))
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if nc < n then chunk019.toExecutable.addrOf 230 else chunk019.toExecutable.addrOf 83) ∧
      OBody E (setF b .tc (-1)) (NautyStatics S ctx st pre nsp chain ⋆ Y) t.data ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 nc ∧
      t.data.regs.r9.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 n) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 76⟩ := by
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ Y)) :=
    fp_conv (by ac_rfl) hm
  have hnl := (NautyStatics.open hm0).2.1.nlt
  have hm1 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm0 .n
  obtain ⟨F2, h2⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm1 .nc⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a78]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .n = 4 from rfl,
    show bssOf S n st nsp (chainHead chain) fr1 .n = ((n : Nat) : Int) from rfl,
    Track4.IO.ofInt_cell4, show OP.nc.width = 4 from rfl, hb, Track4.IO.ofInt_cell4]
  obtain ⟨F3, h3⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm1 .tc⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hdm1 : dm1 =⋆ (oframeR E.a).At (setF b .tc (-1)) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA]
    exact store_at (by simp only [OP.off]; daddr) (oframe_store hm1 .tc _)
  clear hA
  sym =>
  kstep 3
  tactic =>
  rename_i d fl
  have hjl : (d.msb != (d.toInt !=
      (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 nc)).toNat).toNat).toInt -
        (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat).toNat).toInt)) =
      decide (nc < n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, nat32_val (show nc < 2 ^ 32 by omega),
      nat32_val (show n < 2 ^ 32 by omega)]
    exact cmp_l32n (a := nc) (c := n) (by omega) (by omega)
  clear_value d fl
  simp only [hjl]
  by_cases hlt : nc < n
  · simp only [hlt, decide_true, ite_true]
    exact .done _ ⟨rfl, hdm1, by simp, by show BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
        (BitVec.ofNat 32 n)).toNat).toNat) = _; rw [nat32_val (by omega)], rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hlt, decide_false, ite_false]
    exact .done _ ⟨rfl, hdm1, by simp, by show BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
        (BitVec.ofNat 32 n)).toNat).toNat) = _; rw [nat32_val (by omega)], rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402349` (83) to `L402389` (103): `usernodeproc = 0`, so the `je` is taken and the call
at `0x40237d` is not reached. -/
theorem oseg_t1 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 103 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rax = s.regs.rax ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 83⟩ := by
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .usernodeproc
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a85]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .usernodeproc = 8 from rfl,
    show bssOf S n st nsp (chainHead chain) fr1 .usernodeproc = 0 from rfl]
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 64) = true := rfl
  clear_value x
  simp only [hz, ite_true]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eq32n {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 c) == BitVec.zero 32) = decide (a = c) := by
  rw [cond_z32]
  refine decide_eq_decide.2 ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  simp at this; omega

theorem msb_ofInt32 {x : Int} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    (BitVec.ofInt 32 x).msb = decide (x < 0) := by
  have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4025a0` (230): to `L402b7a` (601) if `eqlev_first = level`, else (`getcanon = 1`) to
`L402a77` (536). -/
theorem oseg_t2 (s : MachineData) {n : Nat} (level eqlev : Nat) (hl : level < 2 ^ 31)
    (he : eqlev < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 eqlev)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = 1#32) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if level = eqlev then chunk019.toExecutable.addrOf 601
        else chunk019.toExecutable.addrOf 536) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem ∧ t.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 230⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i d fl
  have hz : (d == BitVec.zero 32) = decide (level = eqlev) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hrcx]
    exact eq32n (a := level) (c := eqlev) (by omega) (by omega)
  clear_value d
  simp only [hz]
  by_cases hq : level = eqlev
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    sym =>
    kstep 2
    tactic =>
    rename_i x _
    have hz2 : (x == BitVec.zero 32) = false := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsi]; rfl
    clear_value x
    simp only [hz2, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402b7a` (601): `getcanon = 1`; to `L402a85` (540) if `comp_canon ≥ 0`, else `L402b8c` (607). -/
theorem oseg_t3 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = 1#32)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.data.dmem = s.dmem ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.pc = (if st.compCanon < 0 then chunk019.toExecutable.addrOf 607
        else chunk019.toExecutable.addrOf 540))
      ⟨s, chunk019.toExecutable.addrOf 601⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hsc := hsi.scalars
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .compCanon
  have hcc : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .compCanon)
      (bssOf S n st nsp (chainHead chain) fr1 .compCanon))) = BitVec.ofInt 32 st.compCanon := by
    rw [show nautyR.width .compCanon = 4 from rfl, Track4.ofInt_ofBytes_toBytes 32 4 rfl]; rfl
  sym =>
  kstep 3
  tactic =>
  rename_i x _
  have hz2 : (x == BitVec.zero 32) = false := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi]; rfl
  clear_value x
  simp only [hz2, Bool.false_eq_true, ite_false]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a605]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 : st.compCanon = -1 ∨ st.compCanon = 0 ∨ st.compCanon = 1 := by omega
  rcases h3 with h | h | h
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = true := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [h]⟩
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = false := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [h]⟩
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = false := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [h]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402a77` (536): to `L402a85` (540) if `comp_canon ≥ 0`; else `L402c2c`, where
`usernodeproc = 0`, so the `jne` to `0x402360` is not taken, and on to `L4023a3` (109). -/
theorem oseg_t4 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.data.dmem = s.dmem ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r8 = s.regs.r8 ∧ (0 ≤ st.compCanon → t.data.regs.r9 = s.regs.r9) ∧
      t.pc = (if st.compCanon < 0 then chunk019.toExecutable.addrOf 109
        else chunk019.toExecutable.addrOf 540))
      ⟨s, chunk019.toExecutable.addrOf 536⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hsc := hsi.scalars
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .compCanon
  have hcc : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .compCanon)
      (bssOf S n st nsp (chainHead chain) fr1 .compCanon))) = BitVec.ofInt 32 st.compCanon := by
    rw [show nautyR.width .compCanon = 4 from rfl, Track4.ofInt_ofBytes_toBytes 32 4 rfl]; rfl
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a538]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 : st.compCanon = -1 ∨ st.compCanon = 0 ∨ st.compCanon = 1 := by omega
  rcases h3 with h | h | h
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = true := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_True']
    obtain ⟨fu, Fu, hu⟩ := NautyStatics.load hm .usernodeproc
    sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a648]
      exact sep_at hu (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rw [show nautyR.width .usernodeproc = 8 from rfl,
      show bssOf S n st nsp (chainHead chain) fu .usernodeproc = 0 from rfl]
    sym =>
    kstep 3
    tactic =>
    rename_i y _
    have hy : (y == BitVec.zero 64) = true := rfl
    clear_value y
    simp only [hy, Bool.not_true, Bool.false_eq_true, ite_false]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by intro h'; rw [h] at h'; omega,
      by simp [h]⟩
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = false := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, by simp [h]⟩
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = false := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, by simp [h]⟩

end C
end Track4.Search.Othernode
