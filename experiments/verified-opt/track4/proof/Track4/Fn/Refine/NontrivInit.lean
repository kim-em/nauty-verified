import Track4.Fn.Refine.NontrivHead

/-!
# The nontrivial pass: the count window's start

`L408041` to `L4080c0`: the first member's count `count[cell1] = cnt`, `bucket[cnt] = 1`,
`cell1 ≤ cell2 - 1` (`jg` not taken), and the member loop's frame (`0x08 = bucket`,
`0x9c = cell2 - 1 - cell1`, `0x10 = &count[cell1 + 1]`, `0x90 = 4 cell1 + 4`, `0x74 = cell2`,
`0x38 = &lab[cell2 + 1]`); `r12d = ecx = cnt` (the window `[bmin, bmax]`) and
`r14 = &lab[cell1 + 1]`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt popCount)
open Track4.NautyState (setF)

theorem nt_cst {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V)
    (habs : Absent bitTbl 512 m) {i : Nat} (hi : i < P.n) {a : BitVec 64}
    (ha : a = cellAddr 4 P.pcnt i) {k : Nat} (hk : k = 4) (v : Int) :
    (m.storeInt a k v =⋆ Body P { V with cnt := upd V.cnt i v }) ∧
      Absent bitTbl 512 (m.storeInt a k v) := by
  subst ha hk
  obtain ⟨F, hF⟩ := cnt_load hm hi
  exact ⟨cnt_store hm hi v, habs.store hF (Int.toBytes_length _ _) v⟩

theorem nt_bst {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V)
    (habs : Absent bitTbl 512 m) {i : Nat} (hi : i < P.n + 2) {a : BitVec 64}
    (ha : a = cellAddr 4 P.pB i) {k : Nat} (hk : k = 4) (v : Int) :
    (m.storeInt a k v =⋆ Body P { V with bk := upd V.bk i v }) ∧
      Absent bitTbl 512 (m.storeInt a k v) := by
  subst ha hk
  obtain ⟨F, hF⟩ := bk_load hm hi
  exact ⟨bk_store hm hi v, habs.store hF (Int.toBytes_length _ _) v⟩

theorem nt_idx4 (a : BitVec 64) (c : Nat) :
    a + BitVec.ofNat 64 c * BitVec.ofInt 64 ((4 : Nat) : Int) = cellAddr 4 a c := by
  simp only [cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have : ((4 : Nat) : Int) % ((2 ^ 64 : Nat) : Int) = 4 := by decide
  rw [this]
  show _ = _
  have e : Int.toNat 4 = 4 := rfl
  rw [e]
  omega

theorem nt_sub32 {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem nt_idx1 (a : BitVec 64) (c : Nat) :
    a + BitVec.ofNat 64 (4 * c) * BitVec.ofInt 64 ((1 : Nat) : Int) = cellAddr 4 a c := by
  simp only [cellAddr]
  congr 1
  have : BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 := rfl
  rw [this, BitVec.mul_one]

theorem nt_cell4_off (a : BitVec 64) (c : Nat) :
    a + BitVec.ofNat 64 (4 * c + 4) = cellAddr 4 a (c + 1) := by
  simp only [cellAddr]; congr 2

theorem nt_cell4_lea (a : BitVec 64) (k : Nat) :
    a + 8#64 + BitVec.ofNat 64 k * BitVec.ofInt 64 ((4 : Nat) : Int) = cellAddr 4 a (k + 2) := by
  rw [nt_idx4]
  simp only [cellAddr]
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat (n := 64) 8 (4 * k)]
  congr 2
  omega

/-- The counts and buckets after the first member: `count[cell1] = cnt`, `bucket[cnt] = 1`. -/
def ntV4a (V : BV) (c1 c0 : Nat) : BV := { V with cnt := upd V.cnt c1 c0, bk := upd V.bk c0 1 }

section
variable [WellFormedLayout refineProg]

/-- The frame after `L408041`'s first stores (`0x08 = bucket`, `0x9c = cell2 - 1 - cell1`). -/
def ntV4b (V : BV) (P : RP) (c1 e c0 : Nat) : BV :=
  { ntV4a V c1 c0 with fr := setF (setF V.fr .s08 P.pB.toInt) .s9c (BitVec.ofNat 32 (e - 1 - c1)).toInt }

/-- What `L408041`'s first half leaves at `L40808d`'s `add 0x68(%rsp),%rax`. -/
structure H4aOut (P : RP) (V : BV) (c1 e c0 : Nat) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P (ntV4b V P c1 e c0)
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rbx, .rcx, .rdi, .r10] s s1
  rax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (e - 1 - c1)
  rbx : s1.regs.rbx.toBitVec = BitVec.ofNat 64 c1
  rcx : s1.regs.rcx.toBitVec = cellAddr 4 P.pcnt (c1 + 1)
  rdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * c1 + 4)
  r10 : s1.regs.r10.toBitVec = P.pl

set_option maxHeartbeats 4000000 in
/-- `L408041` to `L40808d`: `count[cell1] = cnt`, `bucket[cnt] = 1`, `cell1 ≤ cell2 - 1` (`jg` at
`L408068` not taken), `0x08 = bucket`, `0x9c = cell2 - 1 - cell1`. -/
theorem nt_h4a (P : RP) (V : BV) (c1 e c0 : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (hc1e : c1 < e) (hen : e < P.n) (hnlt : P.n < 1073741824) (hc0 : c0 ≤ P.n)
    (hrbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 c0)
    (hr12 : s.regs.r12.toBitVec = P.pB)
    (h80 : BitVec.ofInt 64 (V.fr .s80) = P.pcnt)
    (h40 : BitVec.ofInt 64 (V.fr .s40) = BitVec.ofNat 64 (4 * c1))
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (h5c : BitVec.ofInt 32 (V.fr .s5c) = BitVec.ofNat 32 (e - 1))
    (h48 : BitVec.ofInt 64 (V.fr .s48) = P.pl)
    (hk : ∀ s1 : MachineData, H4aOut P V c1 e c0 s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 205⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 188⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hrbp, nt_sext c0 (by omega)]
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, hr12, nt_idx4]
  obtain ⟨F80, hF80⟩ := fr_load hm .s80
  obtain ⟨F40, hF40⟩ := fr_load hm .s40
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF80 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF40 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, h80, h40, h18]
  obtain ⟨Fc, hFc⟩ := cnt_load hm (show c1 < P.n by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFc ?_
    kaddr; simp only [nt_idx1]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm
  simp only [nt_u32, hrbp, toInt_ofNat32 (show c0 < 2 ^ 31 by omega)] at hdm
  obtain ⟨hm1, habs1⟩ : (dm =⋆ Body P { V with cnt := upd V.cnt c1 c0 }) ∧ Absent bitTbl 512 dm := by
    rw [← hdm]
    exact nt_cst hm habs (show c1 < P.n by omega) (by kaddr; simp only [nt_idx1]) rfl _
  clear hdm
  obtain ⟨Fb, hFb⟩ := bk_load hm1 (show c0 < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P (ntV4a V c1 c0)) ∧ Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_bst hm1 habs1 (show c0 < P.n + 2 by omega) (by kaddr) rfl _
  clear hdm
  obtain ⟨F5c, hF5c⟩ := fr_load hm2 .s5c
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF5c ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, ntV4a, h5c, nt_sw64 (show e - 1 < 2 ^ 32 by omega),
    nt_sw64 (show c1 < 2 ^ 32 by omega)]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  have hc : (!st.zf && st.sf == st.of) = false := by
    rw [← hst]; simp only; rw [cond_g32]
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, nt_sw32]
    rw [toInt_ofNat32 (show e - 1 < 2 ^ 31 by omega), toInt_ofNat32 (show c1 < 2 ^ 31 by omega)]
    simp only [decide_eq_false_iff_not]; omega
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  try simp only [Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  rename_i vd sd
  have hvd : vd = BitVec.ofNat 64 (4 * c1 + 4) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.ofNat_add_ofNat]
  clear_value vd sd
  subst hvd
  sym =>
  kstep 1
  tactic =>
  rename_i vs ss
  have hvs : vs = BitVec.ofNat 32 (e - 1 - c1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      nt_sw32]
    exact nt_sub32 (by omega) (by omega)
  clear_value vs ss
  subst hvs
  simp only [nt_sw64 (show e - 1 - c1 < 2 ^ 32 by omega)]
  obtain ⟨F48, hF48⟩ := fr_load hm2 .s48
  obtain ⟨F08, hF08⟩ := fr_load hm2 .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF48 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  simp only [ofNat_toNat_bv, hr12] at hdm
  obtain ⟨hm3, habs3⟩ : (dm3 =⋆ Body P { ntV4a V c1 c0 with fr := setF V.fr .s08 P.pB.toInt }) ∧
      Absent bitTbl 512 dm3 := by
    rw [← hdm]
    exact nt_fst hm2 habs2 .s08 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, ntV4a, h48]
  sym =>
  kstep 1
  tactic =>
  rename_i vc sc
  have hvc : vc = cellAddr 4 P.pcnt (c1 + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, nt_cell4_off]
  clear_value vc sc
  subst hvc
  obtain ⟨F9c, hF9c⟩ := fr_load hm3 .s9c
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF9c ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm4
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, nt_sw32] at hdm
  obtain ⟨hm4, habs4⟩ : (dm4 =⋆ Body P (ntV4b V P c1 e c0)) ∧
      Absent bitTbl 512 dm4 := by
    rw [← hdm]
    exact nt_fst hm3 habs3 .s9c (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  exact hk'.out _ ⟨hm4, habs4, rfl, rfl, by regk, rfl, rfl, rfl, rfl, rfl⟩

/-- The member loop's frame: `0x10 = &count[cell1 + 1]`, `0x90 = 4 cell1 + 4`, `0x74 = cell2`,
`0x38 = &lab[cell2 + 1]`. -/
def ntV4c (V : BV) (P : RP) (c1 e : Nat) : BV :=
  { V with fr := setF (setF (setF (setF V.fr .s10 (cellAddr 4 P.pcnt (c1 + 1)).toInt) .s90 (BitVec.ofNat 64 (4 * c1 + 4)).toInt) .s74 (BitVec.ofNat 32 e).toInt) .s38 (cellAddr 4 P.pl (e + 1)).toInt }

/-- What `L408041`'s second half leaves at the member loop `L4080c0`. -/
structure H4bOut (P : RP) (V : BV) (c1 e c0 : Nat) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P (ntV4c V P c1 e)
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rcx, .r10, .r12, .r14] s s1
  rax : s1.regs.rax.toBitVec = cellAddr 4 P.pl (e + 1)
  rcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 c0
  r12 : s1.regs.r12.toBitVec = BitVec.ofNat 64 c0
  r14 : s1.regs.r14.toBitVec = cellAddr 4 P.pl (c1 + 1)

set_option maxHeartbeats 4000000 in
/-- `L40808d` to `L4080c0`: `rax = cell2 - 1`, `r12d = ecx = cnt`, `r14 = &lab[cell1 + 1]` and the
member loop's frame. -/
theorem nt_h4b (P : RP) (V : BV) (c1 e c0 : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (hc1e : c1 < e) (hen : e < P.n) (hnlt : P.n < 1073741824) (hc0 : c0 ≤ P.n)
    (hrbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 c0)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 e)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (e - 1 - c1))
    (hrcx : s.regs.rcx.toBitVec = cellAddr 4 P.pcnt (c1 + 1))
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * c1 + 4))
    (hr10 : s.regs.r10.toBitVec = P.pl)
    (h68 : BitVec.ofInt 64 (V.fr .s68) = BitVec.ofNat 64 c1)
    (ha8 : BitVec.ofInt 64 (V.fr .sa8) = P.pl + 8#64)
    (hk : ∀ s1 : MachineData, H4bOut P V c1 e c0 s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 217⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 205⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F68, hF68⟩ := fr_load hm .s68
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF68 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h68, hrax, BitVec.ofNat_add_ofNat,
    show c1 + (e - 1 - c1) = e - 1 by omega]
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hrbp, nt_sw64 (show c0 < 2 ^ 32 by omega)]
  obtain ⟨F10, hF10⟩ := fr_load hm .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  simp only [ofNat_toNat_bv, hrcx] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with fr := setF V.fr .s10 (cellAddr 4 P.pcnt (c1 + 1)).toInt }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_fst hm habs .s10 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  obtain ⟨Fa8, hFa8⟩ := fr_load hm1 .sa8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa8 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte, ofInt_ofBytes_toBytes 64 8 rfl, ha8]
  sym =>
  kstep 1
  tactic =>
  rename_i vr sr
  have hvr : vr = cellAddr 4 P.pl (c1 + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      hrdi, hr10]
    first | exact nt_cell4_off _ _ | (rw [BitVec.add_comm]; exact nt_cell4_off _ _)
  clear_value vr sr
  subst hvr
  obtain ⟨F90, hF90⟩ := fr_load hm1 .s90
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF90 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  simp only [ofNat_toNat_bv, hrdi] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P { V with fr := setF (setF V.fr .s10 (cellAddr 4 P.pcnt (c1 + 1)).toInt) .s90 (BitVec.ofNat 64 (4 * c1 + 4)).toInt }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_fst hm1 habs1 .s90 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
    ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, nt_cell4_lea, show e - 1 + 2 = e + 1 by omega]
  obtain ⟨F74, hF74⟩ := fr_load hm2 .s74
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF74 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  simp only [nt_u32, hr14, nt_sw32] at hdm
  obtain ⟨hm3, habs3⟩ : (dm3 =⋆ Body P { V with fr := setF (setF (setF V.fr .s10 (cellAddr 4 P.pcnt (c1 + 1)).toInt) .s90 (BitVec.ofNat 64 (4 * c1 + 4)).toInt) .s74 (BitVec.ofNat 32 e).toInt }) ∧
      Absent bitTbl 512 dm3 := by
    rw [← hdm]
    exact nt_fst hm2 habs2 .s74 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 2
  tactic =>
  simp only [nt_u32, hrbp, nt_sw64 (show c0 < 2 ^ 32 by omega)]
  obtain ⟨F38, hF38⟩ := fr_load hm3 .s38
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF38 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm4
  simp only [ofNat_toNat_bv] at hdm
  obtain ⟨hm4, habs4⟩ : (dm4 =⋆ Body P (ntV4c V P c1 e)) ∧ Absent bitTbl 512 dm4 := by
    rw [← hdm]
    exact nt_fst hm3 habs3 .s38 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  refine hk'.out _ ⟨hm4, habs4, rfl, rfl, by regk, rfl, rfl, rfl, ?_⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What the member loop's head leaves at the popcount loop `L4080e0`. -/
structure M0Out (P : RP) (v : Nat) (s s1 : MachineData) : Prop where
  dmem : s1.dmem = s.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rbx, .rdi] s s1
  rax : s1.regs.rax.toBitVec = BitVec.ofNat 64 0
  rbx : s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 0
  rdi : s1.regs.rdi.toBitVec = cellAddr 8 P.g (P.M * v)

set_option maxHeartbeats 4000000 in
/-- `L4080c0`: the member `v = lab[i]` (`r14 = &lab[i]`), its row address, `m - 1 ≥ 0` (`js` at
`L4080d1` not taken), to the popcount loop `L4080e0`. -/
theorem nt_m0 (P : RP) (V : BV) (i v : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (hi : i < P.n) (hnlt : P.n < 1073741824) (hMlt : P.M < 33554432)
    (hr14 : s.regs.r14.toBitVec = cellAddr 4 P.pl i)
    (hv : V.lab i = (v : Int)) (hvn : v < P.n)
    (h28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (8 * P.M))
    (h30 : BitVec.ofInt 64 (V.fr .s30) = P.g)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hk : ∀ s1 : MachineData, M0Out P v s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 226⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 217⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨Fl, hFl⟩ := lab_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; rw [hr14]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hv, BitVec.ofInt_natCast, nt_sext v (by omega)]
  obtain ⟨F28, hF28⟩ := fr_load hm .s28
  obtain ⟨F30, hF30⟩ := fr_load hm .s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF28 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro f1 f2 f3 f4
  simp only [ofNat_toNat_bv, RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h28]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF30 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h30]
  rw [nt_row_addr P.g P.M v]
  sym =>
  kstep 1
  tactic =>
  rename_i vt af
  have hvt : vt = BitVec.ofNat 32 (P.M - 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr15, BitVec.and_self]
  clear_value vt
  subst hvt
  have hsf : (BitVec.ofNat 32 (P.M - 1)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    omega
  refine gen_status _ _ fun st hst => ?_
  have hsf' : st.sf = false := by rw [← hst]; exact hsf
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hsf', Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 3
  tactic =>
  refine hk'.out _ ⟨rfl, rfl, rfl, by regk, ?_, ?_, rfl⟩
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl

end

end Track4.Fn.RefineP
