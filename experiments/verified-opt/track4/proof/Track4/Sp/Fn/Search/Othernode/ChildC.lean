import Track4.Sp.Fn.Search.Othernode.ChildB
import Track4.Sp.Fn.Search.Firstpath.Fx

/-!
# `othernode0`: after `breakout`, the fixed-point bit (index 330 to 339)

* `oseg_fx0` (330 to 338): `r9d = tv >> 6` (sign-extended), `edx = tv & 63`, `r8 = tcThis`,
  `rsi = rbp` (`ptn`), `rdi = r14` (`lab`).
* `oseg_fx1` (338): `r11 = bit[tv % 64]` from `.rodata`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv nautyBit_addr ofInt_ptr owned_pull)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)
open NautyVerified.Spec (SetRep bitAt)

theorem r15_tv {x : BitVec 64} {tv : Nat} (htv : tv < 2 ^ 31)
    (h : x = BitVec.setWidth 64 (BitVec.ofInt 32 (tv : Int))) : x = BitVec.ofNat 64 tv := by
  rw [h, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section F0
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 330 to 338**: `r9d = tv >> 6`, `edx = tv & 63`, `r8 = tcThis`, `rsi = ptn`,
`rdi = lab`, `movslq %r9d,%r9`. -/
theorem oseg_fx0 (E : Env) (b : OP → Int) (s : MachineData) (X : Mem 64 → Prop) (tv : Nat)
    (htv : tv < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 tv)
    (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 338 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.rsi = s.regs.rbp ∧ t.data.regs.rdi = s.regs.r14 ∧
      t.data.regs.r8.toBitVec = BitVec.ofInt 64 (b .tcThis) ∧
      t.data.regs.rdx.toBitVec = BitVec.ofNat 64 (tv % 64) ∧
      t.data.regs.r9.toBitVec = BitVec.ofNat 64 (tv / 64) ∧
      t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 330⟩ := by
  obtain ⟨F8, h8⟩ := obody_load hm .tcThis
  have htv' : s.regs.r15.toNat = tv := by
    show s.regs.r15.toBitVec.toNat = tv
    rw [hr15, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  sym =>
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · dsimp only
    rw [show OP.tcThis.width = 8 from rfl, ofInt_bytes8]
  · simp (config := { zetaDelta := true }) only [htv', Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show (BitVec.setWidth 64 (BitVec.ofNat 32 tv)).toNat >>> 0 = tv by simp; omega, show (63#32) = BitVec.ofNat 32 63 from rfl,
      and63_ofNat32]
    exact Track4.Sp.Fn.Fmptn.setW_ofNat32 (by omega)
  · simp (config := { zetaDelta := true }) only [htv', Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [setWidth_setWidth32, setWidth_setWidth32, sar6_ofNat32 (by omega)]
    exact Track4.Sp.Fn.signExtend_ofNat32 (by omega)

end F0

section F1
attribute [local instance] chunk019_layout
use_load_rom

/-- **Index 338**: `r11 = bit[tv % 64]` from `.rodata`. -/
theorem oseg_fx1 (s : MachineData) (tv : Nat) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (tv % 64))
    (hT : Tabs s) {P : MachineState → Prop}
    (hK : Eventually (step1 chunk019.toExecutable) P
      ⟨{ s with regs := { s.regs with r11 := ⟨bitAt (tv % 64)⟩ } }, chunk019.toExecutable.addrOf 339⟩) :
    Eventually (step1 chunk019.toExecutable) P ⟨s, chunk019.toExecutable.addrOf 338⟩ := by
  replace hK := Track4.Sp.Fn.Fmptn.Hide.mk hK
  have hj : tv % 64 < 64 := Nat.mod_lt _ (by omega)
  have habs := hT.1.2
  have hbit : RomCells 8 nautyBit bitU 64 s.rom := hT.1.1 ▸ sparse_nautyBit
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrdx, BitVec.setWidth_eq]
    rw [nautyBit_addr hj]
    exact loadInt_none (by decide) (habs (8 * (tv % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrdx, BitVec.setWidth_eq]
    rw [nautyBit_addr hj]
    exact hbit _ hj
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact hK.out

end F1

section F2
attribute [local instance] chunk019_layout

theorem c19a343 : chunk019.toExecutable.addrOf 343 = 0x40279f := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 339 to 343**: `edx = r12d`, `r9 = 8 * (tv / 64)`, `rax = fixedpts + r9`. -/
theorem oseg_fx2a (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (tv : Nat) (htv : tv < n)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (tv / 64))
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 343 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r11 = s.regs.r11 ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = s.regs.r12.toBitVec.setWidth 32 ∧
      t.data.regs.r9.toBitVec = BitVec.ofNat 64 (8 * (tv / 64)) ∧
      t.data.regs.rax.toBitVec = cellAddr 8 S.pF (tv / 64) ∧
      t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 339⟩ := by
  have hS := (NautyStatics.open hm).2.1
  have hnl := hS.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .fixedpts
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show (3 : Nat) < 64 from by decide, show ((3 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a343]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · rw [setWidth_setWidth32]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  · dsimp only
    rw [hr9, BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
    omega
  · have e : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.fixedpts)
        (bssOf S n st nsp (chainHead chain) fr1 NautyF.fixedpts))) = S.pF := by
      rw [show nautyR.width .fixedpts = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
    simp (config := { zetaDelta := true }) only [e, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr9,
      BitVec.shiftLeft_eq_mul_twoPow, cellAddr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
    omega

end F2

section F3
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 343**: `s18 := r9` (the `fixedpts` word offset, across the child call). -/
theorem oseg_fx2b (E : Env) (b : OP → Int) (s : MachineData) (X : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16) (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 344 ∧ t.data.regs = s.regs ∧ t.data.df = s.df ∧
      OBody E (setF b .s18 s.regs.r9.toBitVec.toInt) X t.data)
      ⟨s, chunk019.toExecutable.addrOf 343⟩ := by
  obtain ⟨F4, hf4⟩ := obody_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf4 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt s.dmem _ 8 _ = dm2
  have hm2 : dm2 =⋆ (oframeR E.a).At (setF b .s18 s.regs.r9.toBitVec.toInt) ⋆ (Outer E ⋆ X) := by
    rw [← hA2]
    exact store_at (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
      (obody_store hm .s18 _)
  exact .done _ ⟨rfl, rfl, rfl, hm2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 344**: `fixedpts[tv / 64] |= bit[tv % 64]` (`ADDELEMENT`). -/
theorem oseg_fx2c (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv : Nat) (htv : tv < n)
    (hrax : s.regs.rax.toBitVec = cellAddr 8 S.pF (tv / 64))
    (hr11 : s.regs.r11.toBitVec = bitAt (tv % 64))
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 345 ∧ t.data.regs = s.regs ∧ t.data.df = s.df ∧
      OBody E b (NautyStatics S ctx { st with fixedpts := st.fixedpts.insert tv } pre nsp chain ⋆ Y)
        t.data)
      ⟨s, chunk019.toExecutable.addrOf 344⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨hsi, hS, ws, hws, hm2, hback⟩ := Track4.Sp.Search.Firstpath.statics_fx hm1
  have hnl := hS.nlt
  have hnM := hS.nM
  have hw : tv / 64 < S.M := by omega
  obtain ⟨F, hl⟩ := CellsAt.load hm2 hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at hl ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    try rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide]
    try rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl]
    try simp only [BitVec.add_zero, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    first | exact hrax | exact hrax.symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at hl ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    try rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide]
    try rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl]
    try simp only [BitVec.add_zero, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    first | exact hrax | exact hrax.symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vor _ _
  have hv : vor = ws (tv / 64) ||| bitAt (tv % 64) := by
    simp (config := { zetaDelta := true }) only [words, hr11]
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value vor
  subst hv
  have hm3 := CellsAt.addW hm2 hw
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 8 S.pF (tv / 64)) 8
      (ws (tv / 64) ||| bitAt (tv % 64)).toInt := by
    rw [← hdm]
    refine Track4.Sp.Fn.Breakout.storeInt_congr ?_ rfl
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    try rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide]
    try rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl]
    try simp only [BitVec.add_zero, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
    first | exact hrax | exact hrax.symm
  rw [← hdm'] at hm3
  have hm4 := hback _ _ _ _ (Track4.Sp.setRep_addW hws htv) hm3
  have hm5 : dm =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆
      (NautyStatics S ctx { st with fixedpts := st.fixedpts.insert tv } pre nsp chain ⋆ Y)) :=
    fp_conv (by ac_rfl) hm4
  exact .done _ ⟨rfl, rfl, rfl, hm5⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 345 to 348**: `eax = numcells` (slot `nc`), `s10 := r11` (the bit, across the child
call), `ecx = numcells + 1` (the 32-bit `lea`). -/
theorem oseg_fx2d (E : Env) (b : OP → Int) (s : MachineData) (X : Mem 64 → Prop) (nc : Nat)
    (hnc : nc < 2 ^ 30) (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16)
    (hbnc : b .nc = nc) (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 348 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (nc + 1) ∧
      OBody E (setF b .s10 s.regs.r11.toBitVec.toInt) X t.data)
      ⟨s, chunk019.toExecutable.addrOf 345⟩ := by
  obtain ⟨Fn, hfn⟩ := obody_load hm .nc
  obtain ⟨F3, hf3⟩ := obody_load hm .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfn (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf3 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ (oframeR E.a).At (setF b .s10 s.regs.r11.toBitVec.toInt) ⋆ (Outer E ⋆ X) := by
    rw [← hA1]
    exact store_at (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
      (obody_store hm .s10 _)
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hm1⟩
  dsimp only
  simp only [address_size, show OP.nc.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hbnc,
    BitVec.ofInt_natCast]
  rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 by decide,
    show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.ofInt_toInt, BitVec.add_zero,
    setWidth_setWidth32]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

end F3

section F4
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`call othernode0`** (index 348, with the pad and `m` still pushed: `rsp = E.a - 16`). -/
theorem oseg_oc (E : Env) (b : OP → Int) (s : MachineData) (X : Mem 64 → Prop) (D : Nat)
    (hD : 160 + D ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16)
    (hm : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 349 + -1384 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 24 ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 349) (E.a - BitVec.ofNat 64 24) ⋆
        (Reserve D (E.a - BitVec.ofNat 64 24) ⋆ (Owned 16 (E.a - BitVec.ofNat 64 16) ⋆
          ((oframeR E.a).At b ⋆ (Low E 16 D ⋆ X))))))
      ⟨s, chunk019.toExecutable.addrOf 348⟩ := by
  rw [obody_call E 16 D (by omega) hED'] at hm
  have hm' : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 24) ⋆ (Reserve D (E.a - BitVec.ofNat 64 24) ⋆
      (Owned 16 (E.a - BitVec.ofNat 64 16) ⋆ ((oframeR E.a).At b ⋆ (Low E 16 D ⋆ X)))) := hm
  obtain ⟨bs, hl, h0⟩ := owned_pull hm'
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 24 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 24 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; bv_omega
  clear_value ra; subst hra
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩

end F4

section targets
set_option maxRecDepth 100000

/-- The return address of the child's `call othernode0` (index 348). -/
noncomputable abbrev ocret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 349)

set_option maxHeartbeats 0 in
theorem ocret_target : ocret + -1384 = sparseOthernode0 := by
  rw [sparseOthernode0, ← chunk019_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Sp.Search.Othernode
