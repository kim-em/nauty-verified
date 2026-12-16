import Track4.Sp.Fn.Search.Othernode.Better
import Track4.Shared.Fn.Refine1.PlaceQuad

/-!
# `othernode0`: the better leaf's chunk segments

* `oseg_b5` (`L402492`, 170 to 186): `canoncode[level+1] := 0x7fff`, `gca_canon`, `eqlev_canon`,
  `canonlevel := level`, `comp_canon := 0`, `samerows := sr` (the frame slot); `getcanon = 1`, so
  the `je` at `0x40252b` is not taken.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- The five scalar stores of the install (170 to 186), on nauty.c's statics. -/
def oinstB (bs : NautyF → Int) (level : Nat) (sr : Int) : NautyF → Int :=
  setF (setF (setF (setF (setF bs .gcaCanon level) .eqlevCanon level) .canonlevel level)
    .compCanon 0) .samerows sr

theorem bsc2 : BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 := rfl

macro "bsaddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
  Track4.Sp.Fn.ofInt_toInt_mul, Track4.Sp.Fn.ofInt_zero64, Track4.Sp.Fn.ofInt_disp_zero, BitVec.add_zero,
  bsc2] <;> bv_omega))

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a172 : chunk019.toExecutable.addrOf 172 = 0x4024e9 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a175 : chunk019.toExecutable.addrOf 175 = 0x4024f7 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a177 : chunk019.toExecutable.addrOf 177 = 0x402501 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a181 : chunk019.toExecutable.addrOf 181 = 0x402513 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a182 : chunk019.toExecutable.addrOf 182 = 0x402519 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a183 : chunk019.toExecutable.addrOf 183 = 0x402523 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a184 : chunk019.toExecutable.addrOf 184 = 0x402529 := by decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402492` (170 to 178): `canoncode[level+1] := 0x7fff`, `gca_canon := level`, `edi = getcanon`. -/
theorem oseg_b5a (E : Env) (b : OP → Int) (s : MachineData) (bs : NautyF → Int)
    (K : Mem 64 → Prop) (n : Nat) (pCC : BitVec 64) (vcc : Nat → Int) (level : Nat)
    (hl : level < 2 ^ 31) (hln : level ≤ n)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hbcc : bs .canoncode = ptr pCC) (hbg : bs .getcanon = 1)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ (CellsAt 2 pCC vcc (n + 2) ⋆ ((oframeR E.a).At b ⋆ K))) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 178 ∧
      (t.data.dmem =⋆ nautyR.At (setF bs .gcaCanon level) ⋆
        (CellsAt 2 pCC (upd vcc (level + 1) 32767) (n + 2) ⋆ ((oframeR E.a).At b ⋆ K))) ∧
      t.data.regs.rdi.toBitVec.setWidth 32 = 1#32 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 170⟩ := by
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hsx : (BitVec.ofNat 32 s.regs.rbx.toNat).signExtend 64 = BitVec.ofNat 64 level := by
    rw [hb32]; exact signExtend_ofNat32' hl
  have hv4 : ∀ x : BitVec 32, x = BitVec.ofNat 32 level →
      Int.toBytes 4 x.toInt = Int.toBytes 4 ((level : Nat) : Int) := by
    intro x hx
    rw [toBytes_toInt (n := 4) x]
    rw [show x = BitVec.ofNat 32 level from hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 := nautyR.load hm .canoncode
  have h2 := nautyR.load hm .getcanon
  have h3 := nautyR.load hm .gcaCanon
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a172]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canoncode) (bs .canoncode))) =
      pCC := by
    rw [show nautyR.width .canoncode = 8 from rfl, ofInt_bytes8, hbcc]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a175]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .getcanon) (bs .getcanon))) =
      1#32 := by
    rw [show nautyR.width .getcanon = 4 from rfl, hbg]; decide
  simp only [hv2]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a177]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ nautyR.At (setF bs .gcaCanon level) ⋆
      (CellsAt 2 pCC vcc (n + 2) ⋆ ((oframeR E.a).At b ⋆ K)) := by
    rw [← hA]
    exact store_at (a' := nautyR.addr .gcaCanon) (by simp only [address_size, rip_addr, c19a177]; decide)
      (store_bytes (hv4 _ hb32) (nautyR.store hm .gcaCanon _))
  clear hA
  have hm1' : dm1 =⋆ CellsAt 2 pCC vcc (n + 2) ⋆
      (nautyR.At (setF bs .gcaCanon level) ⋆ ((oframeR E.a).At b ⋆ K)) := fp_conv (by ac_rfl) hm1
  obtain ⟨F4, h4⟩ := CellsAt.load hm1' (i := level + 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h4 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hsx, bsc2]
    bsaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hB : Mem.storeInt dm1 _ 2 _ = dm2
  have hm2 : dm2 =⋆ nautyR.At (setF bs .gcaCanon level) ⋆
      (CellsAt 2 pCC (upd vcc (level + 1) 32767) (n + 2) ⋆ ((oframeR E.a).At b ⋆ K)) := by
    rw [← hB]
    refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 2 pCC (level + 1)) ?_
      (Track4.Sp.Search.Firstpath.storeInt_val ?_ (CellsAt.store hm1' (i := level + 1) (by omega) 32767)))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hsx, bsc2]
      bsaddr
    · first | (simp (config := { zetaDelta := true }); done) | (simp (config := { zetaDelta := true }); rfl) | decide
  clear hB
  exact .done _ ⟨rfl, hm2, by first | rfl | decide | simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- 178 to 186: `eqlev_canon`, `canonlevel := level`, `comp_canon := 0`, `samerows := sr`; the
`je` on `getcanon` (`edi = 1`) is not taken. -/
theorem oseg_b5b (E : Env) (b : OP → Int) (s : MachineData) (bs : NautyF → Int)
    (K : Mem 64 → Prop) (n : Nat) (pCC : BitVec 64) (vcc : Nat → Int) (level : Nat)
    (hl : level < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = 1#32)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ (CellsAt 2 pCC vcc (n + 2) ⋆ ((oframeR E.a).At b ⋆ K))) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 186 ∧
      (t.data.dmem =⋆ nautyR.At (setF (setF (setF (setF bs .eqlevCanon level) .canonlevel level)
        .compCanon 0) .samerows (b .sr)) ⋆
        (CellsAt 2 pCC vcc (n + 2) ⋆ ((oframeR E.a).At b ⋆ K))) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 178⟩ := by
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hrdi' : BitVec.ofNat 32 s.regs.rdi.toNat = 1#32 := by
    rw [show s.regs.rdi.toNat = s.regs.rdi.toBitVec.toNat from rfl]; bv_omega
  have hv4 : ∀ x : BitVec 32, x = BitVec.ofNat 32 level →
      Int.toBytes 4 x.toInt = Int.toBytes 4 ((level : Nat) : Int) := by
    intro x hx
    rw [toBytes_toInt (n := 4) x]
    rw [show x = BitVec.ofNat 32 level from hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm' : s.dmem =⋆ (oframeR E.a).At b ⋆ (nautyR.At bs ⋆
      (CellsAt 2 pCC (vcc) (n + 2) ⋆ K)) := fp_conv (by ac_rfl) hm
  have h5 := oframe_load hm' .sr
  have h6 := nautyR.load hm .eqlevCanon
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h5 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a181]
    exact sep_at h6 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hC : Mem.storeInt s.dmem _ 4 _ = dm3
  have hm3 : dm3 =⋆ nautyR.At (setF bs .eqlevCanon level) ⋆
      (CellsAt 2 pCC (vcc) (n + 2) ⋆ ((oframeR E.a).At b ⋆ K)) := by
    rw [← hC]
    exact store_at (a' := nautyR.addr .eqlevCanon) (by simp only [address_size, rip_addr, c19a181]; decide)
      (store_bytes (hv4 _ hb32) (nautyR.store hm .eqlevCanon _))
  clear hC
  have h7 := nautyR.load hm3 .canonlevel
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a182]
    exact sep_at h7 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hD : Mem.storeInt dm3 _ 4 _ = dm4
  have hm4 : dm4 =⋆ nautyR.At (setF (setF bs .eqlevCanon level)
      .canonlevel level) ⋆
      (CellsAt 2 pCC (vcc) (n + 2) ⋆ ((oframeR E.a).At b ⋆ K)) := by
    rw [← hD]
    exact store_at (a' := nautyR.addr .canonlevel) (by simp only [address_size, rip_addr, c19a182]; decide)
      (store_bytes (hv4 _ hb32) (nautyR.store hm3 .canonlevel _))
  clear hD
  have h8 := nautyR.load hm4 .compCanon
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a183]
    exact sep_at h8 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hE : Mem.storeInt dm4 _ 4 _ = dm5
  have hm5 : dm5 =⋆ nautyR.At (setF (setF (setF bs .eqlevCanon level)
      .canonlevel level) .compCanon 0) ⋆
      (CellsAt 2 pCC (vcc) (n + 2) ⋆ ((oframeR E.a).At b ⋆ K)) := by
    rw [← hE]
    exact store_at (a' := nautyR.addr .compCanon) (by simp only [address_size, rip_addr, c19a183]; decide)
      (store_bytes (by decide) (nautyR.store hm4 .compCanon _))
  clear hE
  have h9 := nautyR.load hm5 .samerows
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a184]
    exact sep_at h9 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hF : Mem.storeInt dm5 _ 4 _ = dm6
  have hm6 : dm6 =⋆ nautyR.At (setF (setF (setF (setF bs .eqlevCanon level) .canonlevel level)
      .compCanon 0) .samerows (b .sr)) ⋆
      (CellsAt 2 pCC (vcc) (n + 2) ⋆ ((oframeR E.a).At b ⋆ K)) := by
    rw [← hF]
    exact store_at (a' := nautyR.addr .samerows) (by simp only [address_size, rip_addr, c19a184]; decide)
      (store_bytes (v' := b .sr) (by
        rw [show ∀ x : BitVec 32, BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 x).toNat).toNat = x
          from fun x => by bv_omega, show OP.sr.width = 4 from rfl]
        first | done | exact Track4.Fn.Refine1.Place.qtoBytes_ofInt_ofBytes 4 _ (Int.toBytes_length _ _))
        (nautyR.store hm5 .samerows _))
  clear hF
  sym =>
  kstep 2
  tactic =>
  simp (config := { zetaDelta := true }) [Track4.Sp.Fn.ofNat_toNat_u64, hrdi, hrdi']
  sym =>
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, hm6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `L402492` (170 to 186): the install's `canoncode` sentinel and scalar statics. -/
theorem oseg_b5 (E : Env) (b : OP → Int) (s : MachineData) (bs : NautyF → Int)
    (K : Mem 64 → Prop) (n : Nat) (pCC : BitVec 64) (vcc : Nat → Int) (level : Nat)
    (hl : level < 2 ^ 31) (hln : level ≤ n)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hbcc : bs .canoncode = ptr pCC) (hbg : bs .getcanon = 1)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ (CellsAt 2 pCC vcc (n + 2) ⋆ ((oframeR E.a).At b ⋆ K))) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 186 ∧
      (t.data.dmem =⋆ nautyR.At (oinstB bs level (b .sr)) ⋆
        (CellsAt 2 pCC (upd vcc (level + 1) 32767) (n + 2) ⋆ ((oframeR E.a).At b ⋆ K))) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 170⟩ := by
  refine eventually_trans _ _ _ _ (oseg_b5a E b s bs K n pCC vcc level hl hln hrbx hbcc hbg hm)
    fun ⟨t, pc⟩ ⟨hpc, hm1, hdi, e1, e2, e3, e4, e5, e6, e7, e8⟩ => ?_
  simp only at hpc; subst hpc
  refine eventually_weaken _ _ _ _ (fun u ⟨h1, h2, f1, f2, f3, f4, f5, f6, f7, f8⟩ =>
    ⟨h1, h2, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6,
      f7.trans e7, f8.trans e8⟩) (oseg_b5b E b t _ K n pCC _ level hl (by rw [e1]; exact hrsp)
      (by rw [e3]; exact hrbx) hdi hm1)

end C
end Track4.Sp.Search.Othernode
