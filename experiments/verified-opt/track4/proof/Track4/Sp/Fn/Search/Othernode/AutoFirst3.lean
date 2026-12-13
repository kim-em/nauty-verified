import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB2
import Track4.Sp.Fn.Search.Othernode.LeafAutoB3
import Track4.Sp.Fn.Search.Othernode.Fmseg
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Classify

/-!
# `othernode0`: `maxlevel` and the workspace pointer of the `autoFirst` leaf (464 to 472),
chunk-level (the `autoCanon` versions are `LeafAutoF.oseg_a755`, `LeafAutoG.oseg_a760/a817`)

* `oseg_af464` (464 to `L402943`, 468): `rax = stats`, `maxlevel := level` if larger.
* `oseg_af468` (468): `rsi = fmptr`, `cmp worktop`; to `L402d2c` (703) if full, else 472.
* `oseg_af703` (703 to 472): `fmptr := fmptr - 16 M`, `rsi` the new value.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr owned_pull toBytes8_congr push32
  stackInt_of_cell')
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

namespace AutoFirst3

theorem fstore_bytes {m : Mem 64} {a : BitVec 64} {k : Nat} {v v' : Int} {Q : Mem 64 → Prop}
    (hv : Int.toBytes k v = Int.toBytes k v') (H : m.storeInt a k v' =⋆ Q) : m.storeInt a k v =⋆ Q := by
  unfold Mem.storeInt at H ⊢; rw [hv]; exact H

theorem fshl3 {M : Nat} (hM : M < 2 ^ 31) :
    BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  omega

theorem fsw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

end AutoFirst3

open AutoFirst3

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 464 to `L402943` (468): `rax = stats`, `maxlevel := level` if `level > maxlevel`. -/
theorem oseg_af464 (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (level ml : Nat) (hl : level < 2 ^ 31) (hml : ml < 2 ^ 31)
    (hbs : bs .stats = ptr sb) (hsf : sf .maxlevel = ml)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 468 ∧
      (t.data.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At
        (if level > ml then setF sf .maxlevel level else sf) ⋆ R)) ∧
      t.data.regs.rax.toBitVec = sb ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 464⟩ := by
  have h1 := nautyR.load hm .stats
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  have h2 := (statsR sb).load hm' .maxlevel
  have h2' : s.dmem =⋆ Eq ((Int.toBytes 4 (ml : Int)).At (sb + 0x28#64)) ⋆
      ((statsR sb).rest sf .maxlevel ⋆ (nautyR.At bs ⋆ R)) := by
    rw [← hsf]; exact h2
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (bs .stats))) = sb := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8, hbs]; exact ofInt_ptr _
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a465]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (level ≤ ml) := by
    simp (config := { zetaDelta := true }) only [hb32, Track4.Sp.IO.ofInt_cell4]
    exact cmp_le32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hq : level ≤ ml
  · simp only [hq, decide_true, ite_true]
    rw [if_neg (by omega)]
    exact .done _ ⟨by simp, hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    rw [if_pos (by omega)]
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at h2' (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hv : Int.toBytes 4 (BitVec.ofNat 32 s.regs.rbx.toNat).toInt =
        Int.toBytes 4 ((level : Nat) : Int) := by
      rw [toBytes_toInt (n := 4) (BitVec.ofNat 32 s.regs.rbx.toNat)]
      rw [show (BitVec.ofNat (8 * 4) s.regs.rbx.toNat) = BitVec.ofNat 32 level from hb32,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .done _ ⟨by simp, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    exact fp_conv (by ac_rfl) (store_at (a' := sb + 0x28#64) (by daddr)
      (store_bytes hv ((statsR sb).store hm' .maxlevel _)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402943` (468): `rsi = fmptr`, `cmp worktop`; to `L402d2c` (703) if `fmptr == worktop`
(pair `k = 500`), else 472. -/
theorem oseg_af468 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (ws : BitVec 64)
    (M k : Nat) (hk : k ≤ 500) (hM : M < 2 ^ 25) (hM0 : 0 < M)
    (hf : bs .fmptr = ptr (wsAt ws M k))
    (hw : bs .worktop = ptr (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M))))
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if k = 500 then chunk019.toExecutable.addrOf 703
        else chunk019.toExecutable.addrOf 472) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi.toBitVec = wsAt ws M k ∧
      t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.rax = s.regs.rax ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 468⟩ := by
  have h1 := nautyR.load hm .fmptr
  have h2 := nautyR.load hm .worktop
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .fmptr) (bs .fmptr))) =
      wsAt ws M k := by
    rw [show nautyR.width .fmptr = 8 from rfl, ofInt_bytes8, hf, ofInt_ptr]
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .worktop) (bs .worktop))) =
      ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M)) := by
    rw [show nautyR.width .worktop = 8 from rfl, ofInt_bytes8, hw, ofInt_ptr]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a470]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a471]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hz : fl.zf = decide (k = 500) := by
    simp (config := { zetaDelta := true }) only [hv2, UInt64.toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [cond_z64]
    exact decide_eq_decide.2 (wsAt_eq_top ws hk hM hM0)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hq : k = 500
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp [hq], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402d2c` (703 to 472): the workspace is full, `fmptr := fmptr - 2 M` setwords. -/
theorem oseg_af703 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (ws : BitVec 64)
    (M k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 500) (hM : M < 2 ^ 25)
    (hrcx : s.regs.rsi.toBitVec = wsAt ws M k)
    (hr9 : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 472 ∧
      (t.data.dmem =⋆ nautyR.At (setF bs .fmptr (ptr (wsAt ws M (k - 1)))) ⋆ R) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi.toBitVec = wsAt ws M (k - 1) ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 703⟩ := by
  have h1 := nautyR.load hm .fmptr
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lea_2x _ _ hr9 _ (by decide) _ (by simp)]
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i cnt
  have hc : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hc
  simp only [show ((3:Nat) == 0) = false from rfl, show ((3:Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, ite_true]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a709]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  have h2M : 2 * M < 2 ^ 31 := by omega
  refine .done _ ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine fstore_bytes (v' := ptr (wsAt ws M (k - 1))) (toBytes8_congr ?_)
      (store_at (a' := nautyR.addr .fmptr) ?_ (nautyR.store hm .fmptr _))
    · simp (config := { zetaDelta := true }) only [ofInt_ptr, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, Nat.shiftRight_zero, hrcx, fsw, signExtend_ofNat32' h2M, fshl3 h2M]
      exact wsAt_pred ws hk1 hk hM
    · simp only [address_size, rip_addr, c19a709]; decide
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.shiftRight_zero, hrcx, fsw, signExtend_ofNat32' h2M, fshl3 h2M]
    exact wsAt_pred ws hk1 hk hM

end C

end Track4.Sp.Search.Othernode
