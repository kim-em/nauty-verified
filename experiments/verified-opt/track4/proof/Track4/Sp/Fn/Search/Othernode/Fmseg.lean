import Track4.Sp.Fn.Search.Othernode.Ret
import Track4.Sp.Fn.Search.Othernode.Autos
import Track4.Sp.Fn.Search.Othernode.Rip3

/-!
# `othernode0`: the `fmptn` block of the prune tail (index 252 to 274), chunk-level

nauty.c's `fmptn(lab, ptn, noncheaplevel, fmptr, fmptr + M, M, n); fmptr += 2 * M`, after
`if (fmptr == worktop) fmptr -= 2 * M` (HexGraphIso's `pushAuto` of a full workspace).
The segments work on nauty.c's statics as a region `nautyR.At bs` with any frame.
* `oseg_f0` (252): `rcx = fmptr`, `r9d = m`; to `L402af3` (569) if `fmptr == worktop`, else 256.
* `oseg_f1` (569 to 256): `fmptr := fmptr - 16 M`, `rcx` the new value.
* `oseg_f2` (256 to `fmptn`'s entry): the stack argument `n`, the registers, `r15d := 1`.
* `oseg_f3` (266 to 274): the two pops, `fmptr += 16 M`, `edx = noncheaplevel`.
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

/-- The workspace pointer of pair `k`. -/
abbrev wsAt (ws : BitVec 64) (M k : Nat) : BitVec 64 := ws + BitVec.ofNat 64 (8 * (2 * M * k))

theorem wsAt_eq_top (ws : BitVec 64) {M k : Nat} (hk : k ≤ 500) (hM : M < 2 ^ 25) (hM0 : 0 < M) :
    (wsAt ws M k = ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M))) ↔ k = 500 := by
  have h1 : 8 * (2 * M * k) ≤ 8 * (2 * M * 500) :=
    Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hk)
  have h2 : 8 * (2 * M * 500) < 2 ^ 64 := by omega
  have e : 8 * (2 * wsPairs * M) = 8 * (2 * M * 500) := by
    simp only [wsPairs]; rw [Nat.mul_right_comm 2 500 M]
  simp only [wsAt]; rw [e]
  constructor
  · intro h
    have h3 : 8 * (2 * M * k) = 8 * (2 * M * 500) := by
      generalize 8 * (2 * M * k) = X at h h1
      generalize 8 * (2 * M * 500) = Y at h h1 h2
      bv_omega
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 * M by omega)
      (Nat.eq_of_mul_eq_mul_left (show 0 < 8 by decide) h3)
  · intro h; subst h; rfl

theorem wsAt_pred (ws : BitVec 64) {M k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 500) (hM : M < 2 ^ 25) :
    wsAt ws M k - BitVec.ofNat 64 (8 * (2 * M)) = wsAt ws M (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2 : 8 * (2 * M * (j + 1)) ≤ 8 * (2 * M * 500) :=
    Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hk)
  have h3 : 8 * (2 * M * 500) < 2 ^ 64 := by omega
  have h1 : 8 * (2 * M * (j + 1)) = 8 * (2 * M * j) + 8 * (2 * M) := by
    rw [Nat.mul_succ, Nat.mul_add]
  simp only [wsAt, Nat.add_sub_cancel]
  generalize 8 * (2 * M * (j + 1)) = X at h1 h2 ⊢
  generalize 8 * (2 * M * j) = Y at h1 ⊢
  generalize 8 * (2 * M * 500) = Z at h2 h3
  bv_omega

theorem wsAt_succ (ws : BitVec 64) (M k : Nat) :
    wsAt ws M k + BitVec.ofNat 64 (8 * (2 * M)) = wsAt ws M (k + 1) := by
  simp only [wsAt]
  rw [show 8 * (2 * M * (k + 1)) = 8 * (2 * M * k) + 8 * (2 * M) by
    rw [Nat.mul_succ, Nat.mul_add], BitVec.ofNat_add, BitVec.add_assoc]

theorem ofNat32_add_self {M : Nat} (x : BitVec 64) (hx : x.setWidth 32 = BitVec.ofNat 32 M) :
    (x + x).setWidth 32 = BitVec.ofNat 32 (2 * M) := by
  rw [BitVec.setWidth_add, hx, Nat.two_mul, BitVec.ofNat_add]; decide

private theorem fshl3 {M : Nat} (hM : M < 2 ^ 31) :
    BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  omega

private theorem fstore_bytes {m : Mem 64} {a : BitVec 64} {k : Nat} {v v' : Int} {Q : Mem 64 → Prop}
    (hv : Int.toBytes k v = Int.toBytes k v') (H : m.storeInt a k v' =⋆ Q) : m.storeInt a k v =⋆ Q := by
  unfold Mem.storeInt at H ⊢; rw [hv]; exact H

private theorem fadd32 {M : Nat} : BitVec.ofNat 32 M + BitVec.ofNat 32 M = BitVec.ofNat 32 (2 * M) := by
  rw [Nat.two_mul, BitVec.ofNat_add]

private theorem fsw_toNat {M : Nat} (h : M < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 M)).toNat = M := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem fsw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem fmul8 {M : Nat} (hM : M < 2 ^ 31) (j : Int) (hj : j = 8) (c : Int64) (hc : c.toInt = 0)
    {x : BitVec 64} :
    x + BitVec.ofInt 64 ((BitVec.ofNat 64 M).toInt * j) + BitVec.ofInt 64 c.toInt =
      x + BitVec.ofNat 64 (8 * M) := by
  subst hj
  rw [hc, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have e : (BitVec.ofNat 64 M).toInt = (M : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega
  rw [e, show (M : Int) * 8 = ((8 * M : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]

/-- The 32-bit `lea (%r,%r,1),%e`. -/
theorem lea_2x (r : BitVec 64) (M : Nat) (hr : r.setWidth 32 = BitVec.ofNat 32 M) (c : Int64)
    (hc : c.toInt = 0) (j : Int) (hj : j = 1) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 (r.toInt * j) + BitVec.ofInt 64 c.toInt) =
      BitVec.ofNat 32 (2 * M) := by
  subst hj; rw [hc]
  simp only [Int.mul_one, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero]
  exact ofNat32_add_self r hr

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 252: `rcx = fmptr`, `cmp worktop`, `r9d = m`; to 569 if `fmptr == worktop`
(pair `k = 500`), else 256. -/
theorem oseg_f0 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (ws : BitVec 64)
    (M k : Nat) (hk : k ≤ 500) (hM : M < 2 ^ 25) (hM0 : 0 < M)
    (hf : bs .fmptr = ptr (wsAt ws M k))
    (hw : bs .worktop = ptr (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M))))
    (hbm : bs .m = M)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if k = 500 then chunk019.toExecutable.addrOf 569
        else chunk019.toExecutable.addrOf 256) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx.toBitVec = wsAt ws M k ∧
      t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 252⟩ := by
  have h1 := nautyR.load hm .fmptr
  have h2 := nautyR.load hm .worktop
  have h3 := nautyR.load hm .m
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .fmptr) (bs .fmptr))) =
      wsAt ws M k := by
    rw [show nautyR.width .fmptr = 8 from rfl, ofInt_bytes8, hf, ofInt_ptr]
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .worktop) (bs .worktop))) =
      ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M)) := by
    rw [show nautyR.width .worktop = 8 from rfl, ofInt_bytes8, hw, ofInt_ptr]
  have hv3 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m) (bs .m))) =
      BitVec.ofNat 32 M := by
    rw [show nautyR.width .m = 4 from rfl, hbm, Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a253]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a254]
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
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a255]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv3]
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hq : k = 500
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp [hq], by simp, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402af3` (569 to 256): the workspace is full, `fmptr := fmptr - 2 M` setwords. -/
theorem oseg_f1 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (ws : BitVec 64)
    (M k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 500) (hM : M < 2 ^ 25)
    (hrcx : s.regs.rcx.toBitVec = wsAt ws M k)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 256 ∧
      (t.data.dmem =⋆ nautyR.At (setF bs .fmptr (ptr (wsAt ws M (k - 1)))) ⋆ R) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx.toBitVec = wsAt ws M (k - 1) ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 569⟩ := by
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
    simp only [address_size, rip_addr, c19a575]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  have h2M : 2 * M < 2 ^ 31 := by omega
  refine .done _ ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine fstore_bytes (v' := ptr (wsAt ws M (k - 1))) (toBytes8_congr ?_)
      (store_at (a' := nautyR.addr .fmptr) ?_ (nautyR.store hm .fmptr _))
    · simp (config := { zetaDelta := true }) only [ofInt_ptr, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, Nat.shiftRight_zero, hrcx, fsw, signExtend_ofNat32' h2M, fshl3 h2M]
      exact wsAt_pred ws hk1 hk hM
    · simp only [address_size, rip_addr, c19a575]; decide
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.shiftRight_zero, hrcx, fsw, signExtend_ofNat32' h2M, fshl3 h2M]
    exact wsAt_pred ws hk1 hk hM

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 256 to `fmptn`'s entry: `esi = n`, the 8-byte pad, `rax = m`, `rdi = lab (r12)`,
`r8 = fmptr + 8 m`, `r15d := 1`, `push n`, `rsi = ptn (rbp)`, `call fmptn`. -/
theorem oseg_f2 (E : Env) (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop)
    (M nn : Nat) (hM : M < 2 ^ 25) (hbn : bs .n = nn)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hm : s.dmem =⋆ Owned 8 (E.a - 24#64) ⋆ (Owned 8 (E.a - 16#64) ⋆ (nautyR.At bs ⋆ R))) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 266 + 14564 ∧
      t.data.regs.rsp.toBitVec = E.a - 24#64 ∧ t.data.df = s.df ∧
      t.data.regs.rdi = s.regs.r12 ∧ t.data.regs.rsi = s.regs.rbp ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.r8.toBitVec = s.regs.rcx.toBitVec + BitVec.ofNat 64 (8 * M) ∧
      t.data.regs.r9 = s.regs.r9 ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.r15.toBitVec.setWidth 32 = 1#32 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 266) (E.a - 24#64) ⋆
        (StackInt (E.a - 16#64) nn ⋆ (nautyR.At bs ⋆ R))))
      ⟨s, chunk019.toExecutable.addrOf 256⟩ := by
  have hm1 : s.dmem =⋆ nautyR.At bs ⋆ (Owned 8 (E.a - 24#64) ⋆ (Owned 8 (E.a - 16#64) ⋆ R)) :=
    fp_conv (by ac_rfl) hm
  have h1 := nautyR.load hm1 .n
  have hm2 : s.dmem =⋆ Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 24#64) ⋆ (nautyR.At bs ⋆ R)) :=
    fp_conv (by ac_rfl) hm
  obtain ⟨b16, hl16, g16⟩ := owned_pull hm2
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a258]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i rsp1 _
  have hr1 : rsp1 = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; try rfl
  clear_value rsp1; subst hr1
  sym =>
  kstep 4
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - 16#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact g16
  case h_len => exact hl16
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - 16#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨v16, hm3, hv16⟩ : ∃ v, (dm1 =⋆ Eq ((Int.toBytes 8 v).At (E.a - 16#64)) ⋆
      (Owned 8 (E.a - 24#64) ⋆ (nautyR.At bs ⋆ R))) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 (bs .n) ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact Mem.storeInt_sep _ _ _ _ _ ⟨g16, hl16⟩ _, push32 _ _ rfl⟩
  clear hA
  have hm4 : dm1 =⋆ Owned 8 (E.a - 24#64) ⋆ (Eq ((Int.toBytes 8 v16).At (E.a - 16#64)) ⋆
      (nautyR.At bs ⋆ R)) := fp_conv (by ac_rfl) hm3
  obtain ⟨b24, hl24, g24⟩ := owned_pull hm4
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - 24#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact g24
  case h_len => exact hl24
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - 24#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  obtain ⟨c, hc, rfl⟩ := hv16
  have hr9' : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 M := by
    rw [show s.regs.r9.toNat = s.regs.r9.toBitVec.toNat from rfl]
    rw [← hr9]; apply BitVec.eq_of_toNat_eq; simp
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun _ h => stackInt_of_cell' (by rw [hc, hbn]) h) (fun _ h => h) h)
      (Mem.storeInt_sep _ _ _ _ _ ⟨g24, hl24⟩ _)⟩
  dsimp only
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr9',
    signExtend_ofNat32' (show M < 2 ^ 31 by omega)]
  exact fmul8 (M := M) (by omega) _ (by first | rfl | simp | decide) _ (by decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 266 to `L40264b` (274): `eax = m`, `edx = noncheaplevel`, the two pops,
`fmptr += 2 m` setwords. -/
theorem oseg_f3 (E : Env) (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop)
    (M nch : Nat) (hM : M < 2 ^ 25) (hnch : nch < 2 ^ 31) (pf : BitVec 64)
    (hbm : bs .m = M) (hbc : bs .noncheaplevel = nch) (hf : bs .fmptr = ptr pf)
    (hrsp : s.regs.rsp.toBitVec = E.a - 16#64)
    (hm : s.dmem =⋆ Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆ (nautyR.At bs ⋆ R))) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 274 ∧
      (t.data.dmem =⋆ Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆
        (nautyR.At (setF bs .fmptr (ptr (pf + BitVec.ofNat 64 (8 * (2 * M))))) ⋆ R))) ∧
      t.data.regs.rsp.toBitVec = E.a ∧ t.data.df = s.df ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 nch ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 266⟩ := by
  obtain ⟨b16, hl16, g16⟩ := owned_pull hm
  have hm' : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (Eq (b16.At (E.a - 16#64)) ⋆ (nautyR.At bs ⋆ R)) :=
    fp_conv (by ac_rfl) g16
  obtain ⟨b8, hl8, g8⟩ := owned_pull hm'
  have hmB : s.dmem =⋆ nautyR.At bs ⋆ (Eq (b8.At (E.a - 8#64)) ⋆ (Eq (b16.At (E.a - 16#64)) ⋆ R)) :=
    fp_conv (by ac_rfl) g8
  have g16' : s.dmem =⋆ Eq (b16.At (E.a - 16#64)) ⋆ (Eq (b8.At (E.a - 8#64)) ⋆ (nautyR.At bs ⋆ R)) :=
    fp_conv (by ac_rfl) g8
  have h1 := nautyR.load hmB .m
  have h2 := nautyR.load hmB .noncheaplevel
  have h3 := nautyR.load hmB .fmptr
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m) (bs .m))) =
      BitVec.ofNat 32 M := by
    rw [show nautyR.width .m = 4 from rfl, hbm, Track4.Sp.IO.ofInt_cell4]
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .noncheaplevel)
      (bs .noncheaplevel))) = BitVec.ofNat 32 nch := by
    rw [show nautyR.width .noncheaplevel = 4 from rfl, hbc, Track4.Sp.IO.ofInt_cell4]
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .fmptr) (bs .fmptr))) = pf := by
    rw [show nautyR.width .fmptr = 8 from rfl, ofInt_bytes8, hf, ofInt_ptr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a267]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a268]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1, hv2]
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - 16#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; try rfl
    rw [hrr]; exact g16'
  case h_len => exact hl16
  kstep 0
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - 8#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; bv_omega
    rw [hrr]; exact g8
  case h_len => exact hl8
  kstep 0
  kstep 2
  kstep 1
  tactic =>
  rename_i cnt
  have hc : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hc
  simp only [show ((3:Nat) == 0) = false from rfl, show ((3:Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, ite_true]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a274]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a274]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have h2M : 2 * M < 2 ^ 31 := by omega
  have hv1 : BitVec.ofInt 64 v1.toInt = BitVec.ofInt 64 (ptr (pf + BitVec.ofNat 64 (8 * (2 * M)))) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_toInt, ofInt_ptr, hv3,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero, fsw, fadd32,
      signExtend_ofNat32' h2M, fshl3 h2M]
    rw [fsw_toNat (by omega), signExtend_ofNat32' h2M, fshl3 h2M, BitVec.add_comm]
  clear_value v1
  have hm5 : Mem.storeInt s.dmem (nautyR.addr .fmptr) 8 v1.toInt =⋆
      nautyR.At (setF bs .fmptr (ptr (pf + BitVec.ofNat 64 (8 * (2 * M))))) ⋆
        (Eq (b8.At (E.a - 8#64)) ⋆ (Eq (b16.At (E.a - 16#64)) ⋆ R)) :=
    fstore_bytes (toBytes8_congr hv1) (nautyR.store hmB .fmptr _)
  have hm6 : Mem.storeInt s.dmem (nautyR.addr .fmptr) 8 v1.toInt =⋆
      nautyR.At (setF bs .fmptr (ptr (pf + BitVec.ofNat 64 (8 * (2 * M))))) ⋆
        (Owned 8 (E.a - 8#64) ⋆ (Owned 8 (E.a - 16#64) ⋆ R)) := sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => (⟨b8, hl8, h⟩ : Owned 8 (E.a - 8#64) _)) (fun _ h => sep_mono
      (fun _ h => (⟨b16, hl16, h⟩ : Owned 8 (E.a - 16#64) _)) (fun _ h => h) h) h) hm5
  refine .done _ ⟨rfl, ?_, ?_, rfl, by simp only [fsw], rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine store_at (a' := nautyR.addr .fmptr) ?_ (fp_conv (by ac_rfl) hm6)
    simp only [address_size, rip_addr, c19a274]; decide
  · simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; bv_omega

end C

end Track4.Sp.Search.Othernode
