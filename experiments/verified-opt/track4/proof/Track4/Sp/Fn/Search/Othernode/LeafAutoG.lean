import Track4.Sp.Fn.Search.Othernode.LeafAutoC
import Track4.Sp.Fn.Search.Othernode.Fmproc

/-!
# `othernode0`: the workspace pointer of the `autoCanon` leaf (760 to 765), chunk-level

`fmperm(workperm, fmptr, fmptr + M, M, n)` is preceded by `if (fmptr == worktop) fmptr -= 2 * M`.

* `oseg_a760` (760): `rsi = fmptr`, `ecx = m`; to `L402f13` (817) if full, else 765.
* `oseg_a817` (817 to 765): `fmptr := fmptr - 16 M`, `rsi` the new value.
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

private theorem fstore_bytes {m : Mem 64} {a : BitVec 64} {k : Nat} {v v' : Int} {Q : Mem 64 → Prop}
    (hv : Int.toBytes k v = Int.toBytes k v') (H : m.storeInt a k v' =⋆ Q) : m.storeInt a k v =⋆ Q := by
  unfold Mem.storeInt at H ⊢; rw [hv]; exact H

private theorem fshl3 {M : Nat} (hM : M < 2 ^ 31) :
    BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  omega

private theorem fsw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402e13` (760): `rsi = fmptr`, `cmp worktop`, `ecx = m`; to 817 if `fmptr == worktop`
(pair `k = 500`), else 765. -/
theorem oseg_a760 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (ws : BitVec 64)
    (M k : Nat) (hk : k ≤ 500) (hM : M < 2 ^ 25) (hM0 : 0 < M)
    (hf : bs .fmptr = ptr (wsAt ws M k))
    (hw : bs .worktop = ptr (ws + BitVec.ofNat 64 (8 * (2 * wsPairs * M))))
    (hbm : bs .m = M)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if k = 500 then chunk019.toExecutable.addrOf 817
        else chunk019.toExecutable.addrOf 765) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi.toBitVec = wsAt ws M k ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.rax = s.regs.rax ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 760⟩ := by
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
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a762]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a763]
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
    simp only [address_size, rip_addr, c19a764]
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
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp [hq], by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402f13` (817 to 765): the workspace is full, `fmptr := fmptr - 2 M` setwords. -/
theorem oseg_a817 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (ws : BitVec 64)
    (M k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 500) (hM : M < 2 ^ 25)
    (hrcx : s.regs.rsi.toBitVec = wsAt ws M k)
    (hr9 : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 765 ∧
      (t.data.dmem =⋆ nautyR.At (setF bs .fmptr (ptr (wsAt ws M (k - 1)))) ⋆ R) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi.toBitVec = wsAt ws M (k - 1) ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 817⟩ := by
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
    simp only [address_size, rip_addr, c19a823]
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
    · simp only [address_size, rip_addr, c19a823]; decide
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.shiftRight_zero, hrcx, fsw, signExtend_ofNat32' h2M, fshl3 h2M]
    exact wsAt_pred ws hk1 hk hM

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402e2d` (765) / `L402957` (472) to `fmperm`'s entry: `rdx = rsi + 8 m`, `call fmperm`. -/
theorem oseg_afm (k off : Nat) (hk : (k = 765 ∧ off = 17463) ∨ (k = 472 ∧ off = 18701))
    (E : Env) (s : MachineData) (R : Mem 64 → Prop) (M : Nat) (hM : M < 2 ^ 25)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hm : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (k + 4) + Int64.ofNat off ∧
      t.data.regs.rsp.toBitVec = E.a - 8#64 ∧ t.data.df = s.df ∧
      t.data.regs.rdx.toBitVec = s.regs.rsi.toBitVec + BitVec.ofNat 64 (8 * M) ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf (k + 4)) (E.a - 8#64) ⋆ R))
      ⟨s, chunk019.toExecutable.addrOf k⟩ := by
  obtain ⟨b8, hl8, g8⟩ := owned_pull hm
  have hr' : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 M := by
    rw [show s.regs.rcx.toNat = s.regs.rcx.toBitVec.toNat from rfl]
    rw [← hrcx]; apply BitVec.eq_of_toNat_eq; simp
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sym =>
    kstep 3
    kstep 1
    case h_mem => tactic =>
      rename_i rr
      have hrr : rr = E.a - 8#64 := by
        simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
      rw [hrr]; exact g8
    case h_len => exact hl8
    kstep 0
    tactic =>
    rename_i ra
    have hra : ra = E.a - 8#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
    clear_value ra; subst hra
    refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Mem.storeInt_sep _ _ _ _ _ ⟨g8, hl8⟩ _⟩
    dsimp only
    simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
      BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr',
      signExtend_ofNat32' (show M < 2 ^ 31 by omega)]
    exact fmul8 (M := M) (by omega) _ (by first | rfl | simp | decide) _ (by decide)

end C

end Track4.Sp.Search.Othernode
