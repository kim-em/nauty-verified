import Track4.Sp.Fn.Search.Othernode.LeafDispatch

/-!
# `othernode0`: the `testcanlab` call (index 728) and its result (736)

* `oseg_w1` (728, after `updatecan`, to `testcanlab`'s entry): `r9d = n`, `rdx = r12`,
  `rcx = &sr` (`0x4c(%rsp)`), `r8d = m`, `rsi = canong`, `samerows := n`, `rdi = g`, then
  `call *dispatch+0x8` (`bssOf`: `testcanlabA`), with 184 bytes reserved; return `addrOf 736`.
  Over nauty.c's statics opened as `nautyR.At bs`.
* `oseg_w2` (736): `comp_canon := eax`, `ecx := eax`, `jne L402c5c` (656) iff `eax ≠ 0`, else on
  to 740 (`autoCanon`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv storeInt_val rcx_n32' owned_pull ofInt_ptr)

open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section W
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 728 to `testcanlab`'s entry.** -/
theorem oseg_w1 (E : Env) (b : OP → Int) (s : MachineData) (bs : NautyF → Int) (n M : Nat)
    (Y : Mem 64 → Prop) (g c : BitVec 64) (hED : 328 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hn : n < 2 ^ 31) (hM : M < 2 ^ 31)
    (hbn : bs .n = n) (hbm : bs .m = M) (hbc : bs .canong = ptr c) (hbg : bs .g = ptr g)
    (hbd : bs .dTestcanlab = testcanlabA)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (nautyR.At bs ⋆ Y))) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = Int64.ofBitVec (BitVec.ofInt 64 testcanlabA) ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi.toBitVec = g ∧ t.data.regs.rsi.toBitVec = c ∧
      t.data.regs.rdx = s.regs.r12 ∧
      t.data.regs.rcx.toBitVec = E.a + BitVec.ofNat 64 0x4c ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 736) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 184 (E.a - BitVec.ofNat 64 8) ⋆
          ((oframeR E.a).At b ⋆ (Low E 0 184 ⋆ (nautyR.At (setF bs .samerows n) ⋆ Y))))))
      ⟨s, chunk019.toExecutable.addrOf 728⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (nautyR.At bs ⋆ Y)) := hm
  rw [obody_call E 0 184 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ nautyR.At bs ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      (Reserve 184 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 184 ⋆ Y)))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Owned.zero, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  have h1 := nautyR.load hm1 .n
  have h2 := nautyR.load hm1 .m
  have h3 := nautyR.load hm1 .canong
  have h4 := nautyR.load hm1 .samerows
  have h5 := nautyR.load hm1 .g
  have h6 := nautyR.load hm1 .dTestcanlab
  have hv4 : ∀ x : BitVec 32, x = BitVec.ofNat 32 n →
      Int.toBytes 4 x.toInt = Int.toBytes 4 ((n : Nat) : Int) := by
    intro x hx
    rw [toBytes_toInt (n := 4) x]
    rw [show x = BitVec.ofNat 32 n from hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a729]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .n = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a732]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a733]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a734]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm2 : dm1 =⋆ nautyR.At (setF bs .samerows n) ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      (Reserve 184 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 184 ⋆ Y)))) := by
    rw [← hA]
    exact store_at (a' := nautyR.addr .samerows)
      (by simp only [address_size, rip_addr, c19a734]; decide)
      (store_bytes (hv4 _ (by simp [Nat.mod_eq_of_lt (show n < 4294967296 by omega), Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega)])) (nautyR.store hm1 .samerows _))
  clear hA
  have h5' := nautyR.load hm2 .g
  have h6' := nautyR.load hm2 .dTestcanlab
  have hR : dm1 =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (nautyR.At (setF bs .samerows n) ⋆
      (Reserve 184 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 184 ⋆ Y)))) :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨bs0, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a735]
    exact sep_at h5' (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a736]
    exact sep_at h6' (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨?_, rfl, ?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .dTestcanlab)
      (setF bs .samerows (n : Int) .dTestcanlab)))) = _
    rw [setF_ne _ _ (by decide), hbd, show nautyR.width .dTestcanlab = 8 from rfl, ofInt_bytes8]
    rfl
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .g)
      (setF bs .samerows (n : Int) .g))) = _
    rw [setF_ne _ _ (by decide), hbg, show nautyR.width .g = 8 from rfl, ofInt_bytes8]
    exact ofInt_ptr _
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canong) (bs .canong))) = _
    rw [hbc, show nautyR.width .canong = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  · simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0',
      Track4.Sp.Fn.ofNat_toNat_u64, address_size]
    rw [BitVec.setWidth_eq, BitVec.ofInt_toInt, hrsp,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width .m) (bs .m))))) = _
    rw [hbm, show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
    exact rcx_n32' (by omega)
  · exact rcx_n32' (by omega)


end W

end Track4.Sp.Search.Othernode
