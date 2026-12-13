import Track4.Fn.Search.Othernode.LeafDispatch

/-!
# `othernode0`: the `updatecan` call at `L402d65` (index 721)

* `oseg_w0` (721 to `updatecan`'s entry): `r8d = m`, `ecx = samerows`, `rdx = canonlab`,
  `rsi = canong`, `rdi = g`, then `call *dispatch+0x10` (`bssOf`: `updatecanA`), entered 8 bytes
  below the frame with 128 bytes reserved; return address `addrOf 728`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv storeInt_val rcx_n32' owned_pull ofInt_ptr)
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section W
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 721 to `updatecan`'s entry.** -/
theorem oseg_w0 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 272 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = Int64.ofBitVec (BitVec.ofInt 64 updatecanA) ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi.toBitVec = S.g ∧ t.data.regs.rsi.toBitVec = S.canong ∧
      t.data.regs.rdx.toBitVec = S.pCL ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.samerows ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 728) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 128 (E.a - BitVec.ofNat 64 8) ⋆
          ((oframeR E.a).At b ⋆ (Low E 0 128 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))))))
      ⟨s, chunk019.toExecutable.addrOf 721⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) :=
    hm
  rw [obody_call E 0 128 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      (Reserve 128 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 128 ⋆ Y)))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Owned.zero, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hsi := (NautyStatics.open hm1).1
  have hnl := hS.nlt
  have hMl := hS.Mlt
  have hsr := hsi.samerows
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .samerows
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm1 .canonlab
  obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm1 .canong
  obtain ⟨fr5, F5, h5⟩ := NautyStatics.load hm1 .g
  obtain ⟨fr6, F6, h6⟩ := NautyStatics.load hm1 .dUpdatecan
  have hR : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (Reserve 128 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 128 ⋆ Y)))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a723]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a724]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a725]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a726]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a727]
    exact sep_at h5 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a728]
    exact sep_at h6 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨by
      show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 updatecanA))) = _
      rw [ofInt_bytes8]; rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .g)
      (bssOf S n st nsp (chainHead chain) fr5 .g))) = _
    rw [show nautyR.width .g = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canong)
      (bssOf S n st nsp (chainHead chain) fr4 .canong))) = _
    rw [show nautyR.width .canong = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canonlab)
      (bssOf S n st nsp (chainHead chain) fr3 .canonlab))) = _
    rw [show nautyR.width .canonlab = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width .samerows) (bssOf S n st nsp (chainHead chain) fr2 .samerows))))) = _
    rw [show bssOf S n st nsp (chainHead chain) fr2 .samerows = (st.samerows : Int) from rfl,
      show nautyR.width .samerows = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
    exact rcx_n32' (by omega)
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width .m) (bssOf S n st nsp (chainHead chain) fr1 .m))))) = _
    rw [show bssOf S n st nsp (chainHead chain) fr1 .m = (S.M : Int) from rfl,
      show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
    exact rcx_n32' (by omega)

end W

end Track4.Search.Othernode
