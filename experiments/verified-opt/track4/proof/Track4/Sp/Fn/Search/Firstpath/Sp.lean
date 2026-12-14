import Track4.Sp.Fn.Search.Firstpath.SpView

/-!
# `firstpathnode0`: the `shortprune` call (index 345 to `shortprune`'s entry)

`seg_sp`: `rax = m` (sign-extended), `rdi = r15` (the target cell), `rsi = fmptr`,
`needshortprune = 0`, `rdx = m`, `rsi -= 8 m`, `call shortprune`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem shl3_ofNat {M : Nat} (hM : M < 2 ^ 31) :
    BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  omega

section SP
attribute [local instance] chunk020_layout

theorem c20a347 : chunk020.toExecutable.addrOf 347 = 0x40353f := by decide
theorem c20a349 : chunk020.toExecutable.addrOf 349 = 0x403549 := by decide
theorem c20a350 : chunk020.toExecutable.addrOf 350 = 0x403553 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `shortprune` call** (index 345 to `shortprune`'s entry). -/
theorem seg_sp (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : Body E b (NautyStatics S ctx st pre true chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 354 + 11310 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r15 ∧
      t.data.regs.rsi.toBitVec = S.ws + BitVec.ofNat 64 (8 * (2 * S.M * st.autos.size)) -
        BitVec.ofNat 64 (8 * S.M) ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 354) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 0 (E.a - BitVec.ofNat 64 8) ⋆
        (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆
        ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre false chain ⋆ Y)))))))
      ⟨s, chunk020.toExecutable.addrOf 345⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre true chain ⋆ Y)) := hm
  rw [body_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre true chain ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))))) :=
    fp_conv (by ac_rfl) hm0
  have hsi := (NautyStatics.open hm1).1
  have hS := (NautyStatics.open hm1).2.1
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .fmptr
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm1 .needshortprune
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a347]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a349]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a350]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm2 : dm1 =⋆ NautyStatics S ctx st pre false chain ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))))) := by
    rw [← hA]
    refine storeInt_val (v' := ((if false = true then 1 else 0 : Int))) ?_ ?_
    · rfl
    simp only [address_size, rip_addr, c20a350]
    exact store_at (by decide) (NautyStatics.store hm1 .needshortprune _ hsi
      (fun fr => ⟨fr, bssOf_setF_needshortprune false⟩) rfl)
  have hm3 : dm1 =⋆ Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((frameR E.a).At b ⋆ (Low E 0 0 ⋆
      (NautyStatics S ctx st pre false chain ⋆ Y))))) := fp_conv (by ac_rfl) hm2
  obtain ⟨bs, hl, h0⟩ := owned_pull hm3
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
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 (0 + 8) := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 (0 + 8) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  all_goals dsimp only
  all_goals simp (config := { zetaDelta := true }) only [show nautyR.width NautyF.m = 4 from rfl,
    show nautyR.width NautyF.fmptr = 8 from rfl,
    show bssOf S n st true (chainHead chain) fr1 NautyF.m = (S.M : Int) from rfl,
    show bssOf S n st true (chainHead chain) fr2 NautyF.fmptr =
      ptr (S.ws + BitVec.ofNat 64 (8 * (2 * S.M * st.autos.size))) from rfl,
    ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast,
    signExtend_ofNat32' (show S.M < 2 ^ 31 by have := hS.Mlt; omega), ofInt_ptr,
    Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat, BitVec.setWidth_eq,
    shl3_ofNat (show S.M < 2 ^ 31 by have := hS.Mlt; omega)]
  have hMl := hS.Mlt
  all_goals (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)

end SP

end Track4.Sp.Search.Firstpath
