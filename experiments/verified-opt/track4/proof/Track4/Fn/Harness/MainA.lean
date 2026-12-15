import Track4.Fn.Harness.Top
import Track4.Fn.Harness.MainDefs

/-!
# `main` (chunk 0), segment A: the prologue and the first `nv_read`
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.Start

/-- The six callee-saved registers of `t`, pushed below `r`. -/
def Saved (r : BitVec 64) (t : MachineData) : Mem 64 → Prop :=
  cell 8 (r - 8) t.regs.r15.toBitVec.toInt ⋆ (cell 8 (r - 16) t.regs.r14.toBitVec.toInt ⋆
  (cell 8 (r - 24) t.regs.r13.toBitVec.toInt ⋆ (cell 8 (r - 32) t.regs.r12.toBitVec.toInt ⋆
  (cell 8 (r - 40) t.regs.rbp.toBitVec.toInt ⋆ cell 8 (r - 48) t.regs.rbx.toBitVec.toInt))))

/-- Focus a conjunct `X` of the memory hypothesis `h`: `∃ F, m =⋆ X ⋆ F`. -/
syntax "mfoc" term : tactic
macro_rules
  | `(tactic| mfoc $h) => `(tactic| (have h' := $h; refine ⟨?F, ?h⟩; case h => ecancel))

theorem store_at {m : Mem 64} {a a' : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop} {k : Nat}
    (h : m =⋆ Eq (bs.At a') ⋆ F) (hl : bs.length = k) (e : a = a') (v : Int) :
    Mem.storeInt m a k v =⋆ cell k a' v ⋆ F := by
  subst e; exact Mem.storeInt_sep _ _ _ _ _ ⟨h, hl⟩ v

theorem i64_neg1 : Int64.toInt (-1) = -1 := by decide

theorem sub1_32 (n : Nat) (hn0 : 0 < n) (hn : n ≤ 65536) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + BitVec.ofInt 64 (-1))) =
      BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (BitVec.ofInt 64 (-1)).toNat = 2^64 - 1 from rfl]
  omega

theorem sw_ofNat (x : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem zx_ofNat {x : Nat} (h : x < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem lea_scale (k n : Nat) (hn : n < 2 ^ 63) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 n).toInt * ((k : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      BitVec.ofNat 64 (k * n) := by
  rw [Track4.toInt_ofNat64 hn, show Int64.toInt 0 = 0 from rfl,
    show ((n : Int) * ((k : Nat) : Int)) = ((k * n : Nat) : Int) by push_cast; exact Int.mul_comm _ _,
    BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]

section A
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem pro_seg (t : MachineData) (X : Mem 64 → Prop)
    (hm : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 40) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 48) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 240) ⋆ X))))))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 8 + 38506 ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 240 ∧ st.data.df = t.df ∧
        SavedRegs t st.data ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 8) (t.regs.rsp.toBitVec - 240) ⋆
          (Saved t.regs.rsp.toBitVec t ⋆ X)))
      ⟨t, chunk000.toExecutable.addrOf 0⟩ := by
  generalize hR : t.regs.rsp.toBitVec = R at hm ⊢
  have hF0 := hm
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hF0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i rsp0
  have hr0 : rsp0 = R - 8 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp0; subst hr0
  have hm1 := Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ t.regs.r15.toBitVec.toInt
  generalize hD1 : Mem.storeInt _ _ 8 _ = dm1 at hm1 ⊢
  have hF1 : dm1 =⋆ Owned 8 (R - 16) ⋆ (cell 8 (R - 8) t.regs.r15.toBitVec.toInt ⋆ (Owned 8 (R - 24) ⋆ (Owned 8 (R - 32) ⋆ (Owned 8 (R - 40) ⋆ (Owned 8 (R - 48) ⋆ (Owned 8 (R - 240) ⋆ (X))))))) := by
    unfold cell; ecancel
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim hF1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hb1
  kstep 0
  tactic =>
  rename_i rsp1
  have hr1 : rsp1 = R - 16 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp1; subst hr1
  have hm2 := Mem.storeInt_sep _ 8 b1 _ _ ⟨hF1, hb1⟩ t.regs.r14.toBitVec.toInt
  generalize hD2 : Mem.storeInt _ _ 8 _ = dm2 at hm2 ⊢
  have hF2 : dm2 =⋆ Owned 8 (R - 24) ⋆ (cell 8 (R - 8) t.regs.r15.toBitVec.toInt ⋆ (cell 8 (R - 16) t.regs.r14.toBitVec.toInt ⋆ (Owned 8 (R - 32) ⋆ (Owned 8 (R - 40) ⋆ (Owned 8 (R - 48) ⋆ (Owned 8 (R - 240) ⋆ (X))))))) := by
    unfold cell; ecancel
  obtain ⟨b2, hb2, hF2⟩ := Owned.elim hF2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF2 (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hb2
  kstep 0
  tactic =>
  rename_i rsp2
  have hr2 : rsp2 = R - 24 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp2; subst hr2
  have hm3 := Mem.storeInt_sep _ 8 b2 _ _ ⟨hF2, hb2⟩ t.regs.r13.toBitVec.toInt
  generalize hD3 : Mem.storeInt _ _ 8 _ = dm3 at hm3 ⊢
  have hF3 : dm3 =⋆ Owned 8 (R - 32) ⋆ (cell 8 (R - 8) t.regs.r15.toBitVec.toInt ⋆ (cell 8 (R - 16) t.regs.r14.toBitVec.toInt ⋆ (cell 8 (R - 24) t.regs.r13.toBitVec.toInt ⋆ (Owned 8 (R - 40) ⋆ (Owned 8 (R - 48) ⋆ (Owned 8 (R - 240) ⋆ (X))))))) := by
    unfold cell; ecancel
  obtain ⟨b3, hb3, hF3⟩ := Owned.elim hF3
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF3 (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hb3
  kstep 0
  tactic =>
  rename_i rsp3
  have hr3 : rsp3 = R - 32 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp3; subst hr3
  have hm4 := Mem.storeInt_sep _ 8 b3 _ _ ⟨hF3, hb3⟩ t.regs.r12.toBitVec.toInt
  generalize hD4 : Mem.storeInt _ _ 8 _ = dm4 at hm4 ⊢
  have hF4 : dm4 =⋆ Owned 8 (R - 40) ⋆ (cell 8 (R - 8) t.regs.r15.toBitVec.toInt ⋆ (cell 8 (R - 16) t.regs.r14.toBitVec.toInt ⋆ (cell 8 (R - 24) t.regs.r13.toBitVec.toInt ⋆ (cell 8 (R - 32) t.regs.r12.toBitVec.toInt ⋆ (Owned 8 (R - 48) ⋆ (Owned 8 (R - 240) ⋆ (X))))))) := by
    unfold cell; ecancel
  obtain ⟨b4, hb4, hF4⟩ := Owned.elim hF4
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF4 (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hb4
  kstep 0
  tactic =>
  rename_i rsp4
  have hr4 : rsp4 = R - 40 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp4; subst hr4
  have hm5 := Mem.storeInt_sep _ 8 b4 _ _ ⟨hF4, hb4⟩ t.regs.rbp.toBitVec.toInt
  generalize hD5 : Mem.storeInt _ _ 8 _ = dm5 at hm5 ⊢
  have hF5 : dm5 =⋆ Owned 8 (R - 48) ⋆ (cell 8 (R - 8) t.regs.r15.toBitVec.toInt ⋆ (cell 8 (R - 16) t.regs.r14.toBitVec.toInt ⋆ (cell 8 (R - 24) t.regs.r13.toBitVec.toInt ⋆ (cell 8 (R - 32) t.regs.r12.toBitVec.toInt ⋆ (cell 8 (R - 40) t.regs.rbp.toBitVec.toInt ⋆ (Owned 8 (R - 240) ⋆ (X))))))) := by
    unfold cell; ecancel
  obtain ⟨b5, hb5, hF5⟩ := Owned.elim hF5
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF5 (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hb5
  kstep 0
  tactic =>
  rename_i rsp5
  have hr5 : rsp5 = R - 48 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp5; subst hr5
  have hm6 := Mem.storeInt_sep _ 8 b5 _ _ ⟨hF5, hb5⟩ t.regs.rbx.toBitVec.toInt
  generalize hD6 : Mem.storeInt _ _ 8 _ = dm6 at hm6 ⊢
  have hF6 : dm6 =⋆ Owned 8 (R - 240) ⋆ (Saved R t ⋆ X) := by
    unfold Saved cell; ecancel
  obtain ⟨b6, hb6, hF6⟩ := Owned.elim hF6
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF6 (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hb6
  kstep 0
  tactic =>
  rename_i _ _ _ rsp7
  have hr7 : rsp7 = R - 240 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp7; subst hr7
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) <;> bv_omega, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Mem.storeInt_sep _ 8 b6 _ _ ⟨hF6, hb6⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `0x401016`..`0x401049`: `n` saved, `n > 0` (the `jle` to `0x4013a5` is not taken),
`m = ((n - 1) >> 6) + 1` and `n - 1` saved, the first `nauty_zalloc(4 n)` called. -/
theorem s8_seg (s : MachineData) (n : Nat) (X : Mem 64 → Prop) (hn0 : 0 < n) (hn : n ≤ 65536)
    (hrax : s.regs.rax.toBitVec = BitVec.ofInt 64 (n : Int))
    (hm : s.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆ (Owned 4 (s.regs.rsp.toBitVec + 40) ⋆
      (Owned 4 (s.regs.rsp.toBitVec + 44) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 22 + 4050 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * n) ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 (4 * n) ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 n ∧
        st.data.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 22) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 s.regs.rsp.toBitVec (n : Int) ⋆
          (cell 4 (s.regs.rsp.toBitVec + 40) (((n - 1) / 64 + 1 : Nat) : Int) ⋆
          (cell 4 (s.regs.rsp.toBitVec + 44) ((n - 1 : Nat) : Int) ⋆ X)))))
      ⟨s, chunk000.toExecutable.addrOf 8⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hA1 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) s.regs.rax.toBitVec.toInt
  clear hA1
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [hrax, BitVec.and_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  clear_value v1; subst hv1
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.IO.ite_False']
  sym =>
  kstep 0
  kstep 2
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  have e15 : BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt (-1)))) =
      BitVec.ofNat 64 (n - 1) := by
    rw [hrax, BitVec.ofInt_natCast, i64_neg1]
    exact sub1_32 n hn0 hn
  rw [e15]
  simp only [hrax, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sw_ofNat, DN.sext_small (show n < 2 ^ 31 by omega)]
  obtain ⟨b2, hb2, hF2⟩ := Owned.elim (show dm1 =⋆ Owned 4 (R + 44) ⋆ (cell 8 R s.regs.rax.toBitVec.toInt ⋆
    (Owned 4 (R + 40) ⋆ (Owned 8 (R - 8) ⋆ X))) by ecancel)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb2
  kstep 0
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, sw_ofNat]
  generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 := hA2 ▸ store_at hF2 hb2 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA2
  rw [zx_ofNat (show n - 1 < 2 ^ 32 by omega)]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    lea_scale 4 n (by omega), DN.sar6 (show n - 1 < 2 ^ 31 by omega)]
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, sw_ofNat]
  rename_i v19 _
  have h19 : v19 = BitVec.ofNat 32 ((n - 1) / 64 + 1) := by
    simp (config := { zetaDelta := true })
    rw [Nat.mod_eq_of_lt (show n - 1 < 18446744073709551616 by omega), DN.sar6 (show n - 1 < 2 ^ 31 by omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value v19; subst h19
  rw [lea_scale 4 n (by omega)]
  obtain ⟨b3, hb3, hF3⟩ := Owned.elim (show dm2 =⋆ Owned 4 (R + 40) ⋆ (cell 4 (R + 44) (BitVec.ofNat 32 (n - 1)).toInt ⋆
    (cell 8 R s.regs.rax.toBitVec.toInt ⋆ (Owned 8 (R - 8) ⋆ X))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF3 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb3
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 := hA3 ▸ store_at hF3 hb3 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA3
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, DN.sw32_64] at hm3
  obtain ⟨b4, hb4, hF4⟩ := Owned.elim (show dm3 =⋆ Owned 8 (R - 8) ⋆ (cell 8 R s.regs.rax.toBitVec.toInt ⋆
    (cell 4 (R + 40) (BitVec.ofNat 32 ((n - 1) / 64 + 1)).toInt ⋆ (cell 4 (R + 44) (BitVec.ofNat 32 (n - 1)).toInt ⋆
    X))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF4 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb4
  kstep 0
  tactic =>
  rename_i rsp21
  have hr21 : rsp21 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value rsp21; subst hr21
  rw [hrax, toInt_ofInt64_nat (by omega), toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)] at hF4
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b4 _ _ ⟨hF4, hb4⟩ _⟩

end A
end Track4.Fn.Harness.Main
