import Track4.Sp.Fn.Nauty.Dyn

/-!
# `nauty()`: the `DYNALLOC1`s whose size is loaded from the statics or the frame (`d3`, `d6`)
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 230 to 245: `active = p`, then `workperm` (`n` ints); `0x3c(%rsp) = n`. -/
theorem d3 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (n p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hbn : b .n = n) (hz : b .workpermSz = 0)
    (hn0 : 0 < n) (hn : n < 2 ^ 20) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 4 * n ∧
      (st.data.dmem =⋆ RetCell (A 246) (sp - 144) ⋆
        (nautyR.At (setF (setF b .active p) .workpermSz n) ⋆
        ((frR (sp - 136)).At (setF (setF fv .l3c n) .l08 n) ⋆ Q)))) ⟨s, A 230⟩ := by
  have h1 := nautyR.load hm .active
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .active hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, UInt64.toNat, hrax]
  clear_value vt; subst hvt
  have hpz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h
    have := congrArg BitVec.toNat h; simp at this; omega
  simp only [hpz, Bool.false_eq_true, ↓reduceIte]
  have h2 := nautyR.load hn1 .n
  rw [setF_ne _ _ (by decide), hbn] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 := nautyR.load hn1 .workpermSz
  rw [setF_ne _ _ (by decide), hz] at h3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.workpermSz) 0)) = 0#64
      by decide, show nautyR.width NautyF.n = 4 from rfl, sx_val n (by omega)]
  have hf := sep_swap hn1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hf .l3c) (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hf2 := slot_st hf .l3c hd2 (by naddrs hsp) rfl
  clear hd2
  rw [show (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toNat).toInt = n by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toInt_ofNat32 (by omega)]] at hf2
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hcz : (st.cf || st.zf) = false := by
    simp (config := { zetaDelta := true }) [st, v, BitVec.unsigned]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hcz, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  have hn2 := sep_swap hf2
  have h4 := nautyR.load hn2 .workpermSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hn3 := nr_st .workpermSz hn2 hd3 (by aval) rfl
  clear hd3
  have hval : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toNat).toInt = (n : Int) := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toInt_ofNat64 (by omega)]
  rw [hval] at hn3
  have hf3 := sep_swap hn3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hf3 .l08) (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ _ _ = dm4
  have hf4 := slot_st hf3 .l08 hd4 (by naddrs hsp) rfl
  clear hd4
  rw [hval] at hf4
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (pull3 (sep_swap hf4))
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  refine .done _ ⟨by rw [zallocA]; aval, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩
  show (BitVec.setWidth 64 _).toNat = _
  simp only [address_size, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show n < 2 ^ 64 by omega), toInt_ofNat64 (show n < 2 ^ 63 by omega)]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show Int64.toInt 0 = 0 from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
  simp [BitVec.toNat_ofInt]; omega

set_option maxHeartbeats 1000000 in
/-- Indices 275 to 291: `canonlab = p`, then `firstcode` (`n + 2` shorts). -/
theorem d6 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (n p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl3c : fv .l3c = n) (hz : b .firstcodeSz = 0)
    (hn0 : 0 < n) (hn : n < 2 ^ 19) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 2 * (n + 2) ∧
      (st.data.dmem =⋆ RetCell (A 292) (sp - 144) ⋆
        (nautyR.At (setF (setF b .canonlab p) .firstcodeSz (n + 2 : Nat)) ⋆
        ((frR (sp - 136)).At (setF fv .l08 (n + 2 : Nat)) ⋆ Q)))) ⟨s, A 275⟩ := by
  have h1 := nautyR.load hm .canonlab
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .canonlab hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, UInt64.toNat, hrax]
  clear_value vt; subst hvt
  have hpz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h
    have := congrArg BitVec.toNat h; simp at this; omega
  simp only [hpz, Bool.false_eq_true, ↓reduceIte]
  have hf := sep_swap hn1
  have hl := frame_load hf .l3c
  rw [hl3c] at hl
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 := nautyR.load hn1 .firstcodeSz
  rw [setF_ne _ _ (by decide), hz] at h3
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.firstcodeSz) 0)) = 0#64
      by decide, show FrF.width .l3c = 4 from rfl, lo32_val n (by omega)]
  sym =>
  kstep 1
  tactic =>
  generalize hE : BitVec.signExtend 64 (BitVec.ofNat 32 _) = e
  have he : e = BitVec.ofNat 64 (n + 2) := by
    rw [← hE]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      simp (config := { zetaDelta := true }) [address_size, BitVec.toNat_ofInt, BitVec.toNat_add]
      omega
    · rw [BitVec.msb_eq_decide]
      simp (config := { zetaDelta := true }) [address_size, BitVec.toNat_ofInt, BitVec.toNat_add]
      omega
  subst he
  obtain ⟨V, hV⟩ : ∃ V, V = n + 2 := ⟨_, rfl⟩
  rw [← hV]
  have hV0 : 0 < V := by omega
  have hVb : V < 2 ^ 20 := by omega
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hcz : (st.cf || st.zf) = false := by
    simp (config := { zetaDelta := true }) [st, v, BitVec.unsigned]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hcz, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  have h3 := nautyR.load hn1 .firstcodeSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .firstcodeSz hn1 hd2 (by aval) rfl
  clear hd2
  have hval : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 V).toNat).toNat).toInt = (V : Int) := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toInt_ofNat64 (by omega)]
  rw [hval] at hn2
  have hf2 := sep_swap hn2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hf2 .l08) (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  have hf3 := slot_st hf2 .l08 hd3 (by naddrs hsp) rfl
  clear hd3
  rw [hval] at hf3
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (pull3 (sep_swap hf3))
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  refine .done _ ⟨by rw [zallocA]; aval, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩
  show (BitVec.setWidth 64 _).toNat = _
  simp only [address_size, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (show V < 2 ^ 64 by omega), toInt_ofNat64 (show V < 2 ^ 63 by omega)]
  first
  | (rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show Int64.toInt 0 = 0 from rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
     simp [BitVec.toNat_ofInt]; omega)
  | (simp [BitVec.toNat_ofInt, BitVec.toNat_add]; omega)


end

end Track4.Sp.Fn.NautyBody
