import Track4.Sp.Fn.Nauty.Proc

/-!
# `nauty()`: the nine `DYNALLOC1`s (indices 187 to 321)

With nauty.c's statics zero, each `DYNALLOC1(type, name, name_sz, sz, "nauty")` finds
`sz > name_sz = 0` (the `jbe` to "large enough" is not taken since `sz > 0`) and `name_sz == 0`
(so the `free` arms at `0x404c20`.. are not reached), stores `name_sz = sz` and calls
`nauty_zalloc(sz * sizeof(type))`, whose result is not `NULL` (`0 < p`), so `alloc_error`
(`0x404e75`/`0x404e7a`) is not reached.

Segment `dK` runs from just after a call (or from index 187) to the next `call nauty_zalloc`.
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

/-- `naddr` with the body's `rsp` fact. -/
macro "naddrs" h:term : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
  ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero,
  n_ofInt_i64, Int64.toBitVec_ofNat, FrF.off, Nat.shiftRight_zero, BitVec.ofNat_toNat, $h:term] <;>
  bv_omega))

theorem lo32_val (M : Nat) (hM : M < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (M : Int)))) =
      BitVec.ofNat 64 M := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega

theorem sext_small (x : BitVec 64) (h : x.toNat < 2^31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 x) = x := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem sx_val (M : Nat) (hM : M < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (M : Int)))) =
      BitVec.ofNat 64 M := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
  · rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofInt]; omega

theorem q8_val (V : Nat) (hV : V < 2 ^ 63) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V : Int))) = BitVec.ofNat 64 V := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]

theorem zallocA : sparseNautyZalloc = 0x402070 := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 187 to 200: `defltwork` (`2 m` setwords). -/
theorem d0 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (M : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hbm : b .m = M) (hz : b .defltworkSz = 0)
    (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 8 * (2 * M) ∧
      (st.data.dmem =⋆ RetCell (A 201) (sp - 144) ⋆ (nautyR.At (setF b .defltworkSz (2 * M)) ⋆
        ((frR (sp - 136)).At (setF fv .l38 M) ⋆ Q)))) ⟨s, A 187⟩ := by
  have h1 := nautyR.load hm .m
  rw [hbm] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h2 := nautyR.load hm .defltworkSz
  rw [hz] at h2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hf := sep_swap hm
  rw [show nautyR.width NautyF.m = 4 from rfl, lo32_val M (by omega),
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.defltworkSz) 0)) = 0#64
      by decide]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hf .l38) (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hf1 := slot_st hf .l38 hd1 (by naddrs hsp) rfl
  clear hd1
  rw [show (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat).toInt = M by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toInt_ofNat32 (by omega)]] at hf1
  sym =>
  kstep 3
  tactic =>
  rename_i v1 st1 a v st
  have ha : a = BitVec.ofNat 64 (2 * M) := by
    apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [a, v1]; omega
  have hs : BitVec.signExtend 64 (BitVec.setWidth 32 a) = BitVec.ofNat 64 (2 * M) := by
    rw [ha, sext_small _ (by simp; omega)]
  have hcz : (st.cf || st.zf) = false := by
    simp (config := { zetaDelta := true }) only [st, v]
    rw [hs]; simp [BitVec.unsigned]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  clear_value st v
  clear_value st1 v1 a
  rw [hs]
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
  have hn1 := sep_swap hf1
  have h3 := nautyR.load hn1 .defltworkSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .defltworkSz hn1 hd2 (by aval) rfl
  clear hd2
  rw [show (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (2 * M)).toNat).toNat).toInt =
    ((2 * M : Nat) : Int) by
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        toInt_ofNat64 (by omega)]] at hn2
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (pull3 hn2)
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
    (show 2 * M < 2 ^ 64 by omega), toInt_ofNat64 (show 2 * M < 2 ^ 63 by omega)]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show Int64.toInt 0 = 0 from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
  simp [BitVec.toNat_ofInt]; omega


set_option maxHeartbeats 1000000 in
/-- Indices 201 to 215: `defltwork = p` (not `NULL`), then `fixedpts` (`m` setwords). -/
theorem d1 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (M p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl38 : fv .l38 = M) (hz : b .fixedptsSz = 0)
    (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 8 * M ∧
      (st.data.dmem =⋆ RetCell (A 216) (sp - 144) ⋆
        (nautyR.At (setF (setF b .defltwork p) .fixedptsSz M) ⋆
        ((frR (sp - 136)).At (setF fv .l08 M) ⋆ Q)))) ⟨s, A 201⟩ := by
  have h1 := nautyR.load hm .defltwork
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .defltwork hm hd1 (by aval) rfl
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
  have hl := frame_load hf .l38
  rw [hl38] at hl
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h2 := nautyR.load hn1 .fixedptsSz
  rw [setF_ne _ _ (by decide), hz] at h2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.fixedptsSz) 0)) = 0#64
      by decide, show FrF.width .l38 = 4 from rfl, sx_val M (by omega)]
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
  have h3 := nautyR.load hn1 .fixedptsSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .fixedptsSz hn1 hd2 (by aval) rfl
  clear hd2
  have hval : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat).toInt = (M : Int) := by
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
    (show M < 2 ^ 64 by omega), toInt_ofNat64 (show M < 2 ^ 63 by omega)]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show Int64.toInt 0 = 0 from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
  simp [BitVec.toNat_ofInt]; omega

set_option maxHeartbeats 1000000 in
/-- Indices 216 to 229: `fixedpts = p`, then `active` (`m` setwords). -/
theorem d2 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (V p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl08 : fv .l08 = V) (hz : b .activeSz = 0)
    (hV0 : 0 < V) (hV : V < 2 ^ 20) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 8 * V ∧
      (st.data.dmem =⋆ RetCell (A 230) (sp - 144) ⋆
        (nautyR.At (setF (setF b .fixedpts p) .activeSz V) ⋆
        ((frR (sp - 136)).At fv ⋆ Q)))) ⟨s, A 216⟩ := by
  have hf := sep_swap hm
  have hl := frame_load hf .l08
  rw [hl08] at hl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show FrF.width .l08 = 8 from rfl, q8_val V (by omega)]
  have h1 := nautyR.load hm .fixedpts
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .fixedpts hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 1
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
  have h2 := nautyR.load hn1 .activeSz
  rw [setF_ne _ _ (by decide), hz] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.activeSz) 0)) = 0#64
      by decide]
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
  have h3 := nautyR.load hn1 .activeSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .activeSz hn1 hd2 (by aval) rfl
  clear hd2
  have hval : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 V).toNat).toNat).toInt = (V : Int) := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toInt_ofNat64 (by omega)]
  rw [hval] at hn2
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (pull3 hn2)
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
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show Int64.toInt 0 = 0 from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
  simp [BitVec.toNat_ofInt]; omega


set_option maxHeartbeats 1000000 in
/-- Indices 246 to 260: `workperm = p`, then `firstlab` (`n` ints). -/
theorem d4 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (V p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl08 : fv .l08 = V) (hz : b .firstlabSz = 0)
    (hV0 : 0 < V) (hV : V < 2 ^ 20) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 4 * V ∧
      (st.data.dmem =⋆ RetCell (A 261) (sp - 144) ⋆
        (nautyR.At (setF (setF b .workperm p) .firstlabSz V) ⋆
        ((frR (sp - 136)).At (setF fv .l08 V) ⋆ Q)))) ⟨s, A 246⟩ := by
  have hf := sep_swap hm
  have hl := frame_load hf .l08
  rw [hl08] at hl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show FrF.width .l08 = 8 from rfl, q8_val V (by omega)]
  have h1 := nautyR.load hm .workperm
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .workperm hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 1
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
  have h2 := nautyR.load hn1 .firstlabSz
  rw [setF_ne _ _ (by decide), hz] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.firstlabSz) 0)) = 0#64
      by decide]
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
  have h3 := nautyR.load hn1 .firstlabSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .firstlabSz hn1 hd2 (by aval) rfl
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

set_option maxHeartbeats 1000000 in
/-- Indices 261 to 274: `firstlab = p`, then `canonlab` (`n` ints). -/
theorem d5 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (V p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl08 : fv .l08 = V) (hz : b .canonlabSz = 0)
    (hV0 : 0 < V) (hV : V < 2 ^ 20) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 4 * V ∧
      (st.data.dmem =⋆ RetCell (A 275) (sp - 144) ⋆
        (nautyR.At (setF (setF b .firstlab p) .canonlabSz V) ⋆
        ((frR (sp - 136)).At fv ⋆ Q)))) ⟨s, A 261⟩ := by
  have hf := sep_swap hm
  have hl := frame_load hf .l08
  rw [hl08] at hl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show FrF.width .l08 = 8 from rfl, q8_val V (by omega)]
  have h1 := nautyR.load hm .firstlab
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .firstlab hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 1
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
  have h2 := nautyR.load hn1 .canonlabSz
  rw [setF_ne _ _ (by decide), hz] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.canonlabSz) 0)) = 0#64
      by decide]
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
  have h3 := nautyR.load hn1 .canonlabSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .canonlabSz hn1 hd2 (by aval) rfl
  clear hd2
  have hval : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 V).toNat).toNat).toInt = (V : Int) := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toInt_ofNat64 (by omega)]
  rw [hval] at hn2
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (pull3 hn2)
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

set_option maxHeartbeats 1000000 in
/-- Indices 292 to 306: `firstcode = p`, then `canoncode` (`n + 2` shorts). -/
theorem d7 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (V p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl08 : fv .l08 = V) (hz : b .canoncodeSz = 0)
    (hV0 : 0 < V) (hV : V < 2 ^ 20) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 2 * V ∧
      (st.data.dmem =⋆ RetCell (A 307) (sp - 144) ⋆
        (nautyR.At (setF (setF b .firstcode p) .canoncodeSz V) ⋆
        ((frR (sp - 136)).At (setF fv .l08 V) ⋆ Q)))) ⟨s, A 292⟩ := by
  have hf := sep_swap hm
  have hl := frame_load hf .l08
  rw [hl08] at hl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show FrF.width .l08 = 8 from rfl, q8_val V (by omega)]
  have h1 := nautyR.load hm .firstcode
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .firstcode hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 1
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
  have h2 := nautyR.load hn1 .canoncodeSz
  rw [setF_ne _ _ (by decide), hz] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.canoncodeSz) 0)) = 0#64
      by decide]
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
  have h3 := nautyR.load hn1 .canoncodeSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .canoncodeSz hn1 hd2 (by aval) rfl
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

set_option maxHeartbeats 1000000 in
/-- Indices 307 to 320: `canoncode = p`, then `firsttc` (`n + 2` ints). -/
theorem d8 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (V p : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ Q)))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hl08 : fv .l08 = V) (hz : b .firsttcSz = 0)
    (hV0 : 0 < V) (hV : V < 2 ^ 20) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = 4 * V ∧
      (st.data.dmem =⋆ RetCell (A 321) (sp - 144) ⋆
        (nautyR.At (setF (setF b .canoncode p) .firsttcSz V) ⋆
        ((frR (sp - 136)).At fv ⋆ Q)))) ⟨s, A 307⟩ := by
  have hf := sep_swap hm
  have hl := frame_load hf .l08
  rw [hl08] at hl
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show FrF.width .l08 = 8 from rfl, q8_val V (by omega)]
  have h1 := nautyR.load hm .canoncode
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .canoncode hm hd1 (by aval) rfl
  clear hd1
  rw [hrax, toInt_ofNat64 (by omega)] at hn1
  sym =>
  kstep 1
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
  have h2 := nautyR.load hn1 .firsttcSz
  rw [setF_ne _ _ (by decide), hz] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.firsttcSz) 0)) = 0#64
      by decide]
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
  have h3 := nautyR.load hn1 .firsttcSz
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .firsttcSz hn1 hd2 (by aval) rfl
  clear hd2
  have hval : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 V).toNat).toNat).toInt = (V : Int) := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toInt_ofNat64 (by omega)]
  rw [hval] at hn2
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (pull3 hn2)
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

/-! ## A `nauty_zalloc` call in the process -/

/-- The body's memory at a `DYNALLOC` boundary. -/
abbrev DynMem (sp : BitVec 64) (b : NautyF → Int) (fv : FrF → Int) (W : Mem 64 → Prop) :
    Mem 64 → Prop :=
  nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (Owned 8 (sp - 144) ⋆ (Reserve 24 (sp - 144) ⋆
    (Heap ⋆ W))))

section
attribute [local instance] chunk025_layout

/-- **`call nauty_zalloc`** from a segment that ends at its entry: the process returns to `A r`
with the fresh zero block of `c` `k`-byte cells in the memory. -/
theorem zcall {os : OS} {s : MachineData} {i r : Nat} {sp : BitVec 64} {b : NautyF → Int}
    {fv : FrF → Int} {W : Mem 64 → Prop} {k c : Nat}
    (h : Eventually (step1 chunk025.toExecutable) (fun st => st.pc = sparseNautyZalloc ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toNat = k * c ∧
      (st.data.dmem =⋆ RetCell (A r) (sp - 144) ⋆ (nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆
        (Reserve 24 (sp - 144) ⋆ (Heap ⋆ W)))))) ⟨s, A i⟩)
    (hal : (sp - 144).toNat % 16 = 8) (hdf : s.df = false) (hkc : k * c ≤ 2 ^ 40) :
    Eventually (Proc.step sparseImage) (Pt (A r) (fun os' d => os' = os ∧ ∃ p : Nat,
      d.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ 0 < p ∧ p + k * c ≤ 2 ^ 47 ∧
      d.regs.rsp.toBitVec = sp - 136 ∧ d.df = false ∧ SavedRegs s d ∧
      (d.dmem =⋆ DynMem sp b fv (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ W))))
      ⟨⟨s, A i⟩, os, none⟩ := by
  have h2 := pt_call (pt_run (os := os) h)
    (sparse_nauty_zalloc_cells k c (nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ W)) (A r))
    (fun σ ⟨hx, _, hpc, hsp', hdf', _, hdi, hm'⟩ => ⟨hx, hpc,
      ⟨⟨by show σ.m.data.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp']; exact hal,
        by rw [hdf']; exact hdf, by
          rw [hsp']
          have e : (RetCell (A r) (sp - 144) ⋆ (nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆
              (Reserve 24 (sp - 144) ⋆ (Heap ⋆ W))))) =
            (RetCell (A r) (sp - 144) ⋆ (Reserve 24 (sp - 144) ⋆ (Heap ⋆
              (nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ W))))) := by ac_rfl
          rw [← e]; exact hm'⟩, hdi, hkc⟩⟩)
  refine eventually_weaken _ _ _ _ (fun σ4 ⟨hx4, hpc4, σ3, ⟨_, ho3, _, hsp3, _, hsv3, _, _⟩,
    ho4, p, hrax, _, hp0, hp, hsp4, hdf4, hsv4, hm4⟩ => ⟨hx4, hpc4, ho4.trans ho3, p, hrax, hp0, hp,
      by rw [hsp4, hsp3]; bv_omega, hdf4, NautyCommon.savedRegs_trans hsv3 hsv4, ?_⟩) h2
  rw [hsp3] at hm4
  have e : (Owned 8 (sp - 144) ⋆ (Reserve 24 (sp - 144) ⋆ (Heap ⋆
      (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ (nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ W)))))) =
      DynMem sp b fv (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ W) := by
    unfold DynMem; ac_rfl
  rw [← e]; exact hm4

end

end Track4.Sp.Fn.NautyBody
