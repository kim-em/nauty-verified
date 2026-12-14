import Track4.Sp.Fn.Nauty.FrontB3

/-!
# `nauty()`: indices 569 to the `firstpathnode0` call (index 598)

`noncheaplevel = 1`, `eqlev_canon = -1`; `worksize = 2 * 500 * m ≥ 2 m`, so the `jg 404af0`
at 0x404795 is not taken; `worksize % (2 m) = 0` (`idiv`), so `worktop = ws + 8 worksize`;
`workspace = fmptr = ws`, `needshortprune = 0`, `invarsuclevel = NAUTY_INFINITY`,
`invsuccesses = invapplics = 0`, `stats->errstatus = 0`; the call
`firstpathnode0(lab, ptn, 1, numcells, &tcnode0)`.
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
/-- Indices 569 to 573: reload `m`, `noncheaplevel = 1`, `ecx = 2 m`. -/
theorem fc569 (s : MachineData) (B : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (M : Nat) (o : Int)
    (hm : s.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hl08 : fv .l08 = lo4 o M)
    (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 573 ∧ FK s st.data ∧
      st.data.regs.r13 = s.regs.r13 ∧
      st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (2 * M) ∧
      (st.data.dmem =⋆ nautyR.At (setF B .noncheaplevel 1) ⋆ ((frR (sp - 136)).At fv ⋆ Q)))
      ⟨s, A 569⟩ := by
  have hf := sep_swap hm
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (slot_ld4 hf .l08 rfl hl08) (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [lo32_val M (by omega)]
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm .noncheaplevel) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hm1 := nr_st .noncheaplevel hm hd1 (by aval) rfl
  clear hd1
  sym =>
  kstep 1
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (2 * M) := by
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value va; subst hva
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, hm1⟩
  show BitVec.setWidth 64 (BitVec.ofNat 32 (2 * M)) = BitVec.ofNat 64 (2 * M)
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem fc_b4 {x y : Int} (h : BitVec.ofInt 32 x = BitVec.ofInt 32 y) :
    Int.toBytes 4 x = Int.toBytes 4 y := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofInt] at h'
  rw [← Int.toBytes_emod 4 x, ← Int.toBytes_emod 4 y]
  simp only [Int.take]
  have e : ((2 : Int) ^ (8 * 4)) = ((2 ^ 32 : Nat) : Int) := by decide
  rw [e]
  have h1 := Int.emod_nonneg x (show ((2 ^ 32 : Nat) : Int) ≠ 0 by decide)
  have h2 := Int.emod_nonneg y (show ((2 ^ 32 : Nat) : Int) ≠ 0 by decide)
  congr 1
  omega

set_option maxHeartbeats 1000000 in
/-- Indices 573 to 576: `eqlev_canon = -1`; `2 m ≤ worksize`, so `jg 404af0` is not taken. -/
theorem fc573 (s : MachineData) (B : NautyF → Int) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (M : Nat)
    (hm : s.dmem =⋆ nautyR.At B ⋆ ((frR (sp - 136)).At fv ⋆ Q))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (2 * M))
    (hl24 : BitVec.ofInt 32 (fv .l24) = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int))
    (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 576 ∧ FK s st.data ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.rcx = s.regs.rcx ∧
      (st.data.dmem =⋆ nautyR.At (setF B .eqlevCanon (-1)) ⋆ ((frR (sp - 136)).At fv ⋆ Q)))
      ⟨s, A 573⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (nautyR.load hm .eqlevCanon) (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt s.dmem _ _ _ = dm2
  have hm2 := nr_st .eqlevCanon hm hd2 (by aval) rfl
  clear hd2
  have hf3 := frame_load (sep_swap hm2) .l24
  rw [show FrF.width .l24 = 4 from rfl] at hf3
  rw [fc_b4 hl24] at hf3
  have ea : sp - 136 + BitVec.ofNat 64 FrF.l24.off = s.regs.rsp.toBitVec + 36#64 := by
    rw [hsp]; rfl
  rw [ea] at hf3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hf3 (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vv st0
  have ea : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 (2 * M) := by
    rw [← UInt64.toNat_toBitVec, hrcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have eb : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ((1000 * M : Nat) : Int))) =
      BitVec.ofNat 32 (1000 * M) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  have hg : (!st0.zf && st0.sf == st0.of) = false := by
    simp (config := { zetaDelta := true }) only [st0, vv, ea, eb]
    rw [cond_g32, Track4.Sp.toInt_ofNat32 (x := 2 * M) (by omega),
      Track4.Sp.toInt_ofNat32 (x := 1000 * M) (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  clear_value st0 vv
  sym =>
  kstep 1
  tactic =>
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hm2⟩

theorem fc_div (M : Nat) (h0 : 0 < M) :
    (((1000 * M : Nat) : Int).tdiv ((2 * M : Nat) : Int)) = 500 := by
  rw [show (1000 * M : Nat) = 500 * (2 * M) by omega, Int.natCast_mul]
  rw [Int.mul_tdiv_cancel _ (by omega)]
  rfl

theorem fc_mod (M : Nat) :
    (((1000 * M : Nat) : Int).tmod ((2 * M : Nat) : Int)) = 0 := by
  rw [show (1000 * M : Nat) = 500 * (2 * M) by omega, Int.natCast_mul]
  exact Int.mul_tmod_left _ _

set_option maxHeartbeats 1000000 in
/-- Indices 576 to 582: `worksize % (2 m) = 0` (`cltd; idiv`), so `ecx = worksize`. -/
theorem fc576 (s : MachineData) (fv : FrF → Int) (Q : Mem 64 → Prop)
    (sp : BitVec 64) (M : Nat)
    (hm : s.dmem =⋆ (frR (sp - 136)).At fv ⋆ Q)
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (2 * M))
    (hl24 : BitVec.ofInt 32 (fv .l24) = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int))
    (hM0 : 0 < M) (hM : M ≤ 1024) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 582 ∧ FK s st.data ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.dmem = s.dmem ∧
      st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (2 * wsPairs * M)) ⟨s, A 576⟩ := by
  have hf3 := frame_load hm .l24
  rw [show FrF.width .l24 = 4 from rfl, fc_b4 hl24] at hf3
  have ea : sp - 136 + BitVec.ofNat 64 FrF.l24.off = s.regs.rsp.toBitVec + 36#64 := by
    rw [hsp]; rfl
  rw [ea] at hf3
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hf3 (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i a n
  have eX : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ((1000 * M : Nat) : Int))) =
      BitVec.ofNat 32 (1000 * M) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  have ha : a = BitVec.ofNat 32 (1000 * M) := by
    simp (config := { zetaDelta := true }) only [a, eX]
    all_goals (apply BitVec.eq_of_toNat_eq; simp; try omega)
  have hmsb : (BitVec.ofNat 32 (1000 * M)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1000 * M < 2 ^ 32 by omega)]
    simp; omega
  have hn : n = ((1000 * M : Nat) : Int) := by
    simp (config := { zetaDelta := true }) only [n, ha, eX, hmsb]
    simp; omega
  clear_value n a
  subst hn
  have ec : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 (2 * M) := by
    rw [← UInt64.toNat_toBitVec, hrcx]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  simp only [ec, Track4.Sp.toInt_ofNat32 (x := 2 * M) (by omega), fc_div M hM0, fc_mod M]
  have hc : (BitVec.ofNat 32 (2 * M) == 0 || (BitVec.ofInt 32 (500 : Int)).toInt != 500) = false := by
    have : BitVec.ofNat 32 (2 * M) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [Bool.or_eq_false_iff]
    exact ⟨by simpa using this, by decide⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hf3 (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i vs _
  have hvs : vs = BitVec.ofNat 32 (1000 * M) := by
    simp (config := { zetaDelta := true }) only [vs, eX]
    all_goals (apply BitVec.eq_of_toNat_eq; simp; try omega)
  clear_value vs; subst hvs
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (1000 * M))) = _
  apply BitVec.eq_of_toNat_eq; simp

end

end Track4.Sp.Fn.NautyBody
