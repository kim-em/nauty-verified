import Track4.Sp.Fn.Nauty.Seg2
import Track4.Sp.Fn.Nauty.Proc

/-!
# `nauty()`, segment 3: `nautil_check` and `nausparse_check` (indices 172 to 187)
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

theorem nb_lo32 {r : UInt64} {M : Nat} (h : r.toBitVec.setWidth 32 = BitVec.ofNat 32 M) :
    BitVec.ofNat 32 r.toNat = BitVec.ofNat 32 M := by
  rw [← h]; apply BitVec.eq_of_toNat_eq; simp

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 172 to 178: the stores of `m` and `n`, then `call nautil_check`. -/
theorem s172 (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (sp : BitVec 64) (M n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ (Owned 8 (sp - 144) ⋆ X))
    (hsp : s.regs.rsp.toBitVec = sp - 136)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hM : M < 2 ^ 31)
    (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 179 + 9025 ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toBitVec.setWidth 32 = 64#32 ∧
      st.data.regs.rcx.toBitVec.setWidth 32 = 0x7274#32 ∧
      (st.data.dmem =⋆ RetCell (A 179) (sp - 144) ⋆
        (nautyR.At (setF (setF b .m M) .n n) ⋆ X))) ⟨s, A 172⟩ := by
  have h1 := nautyR.load hm .m
  sym =>
  kstep 5
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    aval
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .m hm hd1 (by aval) rfl
  rw [nb_lo32 hsi, toInt_ofNat32 hM] at hn1
  clear hd1
  have h2 := nautyR.load hn1 .n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    aval
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .n hn1 hd2 (by aval) rfl
  rw [nb_lo32 hr8, toInt_ofNat32 hn] at hn2
  clear hd2
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (sep_swap hn2)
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
  refine .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩


set_option maxHeartbeats 1000000 in
/-- Indices 179 to 186: `dispatch.check` (`nausparse_check`, not `NULL`), then `call *%rax`. -/
theorem s179 (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (sp : BitVec 64) (M n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ (Owned 8 (sp - 144) ⋆ X))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hc : b .dCheck = nausparseCheckA) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = Int64.ofInt nausparseCheckA ∧
      st.data.regs.rsp.toBitVec = sp - 144 ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.rdi.toBitVec.setWidth 32 = 64#32 ∧
      st.data.regs.rcx.toBitVec.setWidth 32 = 0x7274#32 ∧
      (st.data.dmem =⋆ RetCell (A 187) (sp - 144) ⋆ (nautyR.At b ⋆ X))) ⟨s, A 179⟩ := by
  have h1 := nautyR.load hm .dCheck
  rw [hc] at h1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.dCheck) 4232624)) =
    0x4095b0#64 by decide]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0x4095b0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0x4095b0#64) == BitVec.zero 64) = false by decide, Bool.false_eq_true,
    ↓reduceIte]
  have h2 := nautyR.load hm .n
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 := nautyR.load hm .m
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨bs, hbs, hm3⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hm3 (by simp (config := { zetaDelta := true }) only [hsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr' : r = sp - 144 := by simp (config := { zetaDelta := true }) only [hsp]; bv_omega
  clear_value r; subst hr'
  exact .done _ ⟨(by show Int64.ofBitVec 4232624#64 = Int64.ofInt 4232624; decide), rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm3, hbs⟩ _⟩

end

theorem retcell_res0 {ra : Int64} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ RetCell ra a ⋆ R) : m =⋆ RetCell ra a ⋆ (Reserve 0 a ⋆ R) := by
  rw [Reserve, Owned.zero, emp_sep]; exact h

theorem res0_owned {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned 8 a ⋆ (Reserve 0 a ⋆ R)) : m =⋆ Owned 8 a ⋆ R := by
  rw [Reserve, Owned.zero, emp_sep] at h; exact h

theorem retcell_owned {ra : Int64} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ RetCell ra a ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length _ _)

/-- **Indices 172 to 187 in the process**: `nautil_check` and `nausparse_check`. -/
theorem p172 (os : OS) (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (sp : BitVec 64)
    (M n : Nat) (hm : s.dmem =⋆ nautyR.At b ⋆ (Owned 8 (sp - 144) ⋆ X))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hal : (sp - 144).toNat % 16 = 8) (hdf : s.df = false)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hM : M < 2 ^ 31)
    (hn : n < 2 ^ 31) (hc : b .dCheck = nausparseCheckA) :
    Eventually (Proc.step sparseImage) (Pt (A 187) (fun os' d => os' = os ∧
      d.regs.rsp.toBitVec = sp - 136 ∧ d.df = false ∧ SavedRegs s d ∧
      (d.dmem =⋆ nautyR.At (setF (setF b .m M) .n n) ⋆ (Owned 8 (sp - 144) ⋆ X))))
      ⟨⟨s, A 172⟩, os, none⟩ := by
  have e1 : A 179 + 9025 = sparseNautilCheck := by rw [entry_nautilCheck]; aval
  have h2 := pt_call (pt_run (os := os) (s172 s b X sp M n hm hsp hsi hr8 hM hn))
    (sparse_nautil_check_spec (nautyR.At (setF (setF b .m M) .n n) ⋆ X) (A 179))
    (fun σ ⟨hx, _, hpc, hsp', hdf', _, hdi, hcx, hm'⟩ => ⟨hx, hpc.trans e1, ⟨by show σ.m.data.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp']; exact hal,
      by rw [hdf', hdf], by rw [hsp']; exact retcell_res0 hm'⟩, hdi, hcx⟩)
  refine eventually_trans _ _ _ _ h2 fun σ2 ⟨hx2, hpc2, σ1, ⟨_, ho1, _, hsp1, hdf1, hsv1, _, _, hm1⟩,
    ho2, ⟨hsp2, hdf2, hsv2, _⟩, hdm2, _⟩ => ?_
  obtain ⟨⟨d2, pc2⟩, os2, ex2⟩ := σ2
  simp only at hx2 hpc2 ho2 hsp2 hdf2 hsv2 hdm2; subst hx2 hpc2 ho2
  have hm2 : d2.dmem =⋆ nautyR.At (setF (setF b .m M) .n n) ⋆ (Owned 8 (sp - 144) ⋆ X) := by
    rw [hdm2]; exact sep_swap (retcell_owned hm1)
  have hsp2' : d2.regs.rsp.toBitVec = sp - 136 := by rw [hsp2, hsp1]; bv_omega
  have h4 := pt_call (pt_run (os := σ1.os) (s179 d2 _ X sp M n hm2 hsp2' (by simp [setF, hc])))
    (sparse_nausparse_check_spec (nautyR.At (setF (setF b .m M) .n n) ⋆ X) (A 187))
    (fun σ ⟨hx, _, hpc, hsp', hdf', _, hdi, hcx, hm'⟩ => ⟨hx, hpc, ⟨by show σ.m.data.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp']; exact hal,
      by rw [hdf']; exact hdf2, by rw [hsp']; exact retcell_res0 hm'⟩, hdi, hcx⟩)
  refine eventually_weaken _ _ _ _ (fun σ4 ⟨hx4, hpc4, σ3, ⟨_, ho3, _, hsp3, hdf3, hsv3, _, _, hm3⟩,
    ho4, ⟨hsp4, hdf4, hsv4, _⟩, hdm4, _⟩ => ⟨hx4, hpc4, ?_⟩) h4
  refine ⟨ho4.trans (ho3.trans ho1), by rw [hsp4, hsp3]; bv_omega, hdf4, ?_, ?_⟩
  · exact NautyCommon.savedRegs_trans (NautyCommon.savedRegs_trans hsv1 hsv2)
      (NautyCommon.savedRegs_trans hsv3 hsv4)
  · rw [hdm4]; exact sep_swap (retcell_owned hm3)

end Track4.Sp.Fn.NautyBody
