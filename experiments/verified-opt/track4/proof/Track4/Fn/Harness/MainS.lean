import Track4.Fn.Harness.MainR

/-!
# `main` (chunk 0): the `canong` loop's bounds and the epilogue

* `w210_seg` (210..214): `rbx = canong`, `rbp = canong + 8 (m n)` (`imul` of the two `int`s).
* `epi_seg` (239..248): pop the frame and the callee-saved registers, `rax = 0`, `ret`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

section SegS
attribute [local instance] chunk000_layout


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 210..215: `mov 0x28(%rsp),%eax` (`m`); `imul (%rsp),%eax` (`n`); `mov 0x10(%rsp),%rbx`
(`canong`); `lea (%rbx,%rax,8),%rbp`; to `L401320`. -/
theorem w210_seg (s : MachineData) (M n a : Nat) (X : Mem 64 → Prop) (hMn : M * n < 2 ^ 31)
    (hM : M < 2 ^ 31) (hn : n < 2 ^ 31) (ha : a + 8 * (M * n) < 2 ^ 63)
    (hm : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 40) (M : Int) ⋆
      (cell 4 s.regs.rsp.toBitVec (n : Int) ⋆ (cell 8 (s.regs.rsp.toBitVec + 16) (a : Int) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 215 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 a ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 8 * (M * n)))
      ⟨s, chunk000.toExecutable.addrOf 210⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 4 (M : Int)).At (R + 40)) ⋆
      (Eq ((Int.toBytes 4 (n : Int)).At R) ⋆ (Eq ((Int.toBytes 8 (a : Int)).At (R + 16)) ⋆ X)) := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, zx_ofNat (by omega : M < 2 ^ 32)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at (sep_swap hl) (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vm _ _ _ _ _
  have hvm : vm = BitVec.ofNat 32 (M * n) := by
    simp (config := { zetaDelta := true }) only [Track4.ofInt_ofBytes_toBytes 32 4 rfl,
      BitVec.ofInt_natCast]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show M < 2 ^ 64 by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show M < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  clear_value vm
  subst hvm
  have hz := zx_ofNat (x := M * n) (by omega)
  simp only [hz]
  have hl2 : s.dmem =⋆ Eq ((Int.toBytes 8 (a : Int)).At (R + 16)) ⋆
      (Eq ((Int.toBytes 4 (M : Int)).At (R + 40)) ⋆ (Eq ((Int.toBytes 4 (n : Int)).At R) ⋆ X)) :=
    sep_eqv (by ac_rfl) hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
    BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.ofInt_natCast, show Int64.toInt 0 = 0 from by decide]
  rw [toInt64_ofNat (by omega : M * n < 2 ^ 63)]
  have e8 : ((M * n : Nat) : Int) * ((8 : Nat) : Int) = ((8 * (M * n) : Nat) : Int) := by
    rw [Int.mul_comm]; exact (Int.natCast_mul _ _).symm
  first
    | rw [e8]
    | (have e8' : ((M * n : Nat) : Int) * (8 : Int) = ((8 * (M * n) : Nat) : Int) := by
         rw [Int.mul_comm, Int.natCast_mul]; rfl
       rw [e8'])
  rw [BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 239..248: `L401391: add $0xb8,%rsp; xor %eax,%eax`; pop the six callee-saved
registers; `ret`. -/
theorem epi_seg (s t0 : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Saved (s.regs.rsp.toBitVec + 232) t0 ⋆ (RetCell ra (s.regs.rsp.toBitVec + 232) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 240 ∧
        st.data.df = s.df ∧ SysV.SavedRegs t0 st.data ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rax.toBitVec = 0#64)
      ⟨s, chunk000.toExecutable.addrOf 239⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have h1 := hm
  unfold Saved cell at h1
  obtain ⟨F1, hF1⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.rbx.toBitVec.toInt).At (R + 232 - 48)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F2, hF2⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.rbp.toBitVec.toInt).At (R + 232 - 40)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F3, hF3⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r12.toBitVec.toInt).At (R + 232 - 32)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F4, hF4⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r13.toBitVec.toInt).At (R + 232 - 24)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F5, hF5⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r14.toBitVec.toInt).At (R + 232 - 16)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F6, hF6⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r15.toBitVec.toInt).At (R + 232 - 8)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F7, hF7⟩ : ∃ F, s.dmem =⋆ RetCell ra (R + 232) ⋆ F := ⟨_, sep_swap hm⟩
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  refine .done _ ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · simp (config := { zetaDelta := true }) only [hR]; bv_omega
  · simp (config := { zetaDelta := true })

end SegS
end Track4.Fn.Harness.Main
