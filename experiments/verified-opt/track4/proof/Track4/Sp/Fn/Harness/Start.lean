import Track4.Sp.Fn.Exit
import Track4.Sp.Lib.Nauty
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `_start` and the head of `nv_start` in the sparse image

`start_seg` (chunk 1, `_start`): `xor %ebp,%ebp`, `and $-16,%rsp` (a no-op on Linux's aligned
entry `rsp`), `call nv_start`. `nvstart_head` (chunk 15, `nv_start`): `sub $8,%rsp`,
`call main`. The `hlt` after `call nv_start` is never reached (`nv_start` exits).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Start
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn

theorem m16_bits : ∀ i : Fin 64, 4 ≤ i.val → (18446744073709551600#64)[i.val] = true := by decide

theorem and16 (r : BitVec 64) (h : r.toNat % 16 = 0) : r &&& 18446744073709551600#64 = r := by
  have hc := m16_bits
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_and]
  by_cases h4 : i < 4
  · have h0 : r[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      have := Nat.testBit_mod_two_pow r.toNat 4 i
      rw [show (2 : Nat) ^ 4 = 16 from rfl, h, Nat.zero_testBit] at this
      simpa [h4] using this.symm
    simp [h0]
  · simp [hc ⟨i, hi⟩ (by simp; omega)]

theorem sep_at {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

section startS
attribute [local instance] chunk001_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_start`: to `nv_start`'s entry, its return address pushed below the entry `rsp`. -/
theorem start_seg (t : MachineData) (R : Mem 64 → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 0)
    (hm : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ R) :
    Eventually (step1 chunk001.toExecutable)
      (fun st => st.pc = chunk001.toExecutable.addrOf 3 + 2964 ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8 ∧ st.data.df = t.df ∧
        (st.data.dmem =⋆ RetCell (chunk001.toExecutable.addrOf 3) (t.regs.rsp.toBitVec - 8) ⋆ R))
      ⟨t, chunk001.toExecutable.addrOf 0⟩ := by
  obtain ⟨bs, hbl, hm⟩ := Owned.elim hm
  sym =>
  kstep 2
  tactic =>
  rename_i _ _ v1 _
  have hv1 : v1 = t.regs.rsp.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact and16 _ hal
  clear_value v1; subst hv1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hbl
  kstep 0
  tactic =>
  rename_i rsp
  have hr : rsp = t.regs.rsp.toBitVec - 8 := by simp (config := { zetaDelta := true })
  clear_value rsp; subst hr
  exact .done _ ⟨rfl, rfl, rfl, Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbl⟩ _⟩

end startS

section headS
attribute [local instance] chunk015_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `nv_start`'s head: `sub $8,%rsp`, `call main`. -/
theorem nvstart_head (t : MachineData) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ R) :
    Eventually (step1 chunk015.toExecutable)
      (fun st => st.pc = chunk015.toExecutable.addrOf 2 + (-4009) ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16 ∧ st.data.df = t.df ∧
        (st.data.dmem =⋆ RetCell (chunk015.toExecutable.addrOf 2) (t.regs.rsp.toBitVec - 16) ⋆ R))
      ⟨t, chunk015.toExecutable.addrOf 0⟩ := by
  obtain ⟨bs, hbl, hm⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) <;> bv_omega)
  case h_len => exact hbl
  kstep 0
  tactic =>
  rename_i rsp
  have hr : rsp = t.regs.rsp.toBitVec - 16 := by simp (config := { zetaDelta := true }) <;> bv_omega
  clear_value rsp; subst hr
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) <;> bv_omega, rfl,
    Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbl⟩ _⟩

end headS

end Track4.Sp.Fn.Harness.Start
