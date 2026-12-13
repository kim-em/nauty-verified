import Track4.Fn.Harness.MainF
import Track4.Fn.Harness.MainBit

/-!
# `main` (chunk 0): entering the edge loop (`0x401133`..`0x401158`)

`e81_seg` .. `e86_seg`: idx 81..90 (`0x38 ← r14`, `0x20 ← r12d`, `r12 ← M`, `0x40 ← rbx`,
`ebx ← ne`, `0x48 ← r13`, `r13 ← rbp` (g), `ebp ← esi` (0)), to the loop head `L401158`
(addrOf 90). `e81_all` composes them.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

theorem sep_swap {m : Mem 64} {A B F : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ F)) :
    m =⋆ B ⋆ (A ⋆ F) := sep_eqv (by ac_rfl) h

section SegG
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 81..82: `mov %r14,0x38(%rsp); mov %r12d,0x20(%rsp)`. -/
theorem e81_seg (s : MachineData) (mx : Nat) (X : Mem 64 → Prop) (hmx : mx < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 mx)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 56) ⋆ (Owned 4 (s.regs.rsp.toBitVec + 32) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 83 ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧
        (st.data.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 32) (mx : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 56) s.regs.r14.toBitVec.toInt ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 81⟩ := by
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
  have hm1 := hA1 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA1
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim (sep_swap hm1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 := hA2 ▸ store_at hF1 hb1 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA2
  rw [← UInt64.toNat_toBitVec, hr12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    toInt32_ofNat hmx] at hm2
  exact .done _ ⟨rfl, rfl, rfl, hm2⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 83..84: `mov 0x40(%rsp),%r12` (M); `mov %rbx,0x40(%rsp)`. -/
theorem e83_seg (s : MachineData) (M : Nat) (X : Mem 64 → Prop) (hM : M < 2 ^ 31)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 64) (M : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 85 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.regs.r12.toBitVec = BitVec.ofNat 64 M ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 64) s.regs.rbx.toBitVec.toInt ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 83⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (M : Int)).At (R + 64)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (v := M) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hA1 ▸ store_at hl (Int.toBytes_length _ _)
    (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA1
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm1⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 85: `mov 0x30(%rsp),%ebx` (ne). -/
theorem e85_seg (s : MachineData) (ne : Nat) (X : Mem 64 → Prop) (hne : ne < 2 ^ 31)
    (hm : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 48) (ne : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 86 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 ne ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 85⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 4 (ne : Int)).At (R + 48)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  first
    | (show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (ne : Int)))) = _
       rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, zx_ofNat (by omega)])
    | (simp (config := { zetaDelta := true }) only [Track4.ofInt_ofBytes_toBytes 32 4 rfl,
        BitVec.ofInt_natCast, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq]
       first | rw [zx_ofNat (by omega)] | trace_state)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 86..90: `mov %r13,0x48(%rsp); mov %rbp,%r13; mov %esi,%ebp; nop`, to `L401158`. -/
theorem e86_seg (s : MachineData) (X : Mem 64 → Prop) (hrsi : s.regs.rsi.toBitVec = 0#64)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 72) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 90 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.regs.rbp.toBitVec = 0#64 ∧
        st.data.regs.r13 = s.regs.rbp ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 72) s.regs.r13.toBitVec.toInt ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 86⟩ := by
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
  have hm1 := hA1 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA1
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hm1⟩
  first
    | (simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
        UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat]
       rw [← UInt64.toNat_toBitVec, hrsi]; rfl)
    | (simp (config := { zetaDelta := true }) [hrsi])
    | trace_state

end SegG

end Track4.Fn.Harness.Main
