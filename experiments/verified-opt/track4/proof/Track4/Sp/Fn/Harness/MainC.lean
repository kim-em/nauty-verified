import Track4.Sp.Fn.Harness.MainB

/-!
# The sparse `main` (chunk 0): the glue between the four `nauty_zalloc` calls (step1 segments)

* `g20_seg` (20..22): `mov %r14,%rdi; mov %rax,%r15; call nauty_zalloc` (`r15 = colour`).
* `g23_seg` (23..25): `mov %r14,%rdi; mov %rax,%rbx; call nauty_zalloc` (`rbx = lab`).
* `g26_seg` (26..29): `mov %r14,%rdi; mov %r15,%r14; mov %rax,%r12; call nauty_zalloc`
  (`r14 = colour`, `r12 = ptn`).
* `g30_seg` (30..36): `n - 1` (`0x1c`, 4 bytes), `orbits` (`0x20`), `n` (`0x38`) and
  `colour + 4 n` (`0x8`) saved: the colour loop's entry `L401090` (`addrOf 37`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start

section Glue
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 20..22: `mov %r14,%rdi; mov %rax,%r15; call nauty_zalloc`. -/
theorem g20_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 23 + 4125 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.r14 ∧ st.data.regs.r15 = s.regs.rax ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.rbx = s.regs.rbx ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 23) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 20⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 23..25: `mov %r14,%rdi; mov %rax,%rbx; call nauty_zalloc`. -/
theorem g23_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 26 + 4114 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.r14 ∧ st.data.regs.rbx = s.regs.rax ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 26) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 23⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 26..29: `mov %r14,%rdi; mov %r15,%r14; mov %rax,%r12; call nauty_zalloc`. -/
theorem g26_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 30 + 4100 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.r14 ∧ st.data.regs.r14 = s.regs.r15 ∧
        st.data.regs.r12 = s.regs.rax ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 30) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 26⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

theorem toInt_sw32 {x : Nat} (h : x < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 x)).toInt = (x : Int) := by
  rw [sw_ofNat, Track4.Sp.toInt_ofNat32 h]

theorem inc1 (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 (n - 1) + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 n := by
  rw [show Int64.toInt 1 = 1 from rfl, show BitVec.ofInt 64 1 = BitVec.ofNat 64 1 from rfl,
    ← BitVec.ofNat_add, Nat.sub_add_cancel hn0]

theorem lea_b4 (b : UInt64) (p1 n : Nat) (hb : b.toBitVec = BitVec.ofNat 64 p1) (hn : n < 2 ^ 31)
    (hp : p1 + 4 * n < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 b.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (p1 + 4 * n) := by
  rw [← UInt64.toNat_toBitVec, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Track4.Sp.toInt_ofNat64 (by omega), Track4.Sp.toInt_ofNat64 (by omega),
    show Int64.toInt 0 = 0 from rfl, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]
  omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 30..36: `mov %r13d,0x1c(%rsp); mov %rax,0x20(%rsp); lea 0x1(%r13),%rax;
mov %rax,0x38(%rsp); lea (%r15,%rax,4),%rax; mov %rax,0x8(%rsp); nop`: to `L401090`. -/
theorem g30_seg (s : MachineData) (n p1 p4 : Nat) (X : Mem 64 → Prop) (hn0 : 0 < n)
    (hn : n ≤ 65536) (hp1 : p1 + 4 * n ≤ 2 ^ 47) (hp4 : p4 < 2 ^ 47)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p4)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 p1)
    (hm : s.dmem =⋆ Owned 4 (s.regs.rsp.toBitVec + 28) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 32) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 56) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 8) ⋆ X)))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 37 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 32) (p4 : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 56) (n : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 8) ((p1 + 4 * n : Nat) : Int) ⋆ X)))))
      ⟨s, chunk000.toExecutable.addrOf 30⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := hA1 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA1
  rw [← UInt64.toNat_toBitVec, hr13, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64), Track4.Sp.toInt_ofNat32 (by omega)] at hm1
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim (show dm1 =⋆ Owned 8 (R + 32) ⋆
    (cell 4 (R + 28) ((n - 1 : Nat) : Int) ⋆ (Owned 8 (R + 56) ⋆ (Owned 8 (R + 8) ⋆ X))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := hA2 ▸ store_at hF1 hb1 (by simp (config := { zetaDelta := true }) [hR]) s.regs.rax.toBitVec.toInt
  clear hA2
  rw [hrax, Track4.Sp.toInt_ofNat64 (by omega)] at hm2
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, hr13]
  rw [BitVec.setWidth_eq, inc1 n hn0 (by omega)]
  obtain ⟨b2, hb2, hF2⟩ := Owned.elim (show dm2 =⋆ Owned 8 (R + 56) ⋆
    (cell 8 (R + 32) (p4 : Int) ⋆ (cell 4 (R + 28) ((n - 1 : Nat) : Int) ⋆ (Owned 8 (R + 8) ⋆ X))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb2
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := hA3 ▸ store_at hF2 hb2 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA3
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm3
  rw [Track4.Sp.toInt_ofNat64 (by omega)] at hm3
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, lea_b4 _ p1 n hr15 (by omega) (by omega)]
  obtain ⟨b3, hb3, hF3⟩ := Owned.elim (show dm3 =⋆ Owned 8 (R + 8) ⋆
    (cell 8 (R + 56) (n : Int) ⋆ (cell 8 (R + 32) (p4 : Int) ⋆ (cell 4 (R + 28) ((n - 1 : Nat) : Int) ⋆ X))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF3 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb3
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 := hA4 ▸ store_at hF3 hb3 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA4
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm4
  rw [Track4.Sp.toInt_ofNat64 (by omega)] at hm4
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sep_cast hm4 (by ac_rfl)⟩

end Glue
end Track4.Sp.Fn.Harness.Main
