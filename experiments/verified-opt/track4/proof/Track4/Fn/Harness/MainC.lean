import Track4.Fn.Harness.MainB

/-!
# `main` (chunk 0): the glue between the six `nauty_zalloc` calls (step1 segments)
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop Track4.Fn.Harness.Start

section Glue
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 22..24: `mov %r12,%rdi; mov %rax,%r14; call nauty_zalloc`. -/
theorem g22_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 25 + 4039 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.r12 ∧ st.data.regs.r14 = s.regs.rax ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r14 = (if true then s.regs.rax else s.regs.r14) ∧
        st.data.regs.rbx = (if false then s.regs.rax else s.regs.rbx) ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 25) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 22⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 25..27: `mov %r12,%rdi; mov %rax,%rbx; call nauty_zalloc`. -/
theorem g25_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 28 + 4028 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.r12 ∧ st.data.regs.rbx = s.regs.rax ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r14 = (if false then s.regs.rax else s.regs.r14) ∧
        st.data.regs.rbx = (if true then s.regs.rax else s.regs.rbx) ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 28) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 25⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 28..30: `mov %r12,%rdi; mov %rax,%r13; call nauty_zalloc`. -/
theorem g28_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 31 + 4017 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.r12 ∧ st.data.regs.r13 = s.regs.rax ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r14 = (if false then s.regs.rax else s.regs.r14) ∧
        st.data.regs.rbx = (if false then s.regs.rax else s.regs.rbx) ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 31) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 28⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

theorem ld4_nat {M : Nat} (hM : M < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (M : Int)))) = BitVec.ofNat 64 M := by
  rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]; exact DN.sext_small hM

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 31..38: `orbits` saved at `0x8`, `rbp = n M`, `M` at `0x40`, `r12 = 8 M n` at `0x20`,
`nauty_zalloc(8 M n)` called. -/
theorem g31_seg (s : MachineData) (n M p : Nat) (X : Mem 64 → Prop) (hM : M < 2 ^ 31)
    (hnM : 8 * (n * M) < 2 ^ 40) (hp : p < 2 ^ 47)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 8) ⋆ (cell 4 (s.regs.rsp.toBitVec + 40) (M : Int) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 64) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 32) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 39 + 3977 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * (n * M)) ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 (8 * (n * M)) ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 39) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 8) (p : Int) ⋆ (cell 4 (s.regs.rsp.toBitVec + 40) (M : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 64) (M : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 32) ((8 * (n * M) : Nat) : Int) ⋆ X))))))
      ⟨s, chunk000.toExecutable.addrOf 31⟩ := by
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
  rw [hrax, toInt_ofNat64 (by omega)] at hm1
  have hl : dm1 =⋆ Eq ((Int.toBytes 4 (M : Int)).At (R + 40)) ⋆ (cell 8 (R + 8) (p : Int) ⋆
      (Owned 8 (R + 64) ⋆ (Owned 8 (R + 32) ⋆ (Owned 8 (R - 8) ⋆ X)))) := by
    unfold cell at hm1 ⊢; ecancel
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld4_nat hM]
  sym =>
  kstep 1
  tactic =>
  rename_i vb _ _ _ _ _
  have hvb : vb = BitVec.ofNat 64 (n * M) := by
    simp (config := { zetaDelta := true }) only [hrbp]
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]
  clear_value vb; subst hvb
  obtain ⟨b2, hb2, hF2⟩ := Owned.elim (show dm1 =⋆ Owned 8 (R + 64) ⋆ (cell 8 (R + 8) (p : Int) ⋆
    (cell 4 (R + 40) (M : Int) ⋆ (Owned 8 (R + 32) ⋆ (Owned 8 (R - 8) ⋆ X)))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb2
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := hA2 ▸ store_at hF2 hb2 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA2
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm2
  rw [toInt_ofNat64 (by omega)] at hm2
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [lea_scale 8 (n * M) (by omega)]
  sym =>
  kstep 1
  tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨b3, hb3, hF3⟩ := Owned.elim (show dm2 =⋆ Owned 8 (R + 32) ⋆ (cell 8 (R + 64) (M : Int) ⋆
    (cell 8 (R + 8) (p : Int) ⋆ (cell 4 (R + 40) (M : Int) ⋆ (Owned 8 (R - 8) ⋆ X)))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF3 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb3
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := hA3 ▸ store_at hF3 hb3 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA3
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm3
  rw [toInt_ofNat64 (by omega)] at hm3
  obtain ⟨b4, hb4, hF4⟩ := Owned.elim (show dm3 =⋆ Owned 8 (R - 8) ⋆ (cell 8 (R + 8) (p : Int) ⋆
    (cell 4 (R + 40) (M : Int) ⋆ (cell 8 (R + 64) (M : Int) ⋆
    (cell 8 (R + 32) ((8 * (n * M) : Nat) : Int) ⋆ X)))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF4 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb4
  kstep 0
  tactic =>
  rename_i rsp1
  have hr1 : rsp1 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value rsp1; subst hr1
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b4 _ _ ⟨hF4, hb4⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 39..42: `mov %r12,%rdi; xor %r12d,%r12d; mov %rax,%rbp; call nauty_zalloc`. -/
theorem g39_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 43 + 3963 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.r12 ∧ st.data.regs.rbp = s.regs.rax ∧
        st.data.regs.r12.toBitVec = 0#64 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.rbx = s.regs.rbx ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 43) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 39⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl,
    by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

theorem i64_4 : Int64.toInt 4 = 4 := by decide

theorem lea4_4 (x : Nat) (hx : 0 < x) (hx' : x < 2 ^ 31) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 (x - 1)).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 (4 * x) := by
  rw [Track4.toInt_ofNat64 (by omega), i64_4,
    show (((x - 1 : Nat) : Int) * ((4 : Nat) : Int)) = ((4 * (x - 1) : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast, show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl,
    BitVec.zero_add, ← BitVec.ofNat_add, show 4 * (x - 1) + 4 = 4 * x by omega]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 43..52: `lab`, `canong`, `4 n` and `g` saved at `0x30`, `0x10`, `0x18`, `0x38`;
`rbx = colour + 4 n`, `ebp = 0`, `r12 = colour`: the colour loop's entry `0x4010d0`. -/
theorem g43_seg (s : MachineData) (n pl pc pcol pg : Nat) (X : Mem 64 → Prop) (hn0 : 0 < n)
    (hn : n ≤ 65536) (hpl : pl < 2 ^ 47) (hpc : pc < 2 ^ 47) (hpg : pg < 2 ^ 47)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 pl) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pc)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1))
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 pcol) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 pg)
    (hr12 : s.regs.r12.toBitVec = 0#64)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 48) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 16) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 24) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 56) ⋆ X)))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 53 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 pcol + BitVec.ofNat 64 (4 * n) ∧
        st.data.regs.rbp.toBitVec = 0#64 ∧ st.data.regs.r12 = s.regs.r14 ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 48) (pl : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 16) (pc : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 24) ((4 * n : Nat) : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 56) (pg : Int) ⋆ X)))))
      ⟨s, chunk000.toExecutable.addrOf 43⟩ := by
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
  have hm1 := hA1 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) s.regs.rbx.toBitVec.toInt
  clear hA1
  rw [hrbx, toInt_ofNat64 (by omega)] at hm1
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim (show dm1 =⋆ Owned 8 (R + 16) ⋆ (cell 8 (R + 48) (pl : Int) ⋆
    (Owned 8 (R + 24) ⋆ (Owned 8 (R + 56) ⋆ X))) by ecancel)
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
  rw [hrax, toInt_ofNat64 (by omega)] at hm2
  sym =>
  kstep 1
  tactic =>
  rw [← UInt64.toNat_toBitVec s.regs.r15]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hr15, ofInt_zero64]
  rw [lea4_4 n hn0 (by omega)]
  obtain ⟨b2, hb2, hF2⟩ := Owned.elim (show dm2 =⋆ Owned 8 (R + 24) ⋆ (cell 8 (R + 16) (pc : Int) ⋆
    (cell 8 (R + 48) (pl : Int) ⋆ (Owned 8 (R + 56) ⋆ X))) by ecancel)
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
  rw [toInt_ofNat64 (by omega)] at hm3
  sym =>
  kstep 1
  tactic =>
  obtain ⟨b3, hb3, hF3⟩ := Owned.elim (show dm3 =⋆ Owned 8 (R + 56) ⋆ (cell 8 (R + 24) ((4 * n : Nat) : Int) ⋆
    (cell 8 (R + 16) (pc : Int) ⋆ (cell 8 (R + 48) (pl : Int) ⋆ X))) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF3 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb3
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 := hA4 ▸ store_at hF3 hb3 (by simp (config := { zetaDelta := true }) [hR]) s.regs.rbp.toBitVec.toInt
  clear hA4
  rw [hrbp, toInt_ofNat64 (by omega)] at hm4
  sym =>
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · show _ = _; first | (simp (config := { zetaDelta := true }) [hr14]; done) | (simp (config := { zetaDelta := true }) [hr14, BitVec.add_comm]; done) | (simp (config := { zetaDelta := true }) [hr14]; bv_omega)
  · show _ = _; (simp (config := { zetaDelta := true }) [hr12]) <;> rw [← UInt64.toNat_toBitVec, hr12] <;> rfl
  · rfl
  · exact DN.sep_cast hm4 (by ac_rfl)

end Glue
end Track4.Fn.Harness.Main
